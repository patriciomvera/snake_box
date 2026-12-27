import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357211287616) (lf 155653) (lf 155653)) (node (lf 12282388643) (lf 7010483400919983849484) (lf 12282388643) (lf 12282388643)) (lf 66526963769431) (lf 3522875)) (node (node (lf 1812127763) (lf 2056200) (lf 1812127763) (lf 1812127763)) (node (lf 141300197630113) (lf 972868784883023908) (lf 141300197630113) (lf 141300197630113)) (lf 141302345441441) (lf 3449251)) (node (node (lf 2214846487) (lf 16845832228) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 972881979022901310) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 117661971955796)) (node (node (lf 368683) (lf 138004682096720) (lf 368683) (lf 368683)) (lf 1071978770998051014) (lf 1693419988264583256) (lf 7527091331768779194412))) (node (node (node (lf 4630683653) (lf 117661435084876) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 118756651761676) (lf 101717107859607) (lf 101717107859607)) (lf 1008925627905638600) (lf 3440973)) (node (node (lf 14295408787) (lf 1130500273425743892) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 655396) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 105563585773596)) (node (node (lf 12819095703) (lf 1130525563401519142) (lf 12819095703) (lf 12819095703)) (node (lf 14497161412) (lf 118760544075846) (lf 14497161412) (lf 14497161412)) (lf 1974385) (lf 136354475212896)) (node (node (lf 129754184655018) (lf 10334978056) (lf 129754184655018) (lf 129754184655018)) (lf 14295916691) (lf 2105581) (lf 9150503889449974857772))) (node (node (node (lf 112711552835717) (lf 9150611997831264501844) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228358171) (lf 7453250300183650320406) (lf 4228358171) (lf 4228358171)) (lf 6510321749) (lf 3490139)) (node (node (lf 1946378259) (lf 1130514567211335702) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 130853024677926) (lf 125908377215173) (lf 125908377215173)) (lf 13208400242012121219110) (lf 117659287601196)) (node (node (lf 123708011454609) (lf 1130512369932877872) (lf 123708011454609) (lf 123708011454609)) (lf 51132727140365) (lf 13651122103079349665842) (lf 8855211860285916020764)) (node (node (lf 12819243183) (lf 11811553288) (lf 12819243183) (lf 12819243183)) (lf 119311307415701) (lf 3514795) (lf 7379562420672666271798))) (node (node (node (lf 113261375897744) (lf 136354743648356) (lf 113261375897744) (lf 113261375897744)) (node (lf 11732417495893667069982) (lf 10737713184) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123710025162911) (lf 3359083)) (node (node (lf 33537319477269) (lf 1130525562596212762) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736546106405347394) (lf 11811815472) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1630363545496207402) (lf 1572928)) (node (node (lf 6912663591) (lf 1130525565012131902) (lf 6912663591) (lf 6912663591)) (lf 5436465227) (lf 8121147495) (lf 8855355975473992138780)) (node (node (lf 132503030849709) (lf 13556596744) (lf 132503030849709) (lf 132503030849709)) (lf 122610110881943) (lf 3490077) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 8412634141893413404744) (lf 1335429) (lf 1335429)) (node (lf 12349489300) (lf 972854491231846412) (lf 12349489300) (lf 12349489300)) (lf 66526426865737) (lf 3440961)) (node (node (lf 14161191059) (lf 1130491476795719692) (lf 14161191059) (lf 14161191059)) (node (lf 1153027619828400288) (lf 11408850980) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1153045214564909216) (lf 3187075)) (node (node (lf 4228112411) (lf 16844980260) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 118760007204926) (lf 48933703852103) (lf 48933703852103)) (lf 1957999) (lf 131955623329876)) (node (node (lf 11544125602) (lf 666609712007053320) (lf 11544125602) (lf 11544125602)) (lf 62128917192777) (lf 141303956054201) (lf 100067101294636))) (node (node (node (lf 13221666949) (lf 9150593979034708475980) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 7305604288900155785236) (lf 135801968320663) (lf 135801968320663)) (lf 1117015867454554312) (lf 3211601)) (node (node (lf 14295408773) (lf 1130525562193559572) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 7453250308979743342630) (lf 55530505183301) (lf 55530505183301)) (lf 13134604257418382426148) (lf 117658213859356)) (node (node (lf 1318945) (lf 138001058709546) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 130855440597066) (lf 614467) (lf 614467)) (lf 1657386792527724592) (lf 1867876)) (node (node (lf 3288719403) (lf 93461307228168) (lf 3288719403) (lf 3288719403)) (lf 1744981) (lf 17249018097) (lf 116559775957036))) (node (node (node (lf 918828891648401540) (lf 136353669906516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3422904347) (lf 118757322850326) (lf 3422904347) (lf 3422904347)) (lf 6241820701) (lf 3440993)) (node (node (lf 87421711769747) (lf 1130534358420930582) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 7453340383171314171946) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941383) (lf 131952938975276)) (node (node (lf 1008911880453079184) (lf 16845766704) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 121509793849541) (lf 2023603) (lf 100066027552796)) (node (node (lf 16040452267) (lf 104458973855752) (lf 16040452267) (lf 16040452267)) (lf 972894631594852500) (lf 3195149) (lf 7896161326730020814902))) (node (node (node (lf 2214731785) (lf 137999447662624) (lf 2214731785) (lf 2214731785)) (node (lf 105015575691422) (lf 96767761055776) (lf 105015575691422) (lf 105015575691422)) (lf 122609909481630) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 1130500274231050272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007083520195) (lf 972885284000301124) (lf 127007083520195) (lf 127007083520195)) (lf 893029) (lf 123158724870216)) (node (node (lf 100067236438178) (lf 1130534361507938372) (lf 100067236438178) (lf 100067236438178)) (lf 5302214727) (lf 7986798647) (lf 116558702215196)) (node (node (lf 132503030833297) (lf 14898937864) (lf 132503030833297) (lf 132503030833297)) (lf 118211661586583) (lf 3277089) (lf 109964048269376)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (node (lf 34638307680295) (lf 93467883945996) (lf 34638307680295) (lf 34638307680295)) (lf 136903762043093) (lf 3162439)) (node (node (lf 12013756563) (lf 1130500272888872972) (lf 12013756563) (lf 12013756563)) (node (lf 6644359235) (lf 999895880608120868) (lf 6644359235) (lf 6644359235)) (lf 827491) (lf 3416479)) (node (node (lf 6375858207) (lf 1130496976098770982) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 108864805060676) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143398363182) (lf 125358687682646)) (node (node (lf 26941055131661) (lf 765688905285599240) (lf 26941055131661) (lf 26941055131661)) (lf 101553901350691461298454544) (lf 140754200232120) (lf 8855301941074556616748))) (node (node (node (lf 1155085) (lf 125358016593996) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 6125039689778361270292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1558297154291384394) (lf 3424597)) (node (node (lf 1252047979033116695) (lf 137998775910422) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 97926681079912863791333380) (lf 104464745218086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15839568098) (lf 131951865233436)) (node (node (lf 87046201075363972919820304) (lf 1130514568553513002) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13826097355) (lf 122060286967896) (lf 13826097355) (lf 13826097355)) (lf 1153054011731837104) (lf 1966192)) (node (node (lf 3154468903) (lf 792724797103849480) (lf 3154468903) (lf 3154468903)) (lf 102762974708232082422267924) (lf 17248952513) (lf 123156845821996))) (node (node (node (lf 647199) (lf 9150666042126304673878) (lf 647199) (lf 647199)) (node (lf 532541) (lf 7969714100451206758426) (lf 532541) (lf 532541)) (lf 15101304989) (lf 3375461)) (node (node (lf 10604470418) (lf 1130496975293464602) (lf 10604470418) (lf 10604470418)) (node (lf 7822338331541218279556) (lf 855785096081817648) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1108016365720846534) (lf 136351656640566)) (node (node (lf 11476983971) (lf 16845832272) (lf 11476983971) (lf 11476983971)) (lf 130305886822541) (lf 1859795) (lf 8412580074508629049372)) (node (node (lf 1450033) (lf 1071961172301299720) (lf 1450033) (lf 1450033)) (lf 65427317907527) (lf 3244303) (lf 8486466144289054965814))) (node (node (node (lf 5436088337) (lf 137998641561608) (lf 5436088337) (lf 5436088337)) (node (lf 1441187618913386528) (lf 104464342564896) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 53332689952801) (lf 3482023)) (node (node (lf 121506840682645) (lf 1130514567882424352) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151171) (lf 1507408) (lf 118211393151171) (lf 118211393151171)) (lf 7584194637) (lf 136352864600136)) (node (node (lf 1035927981531652258) (lf 16845946950) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 7449731143) (lf 16712130743) (lf 9150593952646429409308)) (node (node (lf 1080961229026328720) (lf 7010429357724455305228) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9076798002144061571222) (lf 3522857) (lf 8412670166292385923136)))) (node (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091763) (lf 104463000387596) (lf 105015777091763) (lf 105015777091763)) (lf 123709622493385) (lf 3293511)) (node (node (lf 1243008891726479364) (lf 1130525561656688652) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15235326147) (lf 12751192100) (lf 15235326147) (lf 15235326147)) (lf 15504023779) (lf 3539325)) (node (node (lf 14966595743) (lf 1130511269750145062) (lf 14966595743) (lf 14966595743)) (node (lf 118760746303684) (lf 122058944790596) (lf 118760746303684) (lf 118760746303684)) (lf 131957436235950) (lf 1753174)) (node (node (lf 97318390292621) (lf 720657306387382280) (lf 97318390292621) (lf 97318390292621)) (lf 5704933395) (lf 1711431637323710524) (lf 7822338316140471222316))) (node (node (node (lf 9887797121270329483268) (lf 9150548947436481200212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16711622839) (lf 108861583835156) (lf 16711622839) (lf 16711622839)) (lf 794717) (lf 3359067)) (node (node (lf 100066162565266) (lf 138001058545686) (lf 100066162565266) (lf 100066162565266)) (node (lf 125907840311491) (lf 972868784883367974) (lf 125907840311491) (lf 125907840311491)) (lf 1892455) (lf 105564659515436)) (node (node (lf 123708011454623) (lf 1130534359763107882) (lf 123708011454623) (lf 123708011454623)) (lf 44535388921925) (lf 140753663525040) (lf 7527046286976412385308)) (node (node (lf 7449468967) (lf 792726996127137800) (lf 7449468967) (lf 7449468967)) (lf 119311307530389) (lf 3252619) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (node (lf 4362575901) (lf 909811792493494298) (lf 4362575901) (lf 4362575901)) (lf 1826911) (lf 3506533)) (node (node (lf 33537319477275) (lf 1130511268944838682) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670172896167501956) (lf 107763951239216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108016365720617126) (lf 116561118134336)) (node (node (lf 15235113123) (lf 1130512370872401982) (lf 15235113123) (lf 15235113123)) (lf 1062970472097464460) (lf 991349) (lf 109961632350236)) (node (node (lf 7583834161) (lf 13153894408) (lf 7583834161) (lf 7583834161)) (lf 119311441748167) (lf 3227925) (lf 9150593966940080570422))) (node (node (node (lf 11879587985) (lf 16845832200) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 972865486348484640) (lf 106115691323553) (lf 106115691323553)) (lf 12986944727638820388896) (lf 3252619)) (node (node (lf 990878240020267148) (lf 1130534359092019232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177416278210) (lf 7969885257028256448574) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7315497005) (lf 123158993305676)) (node (node (lf 3288637449) (lf 16845979722) (lf 3288637449) (lf 3288637449)) (lf 16040714443) (lf 1117028512710705334) (lf 126454307012636)) (node (node (lf 450611) (lf 7010456379322219577356) (lf 450611) (lf 450611)) (lf 53332287348821) (lf 3408183) (lf 116561118134336))))) (node (node (node (node (node (lf 286739) (lf 131954281152576) (lf 286739) (lf 286739)) (node (lf 12282388627) (lf 7969714092754625363980) (lf 12282388627) (lf 12282388627)) (lf 66526426882121) (lf 3277119)) (node (node (lf 10134659219) (lf 138004682096648) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231119024) (lf 11140382756) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153045214564942040) (lf 3473785)) (node (node (lf 4228128799) (lf 138001460477988) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 999903577189777470) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 123159530176596)) (node (node (lf 385067) (lf 16846143582) (lf 385067) (lf 385067)) (lf 53331750395977) (lf 206716307144792) (lf 8264961094718503436332))) (node (node (node (lf 4630814725) (lf 8412724216084984234060) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 693635708891643924) (lf 135802102669479) (lf 135802102669479)) (lf 1117015867454570708) (lf 3457357)) (node (node (lf 10537312389) (lf 1130507970007253012) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 14496235556) (lf 15235375299) (lf 15235375299)) (lf 1035953273856082082) (lf 109961632350236)) (node (node (lf 14966579351) (lf 16845684774) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 130855172161606) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 1835104)) (node (node (lf 129753983303820) (lf 855771894291628040) (lf 129753983303820) (lf 129753983303820)) (lf 14430134467) (lf 2105565) (lf 112161729380396))) (node (node (node (lf 112711552966797) (lf 125358553464916) (lf 112711552966797) (lf 112711552966797)) (node (lf 4093992987) (lf 107762206408726) (lf 4093992987) (lf 4093992987)) (lf 6510321741) (lf 3318163)) (node (node (lf 237595) (lf 137998776270870) (lf 237595) (lf 237595)) (node (lf 117111478853765) (lf 7010555475006696325162) (lf 117111478853765) (lf 117111478853765)) (lf 131407143526599) (lf 123156845821996)) (node (node (lf 864779649745649808) (lf 1130514568956166192) (lf 864779649745649808) (lf 864779649745649808)) (lf 100344827939109294114947140) (lf 2056439) (lf 9150359765465805717532)) (node (node (lf 16040468655) (lf 104465953177608) (lf 16040468655) (lf 16040468655)) (lf 121510330671253) (lf 3178761) (lf 109963377180726))) (node (node (node (lf 1140957193) (lf 136354877866086) (lf 1140957193) (lf 1140957193)) (node (lf 105565935550638) (lf 7969741125347505913888) (lf 105565935550638) (lf 105565935550638)) (lf 123160269340878) (lf 3391851)) (node (node (lf 33537319477261) (lf 1130534358689366042) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736550504854519879) (lf 118759067680816) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1630362445313294378) (lf 112163608428616)) (node (node (lf 10847144912193109418018) (lf 16845881406) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5436465223) (lf 8121147479) (lf 9150503880653881835548)) (node (node (lf 132504104607919) (lf 118753162035208) (lf 132504104607919) (lf 132504104607919)) (lf 135804250415303) (lf 3522845) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 8412670170690432434248) (lf 1597573) (lf 1597573)) (node (lf 1458324) (lf 9395535884) (lf 1458324) (lf 1458324)) (lf 66526963769417) (lf 3522881)) (node (node (lf 10403111059) (lf 137998104821772) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 855780690384781348) (lf 1597507) (lf 1597507)) (lf 1153045214430691488) (lf 3219847)) (node (node (lf 6375596059) (lf 138003608223780) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 122058542137406) (lf 44535120453641) (lf 44535120453641)) (lf 7584211047) (lf 136353669906516)) (node (node (lf 11678343330) (lf 693631310173929480) (lf 11678343330) (lf 11678343330)) (lf 101553310987325458780586000) (lf 140754200477912) (lf 7527136367765052981292))) (node (node (node (lf 107762072780933) (lf 123158993305676) (lf 107762072780933) (lf 107762072780933)) (node (lf 7010591510958326464662) (lf 693635711844433940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376103963) (lf 3244369)) (node (node (lf 954848892909928580) (lf 1130534358286712852) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 7969786164642314584102) (lf 55531042054213) (lf 55531042054213)) (lf 13134604257418382180388) (lf 123155772080156)) (node (node (lf 53330676293661) (lf 1130507971483648042) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263389532354) (lf 14496235600) (lf 113263389532354) (lf 113263389532354)) (lf 132507192107185) (lf 136354877866086)) (node (node (lf 3288719399) (lf 96760244764680) (lf 3288719399) (lf 3288719399)) (lf 51132995625029) (lf 17249018081) (lf 117659287601196))) (node (node (node (lf 918828892453732493) (lf 123159664394326) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1414164371881738282) (lf 720660605190799386) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6241755165) (lf 3473761)) (node (node (lf 86871888846994) (lf 1130491477735243802) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840311429) (lf 11409162282) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941351) (lf 136350985551916)) (node (node (lf 1008911880453062800) (lf 1130534360165761072) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 130305886871749) (lf 2056419) (lf 7527136358968959959068)) (node (node (lf 12819226791) (lf 972881979022753800) (lf 12819226791) (lf 12819226791)) (lf 990909030104334484) (lf 3244301) (lf 8486457137089800208438))) (node (node (node (lf 3288473609) (lf 138000118751274) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 855771895499833376) (lf 1581121) (lf 1581121)) (lf 1843297) (lf 3309935)) (node (node (lf 88521223397517) (lf 138001058627616) (lf 88521223397517) (lf 88521223397517)) (node (lf 118211393167559) (lf 13154844740) (lf 118211393167559) (lf 118211393167559)) (lf 893005) (lf 125357748158536)) (node (node (lf 126455515504802) (lf 1130514570432561222) (lf 126455515504802) (lf 126455515504802)) (lf 6375989323) (lf 7986667575) (lf 9150548916650155622428)) (node (node (lf 132504104607889) (lf 15972810760) (lf 132504104607889) (lf 132504104607889)) (lf 135804653068487) (lf 3227943) (lf 7822338327135587500096)))) (node (node (node (node (lf 106663500726404) (lf 125357748158536) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307581975) (lf 7010555458514021908492) (lf 34638307581975) (lf 34638307581975)) (lf 123709622509769) (lf 3211591)) (node (node (lf 14161240211) (lf 1130507969470382092) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 11811553316) (lf 13356277955) (lf 13356277955)) (lf 843875) (lf 3441021)) (node (node (lf 10805829787) (lf 1130500274633703462) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 972885277557784644) (lf 48933166948361) (lf 48933166948361)) (lf 132507192058063) (lf 126458199326806)) (node (node (lf 24741897609229) (lf 792710503452475400) (lf 24741897609229) (lf 24741897609229)) (lf 1728595) (lf 893021) (lf 9150449846254446313516))) (node (node (node (lf 42334217805837) (lf 9150666036628746534988) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 7010483405318030360596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1558297154291384346) (lf 3490133)) (node (node (lf 10256777044239291965458) (lf 1130494776001740822) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 117111478853827) (lf 107763280150566) (lf 117111478853827) (lf 117111478853827)) (lf 15369781444) (lf 136349911810076)) (node (node (lf 10625756967207516225552) (lf 138000118448170) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13691871426) (lf 130856380121176) (lf 13691871426) (lf 13691871426)) (lf 132507124990128) (lf 2031736)) (node (node (lf 4228243499) (lf 855775192826560520) (lf 4228243499) (lf 4228243499)) (lf 102762974726246480931749908) (lf 17248821441) (lf 8855464070661142249516))) (node (node (node (lf 1216014783430770704) (lf 131955757547606) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 499757) (lf 792718200034066458) (lf 499757) (lf 499757)) (lf 14832804045) (lf 3391845)) (node (node (lf 1286173) (lf 1130500273828397082) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 12349472816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108016365720846502) (lf 1490998)) (node (node (lf 12013854883) (lf 138003608961118) (lf 12013854883) (lf 12013854883)) (lf 1062970472097464516) (lf 1859763) (lf 9150449837458353291292)) (node (node (lf 7583703087) (lf 891820483057057800) (lf 7583703087) (lf 7583703087)) (lf 52232641372183) (lf 3260687) (lf 117659958689846))) (node (node (node (lf 5436219409) (lf 137999446966280) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389105) (lf 107762877497376) (lf 106115691389105) (lf 106115691389105)) (lf 53332287299617) (lf 3359091)) (node (node (lf 720662262378037388) (lf 137999447359520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023044291) (lf 14497022040) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605) (lf 1638472)) (node (node (lf 3288653861) (lf 1130534361642156102) (lf 3288653861) (lf 3288653861)) (lf 7449862223) (lf 16577781975) (lf 123155772080156)) (node (node (lf 1080969475564880016) (lf 7969660049559096819724) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 9076770979996205891734) (lf 3391789) (lf 8486457142587358347328)))) (node (node (node (node (lf 2483101701) (lf 8265096220299510841420) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957927) (lf 107761535320076) (lf 101717107957927) (lf 101717107957927)) (lf 136904298930389) (lf 3342663)) (node (node (lf 1243039678521843716) (lf 1130534357749841932) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 13624729795) (lf 1071961172301299748) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3383707)) (node (node (lf 10671579287) (lf 1130512369261789222) (lf 10671579287) (lf 10671579287)) (node (lf 118760746303684) (lf 111063962566726) (lf 118760746303684) (lf 118760746303684)) (lf 131957436039342) (lf 125359358771296)) (node (node (lf 130304007577771) (lf 9932275720) (lf 130304007577771) (lf 130304007577771)) (lf 712787) (lf 2105595) (lf 8412634126500250615852))) (node (node (node (lf 9887797121271134814221) (lf 8855446078252865290324) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16711688377) (lf 8191264177221939052564) (lf 16711688377) (lf 16711688377)) (lf 761941) (lf 3391835)) (node (node (lf 117658348609682) (lf 1130507970141470742) (lf 117658348609682) (lf 117658348609682)) (node (lf 125908377182403) (lf 11140726822) (lf 125908377182403) (lf 125908377182403)) (lf 61029808365639) (lf 109962706092076)) (node (node (lf 106113677893777) (lf 138001058758704) (lf 106113677893777) (lf 106113677893777)) (lf 44535388921869) (lf 974947) (lf 7822194192156302082076)) (node (node (lf 7449600047) (lf 11408850952) (lf 7449600047) (lf 7449600047)) (lf 117112149942421) (lf 3318163) (lf 9150666019036560490540))) (node (node (node (lf 1433759) (lf 136354475212896) (lf 1433759) (lf 1433759)) (node (lf 4094009373) (lf 10335420442) (lf 4094009373) (lf 4094009373)) (lf 6510338135) (lf 3539301)) (node (node (lf 15944730714125) (lf 1130512368456482842) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 108863462883376) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 117660629778496)) (node (node (lf 1017911383730471075) (lf 1130514569895690302) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 8707854107422429315212) (lf 958565) (lf 7822338307344378200092)) (node (node (lf 7583703057) (lf 108857020432392) (lf 7583703057) (lf 7583703057)) (lf 119311441748119) (lf 3162391) (lf 123157516910646))) (node (node (node (lf 96767761850508) (lf 138001460477960) (lf 96767761850508) (lf 96767761850508)) (node (lf 106115288670369) (lf 10738073632) (lf 106115288670369) (lf 106115288670369)) (lf 141302345490649) (lf 3375481)) (node (node (lf 990879889489035404) (lf 137999849668644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035945575462789314) (lf 8191246185913173721150) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175177957) (lf 131955086458956)) (node (node (lf 162730942447652) (lf 1130534361910591562) (lf 162730942447652) (lf 162730942447652)) (lf 14966972615) (lf 2039929) (lf 9150666010240467468316)) (node (node (lf 1499315) (lf 7969687071156861091852) (lf 1499315) (lf 1499315)) (lf 48934106603593) (lf 3391803) (lf 8412724209487914467392))))) (node (node (node (node (node (lf 1161964990027153412) (lf 136352327729216) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12416606357) (lf 87970325725196) (lf 12416606357) (lf 12416606357)) (lf 53332287332425) (lf 3350935)) (node (node (lf 10403094675) (lf 1130485979237498892) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 855777391849848868) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1013431976714764448) (lf 3506553)) (node (node (lf 6375612447) (lf 138001997414436) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 12751339582) (lf 48933166964805) (lf 48933166964805)) (lf 15906480301) (lf 125358553464916)) (node (node (lf 95669055742114) (lf 1130534363252768862) (lf 95669055742114) (lf 95669055742114)) (lf 62127843418185) (lf 141303956299961) (lf 8412535047308448284716))) (node (node (node (lf 10000375941) (lf 8486511192379956658252) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 6125012668180596998164) (lf 135802102669463) (lf 135802102669463)) (lf 1117012018962530504) (lf 3490125)) (node (node (lf 117108525670533) (lf 1130512368053829652) (lf 117108525670533) (lf 117108525670533)) (node (lf 8338874188302428700867) (lf 14898937892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1876069) (lf 112160655638556)) (node (node (lf 14966841503) (lf 1130534359494672422) (lf 14966841503) (lf 14966841503)) (node (lf 5167996995) (lf 999910174259544138) (lf 5167996995) (lf 5167996995)) (lf 1657386792662171728) (lf 131956697071716)) (node (node (lf 129754184654988) (lf 972865486348091400) (lf 129754184654988) (lf 129754184654988)) (lf 14430134419) (lf 1941725) (lf 8486457131592242069548))) (node (node (node (lf 774704907479523460) (lf 126458065109076) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228276251) (lf 972859988790345750) (lf 4228276251) (lf 4228276251)) (lf 6510321693) (lf 3375457)) (node (node (lf 253979) (lf 1130525562327777302) (lf 253979) (lf 253979)) (node (lf 125907571875973) (lf 7969786166841337839658) (lf 125907571875973) (lf 125907571875973)) (lf 131407143526567) (lf 125355869110316)) (node (node (lf 1008894837821505680) (lf 138000521101360) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 100344827939109294114947084) (lf 2023651) (lf 94568469331996)) (node (node (lf 11745452199) (lf 118759604551688) (lf 11745452199) (lf 11745452199)) (lf 990910679573217476) (lf 3227913) (lf 8412634131997808754742))) (node (node (node (lf 2214731789) (lf 136355548954736) (lf 2214731789) (lf 2214731789)) (node (lf 105565935550622) (lf 91270202834976) (lf 105565935550622) (lf 105565935550622)) (lf 123160269340830) (lf 3441003)) (node (node (lf 51129505521677) (lf 137999446999072) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736550504854511682) (lf 130853695766576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1941613) (lf 116561655005256)) (node (node (lf 127005875298467) (lf 1130534361105285182) (lf 127005875298467) (lf 127005875298467)) (lf 6376005711) (lf 8121147447) (lf 112160655638556)) (node (node (lf 106114751766673) (lf 655368) (lf 106114751766673) (lf 106114751766673)) (lf 119311441649815) (lf 3178785) (lf 9150666024534118629430)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (node (lf 1507476) (lf 7010528436916257636364) (lf 1507476) (lf 1507476)) (lf 123709622509781) (lf 3547567)) (node (node (lf 12013723795) (lf 1130494775330652172) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 909823886718533668) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3375485)) (node (node (lf 4228112407) (lf 2056228) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 891820483728162884) (lf 48933166964745) (lf 48933166964745)) (lf 7584211023) (lf 1736788)) (node (node (lf 1417261) (lf 720652908340805640) (lf 1417261) (lf 1417261)) (lf 101553901283135817486237712) (lf 140754200477880) (lf 7822284272944942678060))) (node (node (node (lf 4899086345) (lf 8855464088253328293964) (lf 4899086345) (lf 4899086345)) (node (lf 9076653869361651925158) (lf 7969687075554907602964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376022043) (lf 3342673)) (node (node (lf 1252030385236402194) (lf 1130488178931875862) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 55531042086981) (lf 96768163708966) (lf 55531042086981) (lf 55531042086981)) (lf 130307497681093) (lf 125354795368476)) (node (node (lf 10625612834976808796176) (lf 1130511270018580522) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 113263389532354) (lf 14898937936) (lf 113263389532354) (lf 113263389532354)) (lf 141303419363505) (lf 1884262)) (node (node (lf 4228259887) (lf 118753161674760) (lf 4228259887) (lf 4228259887)) (lf 102762974726248130400632900) (lf 17249018049) (lf 8486511174787770613804))) (node (node (node (lf 918828892453707908) (lf 9150611998930776129622) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1414164371881738266) (lf 6125039693076896153626) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 15101305045) (lf 3490145)) (node (node (lf 10604478619) (lf 137999044345882) (lf 10604478619) (lf 10604478619)) (node (lf 125908377182341) (lf 118758665027626) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191) (lf 1409068)) (node (node (lf 1335331) (lf 138001998348358) (lf 1335331) (lf 1335331)) (lf 112713566560397) (lf 2056403) (lf 7822284264148849655836)) (node (node (lf 16040452263) (lf 999903577189629960) (lf 16040452263) (lf 16040452263)) (lf 990910679573102740) (lf 3162383) (lf 8855392018564662329398))) (node (node (node (lf 5435957257) (lf 138000521404464) (lf 5435957257) (lf 5435957257)) (node (lf 35738356162593) (lf 7969849211738563002400) (lf 35738356162593) (lf 35738356162593)) (lf 53332690018385) (lf 3408241)) (node (node (lf 86322065875085) (lf 1130507970812559392) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 13289062470) (lf 127007486189767) (lf 127007486189767)) (lf 892973) (lf 126457259802696)) (node (node (lf 126456052375714) (lf 138001997496390) (lf 126456052375714) (lf 126456052375714)) (lf 7449731147) (lf 16712130791) (lf 117658213859356)) (node (node (lf 864788446912544912) (lf 666609713080860684) (lf 864788446912544912) (lf 864788446912544912)) (lf 122609976533143) (lf 3260711) (lf 8855355995265201438784)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (node (lf 65425170161703) (lf 7969786150348663422988) (lf 65425170161703) (lf 65425170161703)) (lf 136904298930391) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 1130512367516958732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 104465953177636) (lf 13624713411) (lf 13624713411)) (lf 811075) (lf 3473789)) (node (node (lf 10805829783) (lf 138001058676774) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852041) (lf 13153992772) (lf 48933703852041) (lf 48933703852041)) (lf 132507192058031) (lf 131955757547606)) (node (node (lf 26941055082509) (lf 9395339272) (lf 26941055082509) (lf 26941055082509)) (lf 5839167571) (lf 892989) (lf 105564659515436))) (node (node (node (lf 9887652997286160605188) (lf 131955086458956) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653868811560468630) (lf 7969714097152671875092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558296054108602394) (lf 3539285)) (node (node (lf 118209782145171) (lf 1130496975025029142) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571876035) (lf 7969885243834116915238) (lf 125907571876035) (lf 125907571876035)) (lf 129757741859012) (lf 1277980)) (node (node (lf 10625756967207516209168) (lf 1130525563669954602) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 13826089154) (lf 1153054011731837104) (lf 6715389547731715719196)) (node (node (lf 7449468971) (lf 972868784883023880) (lf 7449468971) (lf 7449468971)) (lf 102762974726248130400518164) (lf 3187075) (lf 9150611975841031946284))) (node (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (node (lf 499741) (lf 93468823470106) (lf 499741) (lf 499741)) (lf 14832803997) (lf 3424613)) (node (node (lf 18143888236565) (lf 138001058578458) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 104465416306736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622) (lf 109964048269376)) (node (node (lf 15235080355) (lf 138004682702958) (lf 15235080355) (lf 15235080355)) (lf 990904631520952460) (lf 1728691) (lf 7527172387765978988572)) (node (node (lf 4362477613) (lf 107757508788232) (lf 4362477613) (lf 4362477613)) (lf 103367511432038939215151174) (lf 3293455) (lf 8486511180285328752694))) (node (node (node (lf 10805715085) (lf 137999849668616) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389089) (lf 909815091028377632) (lf 106115691389089) (lf 106115691389089)) (lf 12986944728738600517712) (lf 3391859)) (node (node (lf 990879889489084564) (lf 1130525562998865952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023109831) (lf 7969876249829001691198) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 116561923440716)) (node (node (lf 2617548809) (lf 138002265931850) (lf 2617548809) (lf 2617548809)) (lf 13893198023) (lf 16577781943) (lf 9150611967044938924060)) (node (node (lf 1080969475564863632) (lf 693631310845132812) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 9076798001593970114710) (lf 3309873) (lf 8855392024062220468288)))) (node (node (node (node (lf 4630585349) (lf 8855392030659290234956) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 909804095912099852) (lf 105015777091751) (lf 105015777091751)) (lf 136903762026697) (lf 3375437)) (node (node (lf 10537312403) (lf 1130491477332590612) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 13153894436) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 94568469331996)) (node (node (lf 12819095707) (lf 1130514568285077542) (lf 12819095707) (lf 12819095707)) (node (lf 13490503876) (lf 972886377069412422) (lf 13490503876) (lf 13490503876)) (lf 1080995317645164718) (lf 126458870415456)) (node (node (lf 130304007577741) (lf 10066509832) (lf 130304007577741) (lf 130304007577741)) (lf 14430150867) (lf 2056429) (lf 8486421102795223040044))) (node (node (node (lf 112710479126669) (lf 9150593983432754987092) (lf 112710479126669) (lf 112710479126669)) (node (lf 136352328261814) (lf 972858889278717972) (lf 136352328261814) (lf 136352328261814)) (lf 761933) (lf 3440987)) (node (node (lf 117659959222418) (lf 1130511268676403222) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747322053) (lf 118758396592166) (lf 117111747322053) (lf 117111747322053)) (lf 65428391780423) (lf 112161729380396)) (node (node (lf 123705863938193) (lf 1130507971886301232) (lf 123705863938193) (lf 123705863938193)) (lf 42336231399437) (lf 974931) (lf 8412490002516081475612)) (node (node (lf 11879702699) (lf 96762392346632) (lf 11879702699) (lf 11879702699)) (lf 121510599237829) (lf 3350935) (lf 131952938975276))) (node (node (node (lf 1695903) (lf 126459138850916) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 118757591285786) (lf 1564735) (lf 1564735)) (lf 6510338127) (lf 3359079)) (node (node (lf 33537051025421) (lf 1130514567479771162) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687899719) (lf 111062486171696) (lf 56630687899719) (lf 56630687899719)) (lf 7449698347) (lf 123158187999296)) (node (node (lf 6778363941) (lf 138001460625470) (lf 6778363941) (lf 6778363941)) (lf 1062970472097415308) (lf 958549) (lf 7896125283639350624284)) (node (node (lf 91882494649641645491191824) (lf 972886377069330440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122610110881991) (lf 3227927) (lf 8855464076158700388406))) (node (node (node (lf 1204243) (lf 138002265882632) (lf 1204243) (lf 1204243)) (node (lf 141300197695665) (lf 118757993938976) (lf 141300197695665) (lf 141300197695665)) (lf 123710025179297) (lf 3408249)) (node (node (lf 1302559) (lf 138000118136868) (lf 1302559) (lf 1302559)) (node (lf 1035945575865450695) (lf 108864402407486) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16175177933) (lf 136353133035596)) (node (node (lf 1400875) (lf 138003608223824) (lf 1400875) (lf 1400875)) (lf 16040714439) (lf 1693419988264583256) (lf 131951865233436)) (node (node (lf 1466531) (lf 720652908609404940) (lf 1466531) (lf 1466531)) (lf 66526426882133) (lf 3473723) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 1204357) (lf 7822338331533634011208) (lf 1204357) (lf 1204357)) (node (lf 1507506) (lf 855760899175383052) (lf 1507506) (lf 1507506)) (lf 66526963769429) (lf 3408193)) (node (node (lf 12013707411) (lf 1130488178260787212) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231053472) (lf 972870983906312228) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1153045214564941984) (lf 3539321)) (node (node (lf 2080595991) (lf 138002265882660) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 8191327250706466537534) (lf 40136939708425) (lf 40136939708425)) (lf 1080994217999302828) (lf 126458065109076)) (node (node (lf 11678351531) (lf 16846274670) (lf 11678351531) (lf 11678351531)) (lf 62128917192781) (lf 136905775325369) (lf 8486322023603420708908))) (node (node (node (lf 13221601413) (lf 8855446073854818779212) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 7010456383720266088468) (lf 105015642742935) (lf 105015642742935)) (lf 1117015867454570696) (lf 3178833)) (node (node (lf 14295474325) (lf 1130514567077117972) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 15972810788) (lf 1613893) (lf 1613893)) (lf 13134604257418382426180) (lf 116558702215196)) (node (node (lf 8191210140627843104918) (lf 1130500274902138922) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 630859) (lf 118760812511306) (lf 630859) (lf 630859)) (lf 1657386792662171696) (lf 136354743648356)) (node (node (lf 1433647) (lf 10737680392) (lf 1433647) (lf 1433647)) (lf 963886882651390098) (lf 140754267504860) (lf 8855392013067104190508))) (node (node (node (lf 918820095555379332) (lf 131955623329876) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228210715) (lf 10066984982) (lf 4228210715) (lf 4228210715)) (lf 6241820749) (lf 3408225)) (node (node (lf 221203) (lf 16845553686) (lf 221203) (lf 221203)) (node (lf 125908377247941) (lf 96768432144426) (lf 125908377247941) (lf 125908377247941)) (lf 127008828350631) (lf 126455380754476)) (node (node (lf 1008911880453079196) (lf 1130525564072607792) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 100344827939107644646129676) (lf 2023635) (lf 7527091322972686172188)) (node (node (lf 12819226795) (lf 1507336) (lf 12819226795) (lf 12819226795)) (lf 990910679573217428) (lf 3178765) (lf 112162400469046))) (node (node (node (lf 5435957261) (lf 137999045009434) (lf 5435957261) (lf 5435957261)) (node (lf 105565935485086) (lf 7969759139746015428640) (lf 105565935485086) (lf 105565935485086)) (lf 123160269275294) (lf 3457387)) (node (node (lf 85837127663781805736280084) (lf 1130496975696117792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497987) (lf 12752191550) (lf 118210990497987) (lf 118210990497987)) (lf 925805) (lf 117661166649416)) (node (node (lf 127005875364007) (lf 1130522266879852612) (lf 127005875364007) (lf 127005875364007)) (lf 7449747535) (lf 7986798679) (lf 9150539909450900865052)) (node (node (lf 132504104607917) (lf 14496235528) (lf 132504104607917) (lf 132504104607917)) (lf 122609976631495) (lf 3244321) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 7969759128750899150860) (lf 1499191) (lf 1499191)) (lf 119311441764553) (lf 3178821)) (node (node (lf 14161207443) (lf 1130496974353940492) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 972874282441244708) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 3391869)) (node (node (lf 6375596055) (lf 138004682096676) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 7969885260326791331908) (lf 48933703852101) (lf 48933703852101)) (lf 7449927759) (lf 123159664394326)) (node (node (lf 26941055131685) (lf 76968229961736) (lf 26941055131685) (lf 26941055131685)) (lf 101553901350691461298487312) (lf 1153058410315055288) (lf 8412580083304722071596))) (node (node (node (lf 1188989885118226436) (lf 9150611993433217990732) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9076653869361651925142) (lf 720657306655916052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375956507) (lf 3391829)) (node (node (lf 1252047977422446610) (lf 1130491477466808342) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 97926090784102505085681668) (lf 12349390886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 129757741859012) (lf 126454307012636)) (node (node (lf 10625756950164884652048) (lf 1130512369530224682) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113263389532354) (lf 15972810832) (lf 113263389532354) (lf 113263389532354)) (lf 140753663541484) (lf 136355548954736)) (node (node (lf 7449485359) (lf 294920) (lf 7449485359) (lf 7449485359)) (lf 102762974726248130400632852) (lf 17248952545) (lf 9150593961442522431532))) (node (node (node (lf 253969) (lf 126458199326806) (lf 253969) (lf 253969)) (node (lf 1414163271698956314) (lf 7010483408616565243930) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 15101305037) (lf 3514795)) (node (node (lf 10470252690) (lf 1130494776270176282) (lf 10470252690) (lf 10470252690)) (node (lf 8412670172896167502018) (lf 130853293113386) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805189808295) (lf 125356540198966)) (node (node (lf 2886000675) (lf 138002266783818) (lf 2886000675) (lf 2886000675)) (lf 121509793800333) (lf 2056371) (lf 8265006121918684200988)) (node (node (lf 16040583343) (lf 12751192072) (lf 16040583343) (lf 16040583343)) (lf 1761367) (lf 3211535) (lf 116560447045686))) (node (node (node (lf 3288604689) (lf 138001460928574) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702576) (lf 8191210140623480274976) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 53332690018337) (lf 3457393)) (node (node (lf 88521223348365) (lf 1130512368859136032) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023060679) (lf 118759604551760) (lf 127008023060679) (lf 127008023060679)) (lf 7584194661) (lf 131954818023496)) (node (node (lf 126456052433063) (lf 1130525565549002822) (lf 126456052433063) (lf 126456052433063)) (lf 6375989319) (lf 16712130775) (lf 8412724189696705167388)) (node (node (lf 1080969475564880044) (lf 6124985642184786214924) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9076798002144061571270) (lf 3309863) (lf 112163071557696)))) (node (node (node (node (lf 872488965) (lf 131954818023496) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 96766418878476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 136903762043081) (lf 3260743)) (node (node (lf 1220629) (lf 137998105182220) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1507364) (lf 14161584323) (lf 14161584323)) (lf 811043) (lf 3506557)) (node (node (lf 12819112095) (lf 1130507971215212582) (lf 12819112095) (lf 12819112095)) (node (lf 119310502125765) (lf 118760409858116) (lf 119310502125765) (lf 119310502125765)) (lf 131957436235982) (lf 136353804124246)) (node (node (lf 90673421238059478307651596) (lf 693635708220506120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 696403) (lf 761917) (lf 109962706092076))) (node (node (node (lf 9887797112474236461060) (lf 136353133035596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953526455) (lf 107762072190996) (lf 12953526455) (lf 12953526455)) (lf 1810525) (lf 3424599)) (node (node (lf 118209782210711) (lf 1130500273559961622) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289283) (lf 111061815083046) (lf 117111747289283) (lf 117111747289283)) (lf 15839568068) (lf 100067101294636)) (node (node (lf 123705863954589) (lf 16845717546) (lf 123705863954589) (lf 123705863954589)) (lf 1679437) (lf 140753663541424) (lf 7084324429206577840156)) (node (node (lf 4228243495) (lf 11140382728) (lf 4228243495) (lf 4228243495)) (lf 119311307530437) (lf 3195139) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (node (lf 4362575917) (lf 107762474844186) (lf 4362575917) (lf 4362575917)) (lf 14832738461) (lf 3457381)) (node (node (lf 18143888236557) (lf 1130507970409906202) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 8781505959779352690736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108012517094375590) (lf 112163071557696)) (node (node (lf 12013887651) (lf 1130511271360757822) (lf 12013887651) (lf 12013887651)) (lf 1062962225558880396) (lf 1126035161941164210) (lf 7822320292945868685340)) (node (node (lf 7583703085) (lf 972885277557686280) (lf 7583703085) (lf 7583703085)) (lf 122610110882003) (lf 3326223) (lf 8855446061760190873654))) (node (node (node (lf 11879456909) (lf 138000520839176) (lf 11879456909) (lf 11879456909)) (node (lf 141300197744825) (lf 111061412429856) (lf 141300197744825) (lf 141300197744825)) (lf 12986944728738600517664) (lf 3473779)) (node (node (lf 990879889489084556) (lf 16845635616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 963883583378350274) (lf 107764890763326) (lf 963883583378350274) (lf 963883583378350274)) (lf 7315693613) (lf 117661435084876)) (node (node (lf 3288653833) (lf 1130525565817438282) (lf 3288653833) (lf 3288653833)) (lf 14966972619) (lf 16577650871) (lf 125354795368476)) (node (node (lf 1466419) (lf 6125012663782550487052) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3359031) (lf 9150539929242110165056)))) (node (node (node (node (lf 1409392645) (lf 116561923440716) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091735) (lf 9395896332) (lf 105015777091735) (lf 105015777091735)) (lf 136904298930377) (lf 3391821)) (node (node (lf 117108525670547) (lf 1130496974890811412) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 118753162035236) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 100066027552796)) (node (node (lf 14966579355) (lf 137999850012710) (lf 14966579355) (lf 14966579355)) (node (lf 14497161414) (lf 13288210502) (lf 14497161414) (lf 14497161414)) (lf 131407076245678) (lf 131956428636256)) (node (node (lf 96768634470540) (lf 720660604922314760) (lf 96768634470540) (lf 96768634470540)) (lf 14295916739) (lf 2056413) (lf 8855355984270085161004))) (node (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228358187) (lf 9932767252) (lf 4228358187) (lf 4228358187)) (lf 761885) (lf 3473755)) (node (node (lf 1269787) (lf 1130512368188047382) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 122056931524646) (lf 125907840344261) (lf 125907840344261)) (lf 61029808136231) (lf 116559775957036)) (node (node (lf 123708011454621) (lf 1130511270421233712) (lf 123708011454621) (lf 123708011454621)) (lf 44535388872717) (lf 811091) (lf 8486276978811053899804)) (node (node (lf 11879702695) (lf 972874282441244680) (lf 11879702695) (lf 11879702695)) (lf 121510599237781) (lf 3482023) (lf 136350985551916))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (node (lf 4362592311) (lf 972865486348124192) (lf 4362592311) (lf 4362592311)) (lf 123710025162959) (lf 3457383)) (node (node (lf 18143888187405) (lf 137999044706330) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512367419458) (lf 972874282441506864) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1630363545496207434) (lf 125357211287616)) (node (node (lf 1368103) (lf 999903578733396030) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 2023543) (lf 8412634117704157593628)) (node (node (lf 106114751783085) (lf 13288128520) (lf 106114751783085) (lf 106114751783085)) (lf 135804653084887) (lf 3277079) (lf 9150611981338590085174))) (node (node (node (lf 1543675923) (lf 138003205521416) (lf 1543675923) (lf 1543675923)) (node (lf 141300197695649) (lf 122056528871456) (lf 141300197695649) (lf 141300197695649)) (lf 123709890961569) (lf 3424633)) (node (node (lf 2214846491) (lf 138000520839204) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575865442498) (lf 111063425695806) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175177901) (lf 1671244)) (node (node (lf 3154485291) (lf 2056272) (lf 3154485291) (lf 3154485291)) (lf 16040845519) (lf 206716307161204) (lf 136349911810076)) (node (node (lf 1466515) (lf 6125039685380314759180) (lf 1466515) (lf 1466515)) (lf 53332287348809) (lf 3506491) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p22728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x307a5dfc93d042622da2edc0fd00aa016c2ce81a311ca2efc0f6450f8202033406880850b3e04a407d807700fa034c0d8814f015a176c2ef86890cd217942e985ed025e014c0b1846b06be143c030846703862e644c24c1b8382306a5dcc00500a62ee42db4c558386146a629c1c30a3d313e62788e298a30cd44834c4f848e24e2626c083174506660cc818698972f8c0294c4991f6244a623c1c30a5d23f661988fc8c1318241384c458a9e081a2e2c063006a00bc2e285ca988702040564c4188720e6c22d8432987f047461ec1c104cd30ee12b81d504e130e60de818a8bf71a442fd4bc980d2040409680ad1792179a61bc8cf02ea233261ac27911a5182633f8608986705440e2818a986306fc0b44c2f8afe30b62cc867d0d221a3a615c30b1203014c480802e8acf159c3194c2982f2233260cc54f183121d643a89128c771a4431d467f8d0219fa613c8d7114622ea45cc8b9184b228c46a462f8d2218ba611c27311a9308609f8286983f2fc44ad4c1d92b60db44b24c1b823a09a25cfcba50511228e08d8b9e9127005c00c8893114603b604280ed019d2e9603a8ba4983330241044c1791a2137446e4c158b3616741bf8c138a72146a608c08117ed303e0d481ab12212f3e1bf846690fb24d44978bcf021e21f2606c88102f22432605c121043e09a247dc17911f530260428bac974704845d141dd8a32147c290835f03b92fbe5f788ad01fe22ba603cb6d12e930164988b6d125d300e0a784bf02c5300633c85ea97ff02b445a4bfd8bce171633c85c490eb21e443a4bfb89ba247243ac8fb02f221d25fcc367123d2fde02985f501652fd61e783d308d224825f9c05d04d12fc65b6896c80df01bc035887297df040408388ca97db153c2a18117176208c41344beb923a12fc4b54be98d1617225f3c8cf11ba12fc5b688da968f15042cc8b470ce52e9e2548541174e19425f2c13f05112f5e1bd8bd697c7173434485c68c370db41b8896a8b7b186c02985bd0bad16e62dc8be18ba2014a5efc28f07a60b925eec00d03152f6e0e3818a9277083c49d826297b303ac4744bd787da11a249dc27512752f564a18b6d12812f4e5b6896e97a317740564bcf80fa02045d688d083bb07740294bcd885e24d25e5c5f500a516ee2dd8052979319e42ee45f58bba19e42e845bb8ba62d9405641dd8baa07742dd85f4978b2f14470810f11592f16083810b11892f0e4698107116d2e960778b9a973b1a242ed487990f2072c2a78bc502d124065ce85c290fb0f4c059487983962f0c4aa800d00222eb443c805d024a0cd45d2800d175a240443e88d3128e10bc4a1487d82f2137443e4901919a242c217890690f3072c134821d120224ec0bc8878978f13744604bc5843a081a132c59b00aa01d41324ba591a224d4217893092ab16745d28883039625540d08bc382a2062a4aac883177a25525e0c4b905c92efe135812c977b09cc10e82629107243c492817511052d46135820f04c525a60e5823081d703ac066428d866e2db41a6897312d226041b1828d060616d44c2837708ce11a423583cf16a12eee34486108b6b0d8c08580530b9a17442da85b90c4e18541c5845b05bd2ee634585ce84f3045c0e0827904cd2e965d28954976f099c030826b06be04b40298bb5973a17925d9c05503d92ec608b827504cd2ebe04080530b9a17442da85b90bca1774097845b015d2eb608e80d09757020c05c4ba98bbe19a42f64ba5975a2eac11b8ba5174224e4133805503da2ea25d6cba5174224e40e08ba897572e945d0893904c609cc5d4c94b031e243a5d2cba51756255411b8ba904d12eae5d282671753072c0e08925129605cc4874ba78d3619ca5d2c54d0a860494090811d130a2324471842f12f62db44b983f507a61eaa331c6910cc52e8e10f80b89743071c0c34b9f811603425cec6890b992e6e012804497330dbc1b58b9792e62db44bd4b9582f2243a5c9c05500ae09a2337c2390b1916fe2df866e84cb0a24133426384ca016c1314b9180ba099a5c7c2bd171b114c1e24b8b82a605542ab45c182be085a2b3c5c10d09039e06180e685bb159c16e83d4971307ec1044b878ae208e42c74b858b52162a5c1c39d08222dfa5c0c39d08aa2dfe05383c68bef1a6c2fb46318d0218c22ffc6410c9e17fa31cc69b0c712df65bc855696f707ac0f1806096f3003400784a2807b115c01e813d01ed2dde0e2818496eb114c28082c706a52dce20d85ab0b15192633f86810c912dc625785a507892dbe003800f05a10cb614d832c96db0dd414d833496d7015402c846696d3016402e814496cf185c5b2c6690bbd2d8e2cc86550d021a4a5b0c37505ed2d7e1bb833496bb162c2b6856f05fd2d6e297853903860dfc0304b5981120e9a5abc5450aa20fc25aac361071d052e227835c828f052c02a814696a714142d34b5185be0e2c5a7c6110a3b1a24313446583861472196c3750659118e232805d08c52d362cc826f0d1e1a443034b4b88ae169a5a4c43d064e13ac21885990c722d1e34d868c968b07240c34b438ab215fc2548b418cfa194e3488652967f141459ec44f0b4d2cee21e832708692ce62a8854709ae134459bc1cd02d116062ac85650b010e861cf83a10025092e0fc825f04a2092a59ac43908b60e6c218417b82c205ea2bec5590af9) (ReplayFast.packedGroup 6 0x5c44aa81b506d603f421788c716da23c45d788c0918f143407e88ef175e22fa0b8c17101da00040938bbd0a1a017402d8c5d12990486076850d1866185c090824711310dae02e805b118e23944b78c5f06d5231e62e896f06ca25b244cc95912c22db4217895a8c2f2f34602450d800203b461980fd0a1a231c30b88e311a2318c0da80528c2f185c5e5850d01da30cc08b8c5a8c2f030c6338bcb118e14340768c3301fa031c44c80530c2e049445ec92b036a259230bc0ed1866000407e805d024e25540da88b5126a0f4c21780af1262177c19a866905160a5430b82df060e24b244ccbcb01fa17342e886890cf217942ee88bd08b2049444c812f825e2ed245ec5d10cf217742e686890bca319c0b880ed000203f40938bbd11d622f45a8c12d16a2310a45ecc67118e03b402e805b118a10bc460833516ce0a5445e4c67979614340768c330242316e495896518b6319626e895a98b703b461988c701fa2f2c2868965125606d4029805d00b60cd45b3829512ad2f2e463850d01da30cc07e8bc100a6174433c861518c6316c08c811501da30cc02e8247179624cc45a893512620c2c1e9833505160b7a631c8c70a1a03b4000805d00b6313c19a8b67052a236262dc24718b531861e0842898b7030c0768c33118e03f42868bc100a6174433c85dd0b9a1a2431385e500ba24cc473830b17be24d4217847112620e2c62cc33706613146185802e968f0cdc1c543d187a22d1a627c0ed18660004614cc1711c52f7e00080ed1866234407e8123116a310c12f812c979704645e64bc183662f025b3c5d10cf218541458011060e31641704949841e05a2463c50d0c570dc41b189808a1b14341b1897e8a1b017402d851b0a42147c25c80ed186603f4286893712fe06cc18580530c5617441c68679066e185419882e1051e25e2315c62b0c5a19e430286150bae0b84029828b051e06cc19a89308a1b05c407680010a1a235c5de88d48a1b017402d851f097203f44b1897f0242049418588c70a1a260a47ecbbd12a51436040850c82e305c44a4450d87a602bc5b382e282e3017402d859b0b3a304c286800101da30cc43c897102e203b45e5817911f92f2e000824718512e6615c84b486d72db44bb4171913223b446b8961022a22ec040842f01fa0dac02985d10cf218544ad817116da083c4ac890387a62fda286cbcb03b22e64076805d00b6146c43c8bcb186625c400089030a1a313a5e8c67917a11436076805d00b605e4286816911fa004426e8c508a1b03f428680530ba619a4301820f04c12f4e0ea8802979703b402e805b1732146c43c859b02520a1c401826d120705e4481461b8c3625cc1b4897a976b258409188ba9733166c2ce853892e306a40d6892a9247248c0dc81bb122d248e49281b712c924364928175121d17a62f4892092172f4c4bb48e9919e05dc46948b182ea222a454c4bf18b5227625f891e9133046409288ec9113029c1e546758d2219d42a045e982ea242a097c0af025e176e1e7811d88d6118a076c92300df05d448640019162017402d889917322264619897111d2044c08f811d114603f4037892b11ce01a42ed80530ba203b433c800117a1176e61988e700ba016c2cf85430b3615340dd89390a3e1334243893307ea24bc23883d3109503b647481131866239c034811d125622644b880fd00aa016c2e685d10d1219e42e385e50bba02b45da807d04d609b4067892701a607b4076818d006901be630897111d2047407e806f0002224c05681b3179501be630889912e223a408e80fd00ba016c03780cf001a003c03e8335015a177c33485d30c2e014c0d981b502d6256c4b284b9099a2f7c4ac406f8226176c037811d0bb606a4069889901fa014c0768181115106a60d981a91279176e44c80fd0bb63184076818300a503b64b888e9022603f42e885d30cf219a42ee80ad00fe17a444480ed113931860898c1e8bb7034c619811301fa00c403188a902fe064c02985cd0d1217942ed48a980c622644b888e9023a03f402e80350b8a172c2e483010cf21a2c2ee85cf0162014c1e783d3036606d44ac8965099a0bf244ccc3312e223a4089811f023a03f402a805b12c223d449a80690366318402985cd0ba21a2433c85c70bca17745da80ad04d609b403e800100fe251c06788a903da034c076818d006a2262630c11f18be25dc5b6896f06c625f262fc05d00b60da41b6896f130a3176266851e92e325c408f898292e325c4458c8b1124525c602e805b12e22e661b9836506de2e6428f84cd12d925c608e8963186625c449b4bc1837624e24b8c9710c2a19e42e8811301fa06cc60f805292e325c462e417180ba016c4ad8b6d066a2564008828b07a62f040b84c5d841e017402d816900220cd44bc4971986625c426e893692e3083c474805b02de12e45ef8987099a25c262dc30705c1316625c816a98af11c41c8490984c2148413581f291d3228c463406f80d201bc47448ff82ee05d447f48e586e62e62458c11302ea047c45888a3023a153c2a1815f046a23922f4c5e90bbe03f405680b100fa116c06780d3025d2396472859f0b36242c484848708e21f6a60fc06900da23ca5dac0fd015a04b403e8c1e91630474458821302ea240a099c053176a04ca458c8a302ea22c260fc0d3019d0dae1b5836506de)) (q (ReplayFast.packedGroup 6 0x1754321866b06de0f44171826b10de116c098827910d1185e4a982e30516116c5a3833286df014c2e886790c2a1734344862712a62ec41458521066a0a4602c81f2851b00ec1468247052201ac036895d03822512148c265025e00ec146824704c2017c19a82950516069c5b688e50216014c2e886790c2a0a440e08bcd06de12fc43a429184ca098444c89171152255a146c28d052216e6034806b00da25744a2851184f223ca148c03b04ca0a3413081b5025e2db4472810b00a6174433c85eb0b722f3428888e5021609840da80530ba219e430a85cd0d12189c215842d0c2e12fc5d8817709ce0924121886d0521185e43a89168b730994472810b00760a3413081b500a6174433c85eb025e2db430b810b036a014c215842d0186092412185b9097521ae4ac82670cef09cc4a646178a2225b22dcc5cd0d12179400085b90a1b2564286827908e223ba25dc001122e12ec13345b98baa190c33585d10cf217ac30a81b50002053c25f83d102c621bc2dac20f04d114460da8001123e25740a784bf04d2083c0b1450d92b2099c13c826b026223ba146c2470075091614a807706b900ee132800100760914619892b039609a41338879041e089c1358279116a239c04080c31791091601d8245051a071c0de834d922e05dc49e428d848a099401d8261025e0004146834d124606bc0dc8267122612ee1398914869b062c0088333066e061c0c6854316da152c26d88e50216014c2e686890b8e243c286834d03321442130c95512c9091601d812f16da0994472810b1272244449581b9048a0a342dc8260848b099449c89110372185c097805f06620cd419b828b048909862ee800104d2083c43e88b5181624a201dc12f0076017c0d38331066a0cdc14584bb1866098225dc12f0076017c19a8011097606f40c482650a8604bc5b6854b09b60cd414a8331097a14462cf859b0b3a0d7429a8043018622c225ec92502ee252a25dc12f0076017c19a828b06620cdc0d382618c2e09162da8932807704bc132828d007630cc30b8c33178210ac216842f1266091402c8c62848b30cc499830b11ca042c5e080530baa190c33585d30cd2180c2e886790c2a17343448627127221ac122824107a212e425d84bd0a8219dc338866704c2249c291838d09d6138a130c16f02d6083c0088261066609ac19b81f30a420e321e8c51109ce0a42146c06b00c601b449989450332225a01dc26504ba248c0978b6d11ca042c02985cd0d12171c14683d1030e062c0088333018600ea487c017007100ee19b818d00a6173434485c70a86152c26d859b0b3a00ec2868199008614d4458c77d0a161de2286c8b111190f4613288e50216097449180530baa190c33585d10cf21854215842d0c2e21ac48884bf0a22091412084e712660a46185895305c60a441e8428d800224e40c3818b031a0044199890f066e0a3400d8039113504be217812f0a1a24c4123895b0396070460f450d986606f460f412f885e25d4036826512f6239408580010a1a24c40da80530ba219e42ee894f048e256c134820f025d253e000891d048e256c1338177129e09cc4a14c4386c20a3c4a9c30b05c124fe1398952825f089c621812e86df0dbc2dc893e98cf01ac0318890927f18541708307123205dc49f4c6386620cd419b828b0b69317e313838c98b7247c627c1771289307e4a18bdf82ee24725e6c91b179705dc4a04bb186ca01b4185839108b60b8a5b3c2df079e02ea132c0c3018e09945b38bb1039e2f2c4b04bb1918a00045e5896104d2099c107826b179223d45d8895296cf2d9c5ef837906620cd419b828b179a069c0e7895d0b6a22625e6c59d179a2f7e5b3842f04ca031c0618001025e256c0e7826904ce083c1358bc911e22ec44a7426584ca2f2c4b081cf1816254a5e5c2470bd324d461985e884cb2d9c5ef8899039e00041338c0b085e167c2ce8bcb06f20cc419a80610a360a540f5826506b92f7e2178b6717960de41988335066e0a2c5ef81a7039e16d44ae4bdf8b3a10bc5e58bcd86f20cc42cf8335052a0d74000859b0a36018403b85389797256c0e78c0b129d2d9e217824716ce185c6198121175f07240c5801106f20cd25b3c247085e00042cf859d16ce0de41988335066e0044145829506ba2ebc2da8933176b07240c545b580da0c2c2da4baf834e06b4030818b00ee249a5b3c9310a1b30cc090c91d02ea241a000c001024201b428688de96a326141e988c88a1b143408b812100da03b46198933048e2572286cc1f024303b4000805d00b6143409088db16da317462748eb86ce2fc245ecbbd1251048628680ed1866048408b81191132091c30b412f918a10bc46041218a1a03b402e805b024204944b7812f117a23ac5b68c5d048e3072475c1250a1a03b461988ea917b30cc4978c5d117925be4b781b3036a256462e896492df30cc495892f18ba2f02097c0fd00a60484061896f0ba219e42ee85cd0d121794092845901fa031c123812f11d925be2e886790bba173434485e5024a03b4619892b17be239a475c92f048e2562463c361130122f6602836d12710dae5e088bc82e330cc49b41218a1a00040768c3301fa185c1b58121024e05c44aa81b500a617342e886890cf217942ee80c3118e23145a888f4918f030c0768c330a1a185c0008121024e) (q (ReplayFast.packedGroup 6 0x73c609434d82120d32195c00108ce11a42cf859b051a0f74245827912c505360608109029a0cac216832510f22572192c59b0b3a0c92216c32b029a316a195c14d00760004060846708d611a41e7810906c60c2c1958c3307a2098443c892b127a06d429183910c5a18142eb80c500a50f460e6851086570c2c1b1814d00760004060846708d611a41e7810907a209842e480c500a610b419543d1861614440e7834c829b04240a684bb07a103fe05f80ff17de23b41138268897705340df800100760304233814b186611ac23483cf02120d8c185851104c212ec4ad893104f209a40da88f1041e089c07f8c11118112ee060803b000211a41e7846708d60c2c1b184ba8b9701dc335451186c6146c28f8521097217aa0a6c2db0182042401d828d04c20dc40a686290b96185433c85d100a603fc434851111d921a613c895c8b970dc416d800108d20f3c2e5828b051e0cd45f584bd05c518a60dc891e8b970dc40008469079e2274172414d818200ec0008469079e119c235810905b60a34130830b0b960cac1b8814c8bd70b8c5a7839086570dc416d85cd0ba21a2433c86270c2a0e2c16f82e3066e0a2c1958bea8b970c2c08482db01820a34130837100760004233846b08d20f3c25dc28f05be18443448627064e0e2a0a6c0c500a6069c0dc84ba8183042401d837b06fe03044ac814d128221e42dac17712350536000805f021200ec1bd886b0183042401d837f018225740a6894510f205dc48f414d8002017c08480c112ba099c13989508183042401d837f04c20ddc06085b5029a21e4632414d80760dfc2da814c885b174433c86150b9a1a24313830b051e310c16f84bf079e244c2318523085916d62da803b06ee017c08480010186031c2e5895b04d2099c13c820f044e09ac4788bc91181172e1af810900760dfc13080c1036a031402985d10cf218542e686890c4e0c2c1478c4305be0f3c231846b0a160e422dac10900760dfc13080c1036a0ddc1af805f0002031402985d10cf218542f584bb029e12fc62181630b6a256a060c03b06fe042406085cb186621e449545cb80760dfc060814d821209841bb835f018a05342e4c1af0372244a060c109018230cc45e892a8183042401d835f00be000406280c30b9205c406081991256099c13989288183042401d837f04c20ddc1af888f018222322e4c10900760dfc130837706be24c448e80c1837203020b8c017051e0cec01b85cb0b9219e434586150c5205c2084c10900d6018c0368945048e18aa335c1bf00c118ae44b819912650a362a585430519185e2cd859d06ce0c945cb4603861a0c1c4b3414b866a0a54198859d037e018403b814a8213091c08445db839a31722eac37b06fe25ca25ec30b12e910b62358390864b0734609428d8386135c28f425d86fe26020b8c30b05be176c1c54109821200ec0b8832304ba0a345d7862b11d62e5a146c323180a0d8c499425d80020ddc23483cf066a0a54145801116da09741468c33175e062c49181bd00a6174433c8615097a2f3416f82e5060e12fc48c428d80020ddc233846b066a0a541458331066e0c8c602892d085a0c1c30886890c4e0e2c499417182e20a341b3836d12e90a360b881bb021200ec00080530b9a17442e986890cf219a431386150bba180c1468c3312620c944978bd706f6175445a432598660a3c21683251266249c291830b0722176c16f442d800211a41e782df061624ca192c1bf051e30cc0dd805912660c2c62182df09720f3c231846b02de0e441078908851b05c40dd810900760a340608325007604240dd80530ba219e42ee842d0bd3000448d8bd706f622cc2eac469010214361e780ae885b06ec02985d10cf2177412e8001085a017c23483cf17962f5c0bb8bbf016222da216c0010b3e166c2ce8187034a2f2c1bd846908ce01841ee807509150c960dd8109029b307c624810b80a6174433c8615097e310c62740c180a600ec00081bd0332061c0c5818d029a0304098810b12d504c62cf859b06f611a409884668217173c34585b70b9a1a242e38905112a006c08540c180a6173c34585b70b9a1a242e38325003605d448e888d051e0302192c5cf0d1616dc2e686890b8e241c445828f002e03060608034851b06ec08480530ba219e430a800112622444146892f17ae0dec19288b4851b12fc621893282e300ec0b8828c864b11a40408213079e2fda146c939186624320b8c17100020dfc1468325085724440bb892686df06b40db8912864b166c2ce81c918250a361bf826588d2119c2cf854b0a86166c0e1851f09ae04c61ee848b00f20182097c21317ed00ee132803b051a091c4b0812f02610a3601d85e8833306f40cc4131924223f443c412f825e00040e0893f04cd04be0bb89468217243c01a832501830304002403b84ca00ec1468247021601a4036895d0a2221e2085c03b04ca04bc146824704c206d4472810b00a617342e886890cf2189c30a813110f22264124895c82630994472803b025e0a34123813104c10926185836f04870c2c30b4131821606d4215842d01860924121813107a325745de8950826306fc02985cd0d1217945b680010a1a014c2e686890c4e174433c8615037e0c2c098836f8a160e441c6845b066e0b7c145833282630c2c02985cd0d1217942e886790c2a) (ReplayFast.packedGroup 6 0x2f042fa832b126613742f445f5851a228c00080d1001a01f412e835f1862083c194897d1206230a2ddc8b51792239a146c03b11bd099601d813104ba044402f806f0002248c13288df11460344006807d03162fc419481b284bb017c01d800104ba0ddc46f897501a21374006818b126509962a1806f0a960b6c26d8131007615344c088df123e25f425f88a311860fd40d7c3d3109d06662a1854b05b6136c146826482630d7c037803b000201b40d78131022216ec6198bc10332228c068800d00fa17d45b688bf00a630c42e8820f17a117d66198937130e175626e89788b7700ec0d78131022201bc49185ba8263017c00085d502620ddc43584dd12d516ee036835f00be00040cc88a301a2003403e818b03662db448d88bf042616ea0d9c35f0366014c2e886790bba0e0426e891d071623021c0c8c9071624920d9c35f122222d410980530bea2ffa0ccc06d06be017c01d88db11c62db460b88dd0332061c4668887031a014c00d833b17c600e20d7c05f00de00040d788a301a20034042818b178204bc0b584b903660ddc3148243861601b41af85bd114e006448041b380de06bc097800101a2003402f816b1862083c25c82db070200ec088805f000206bc068800d03162f0403e88a300da0d7c02985cd0ba21a2433c86270c2a177412180ad118904be02f800101a200340c5807d1146153c2a18235025e0ddc0d98629821a232446085d789ba22d20d9cbc100da0d7c0d9828d00a6174433c85dd0bae12fc464838b842602b20d9c2db0a86152c26d806d06be16f448e81b3118104be451854f0a8608d416d805f00020344006818b00fa003c1af803b02220e041998337025e0b8a1b1c8f901d6226a171c2db0a86152c26d89851242231425f81b2825f2f04185806d00a617342e886890cf2189c30a838b0492116c464812f12490a3649c84bf1221099648888b50367084c3f141af80da0d7c01d88e3037604246198c1706ee044447080530b9a174434486790c4e18541244109807630da037c329038600ec000859f00de235c4ae80cd01a20214084803b184e235c449835f06f20dfc1be895b12c218b44ac406f8652070c01d80010b3e0b8c03788df024303340688085021321a4030406f86520b8c01d80010b3e06bc03785db11b60334068866b010a21a2037c32905c60a345b681af0386146c03781b30076000413280610222042403c80530b9a1a2431381210a420ca41938b55130611c447b41af83860ca4171851b0a42147c25c806f036600ec16d836306160a340d7811100a618a42e685d10d1219e4313861517620e3462c8976865300ec000806900c601b4479889701d6237a171c03b06fe04441be837906be01bc0d981c30002014c2e886790bba0ca4436867711be0b8c45180d10c56230a436c03b0002236c45180d1117e003403e80ad041e30c233bc03b000218a446e897711460344460862b80fa173e1e980ae865301bc0d9803b06fe04441af80530b9e1a2c2db837d06f2070c194814b10da25d2194c03b0002236c48d896b01a2053c194807d010a001400c88a4829700ec1bf811106f20d7c000862911ba25dc48e88a301a2230403e8213120501be0e1803b0002167c315806f186624cc468814b019a034404286770cd621a603b807901f519de01d88d1114622d400080d1010a227c00c837906fe0df433b893510d618b6194830b07a600bc16f8bbb0b8503fe01d800111ae18b4495406f83860004434851b01fe01bc48848698c56070c01d837906fe0df4434886b0cee04440db886c8c57018c036862a90db0d7c0e1862912fd21ae01d800111b618b4497486980760004467862d122119de01d800111ba24c4316cbdd01a118a619386048223043408888c511462382302c30b0b7a014c25c85cd0a321a242908c5e8b7b16f462145eb82ee2fe22f4cc0712d9175e5fd89248b9325041be842c8b73251c1e988b68a23172444143d1981e06c4489414b86be0d8c1b3836102122e5c23385db029625aa195c98106fa25b2171c37f12f906be185800108d2119c1e7846b07a105360de806081830c2c060410986ca0d8448540ff830e07a403040c185b60b7c171828b051e0cd45f5897a807704242dc803b0656030428881cb182a21e2060c0ff029a00ec00080c108ce11a408488690b3e166c0d7896c865703fc62d832b0076000406085d686570cac284814d021225642f58b6d18390cae07f803b00020304233846902120984195842d0a23042407f895c8657167c2cd828d10d206be1ee848a81ff05340608109065617a4130836701fe21e449e81af0a2103fe08480c1007600042348467029a0cac2f4826106ce30cc1e7859f0b3606fc302826904f2083c11380ff09160f7449788bf036a3042302c1090182053419585e904c20d9c4b785108bd300042cd859d039a176c28d895904ce19dc29c432b829a00ec00080c108ce11a41e781090b3e166c195826106ce17ac2eb85c9179a2f5c1ee848b0c0a17a40838177116517a61b380530ba219e42ee81770bd1181605f8bc3116e020449d8bf68bd7248c28845d788ce11a42cf854f0a86166c0e0827904ce09a4245827307c208c2288c14d007600040608469079e04244ac8bd7117612ee0408107069b014c2fa80ae865700ec08480c106560d34216c59b0b3a)))) (q (q (ReplayFast.packedGroup 6 0x258408781ae80a300ec00e8c2711ae0004068807d001a001407f8199122e30cc49580c109ba09840e6805100c6043c4b0806f86fe0c92031c04f00a501461af83690bb62562027c5d10cf217744a480ac803b001401d8001003a2db40318c33018201b4037804f00a204441bb8469066a0cc40a583cf05160a5419b88a307c2234c46d88e30c060b7c46f86110a3a06b2037cb6d064600ec00085430b3616742a6806f172e2f5446d806b11460344007833506660d7c1bb833700a625b429a890b07ea1734291868910a6189c22d838e80df2db400085430a9a02bc03780cd01a203fc007807d010a0cd4199835f06ee0cdc1fa812f02e206be02985cd0ba21a2433c86270bba06b446185cf12f906b61858523071905c64558981003230aa097c0d30b722284493894500320c2c0c085c50f56010c448406f8076000446988ad11c601ac1b880530b9a174434486790c4e1854037833505160a5446c830705be0f3c1e9846911c102be01d80011146234c471806b06e2014c2e685d10d1219e4313861500de0cd4007828b052a23641838b6680df00ec471837111a601ac1bb88df04922382036c3790649018e002801d16da0c8c03185b517a9018e002801d00da2db4000854f0a86153403188a301a208d40078335025e0ddc461891f12fa0fd410983d30fa501b601d800106f20cd400780d111d1007600e806f186609944518629003a01bc619826500020344042807d001e003400280ff11462f04036817112d623044538019015e014c1af861712e902be2e685d10d1219e42e185dd005e02bc0568301079e083c0d44171803a01bc619826500020344042807d001e003400280ff1146042c5e0806d035a05c402941ad986606b42e685d10d1219e42e185dd172a1374497889f17fe0064107802f015e0c041e781a982d2017c17b406f803a0014000859f0b36167403188a300de043408188b71192230445780eb0a6a230c1ac88850a460cec37d406f800a01b40378bdf17a901be00e8923000a018c037817186da231a037c00101a201f407f88a300a6174433c85dd00de05dc47d406f916e0e2c489406d803a00140378c3304ca228c07f810b0c52099400080d1010a2f0416d861b035201b4453801900a6173434485c3097a00ba036c00101a201f44518bc1035a014c2e886790bba01b4286846880db2f0402985cd0d1217942e1800101a2021406680d304ba01b40b884dd06c609b409641a984ca0004068807d11460b6c30d81a900a6174433c85dd035a06bc26e8b51015d06be2e78934835b175c46441a9918225dc1e9834c8217250c49384dd129501be16d801d000a00ec03188a300de04440a5812f04b901be002801d1246018c00080d100fa00342a188a301fe0b6c30d854d035201bc234846707e6104c379830b097a2604085891e80df0074491800500c6228c07f800101a2003403e81a905b6186c02985d10cf21774037801d000a248c03188a30002034403e80ff05b6186c0bb8bbf116e16e45fb41a980be062c0d9401d800a007419280051892066600288fe829700ec00085430a9a04340818111115e11a4233813188fa0fca07fc00100d201ac5ec8c6680df22cc5fa80ae80c700ec474401d800a00ec000805f06be0dfc1be83290222007445180d1001a01f40c580c100c6250445f80530ba219e42ee8177015a252448d4063800a017c000801d01a200340c580c1010a00ec1bf811100c605ac25c806e818306a44b8892680df090c4bf406d8652227c499801918a1018e0028c5b000a0dbc194805f0295007601d837f02220ca41be835f00b2017c00088d311ba237c47088db035a18142de830b00a60cdc19c833b0972173446c88870a321a2401380490a42189c0c6839118ae077423588cb04d60522002c03b000201bc00288d7184e09840688893001e00740da84dd12b62db419a895906be0ddc194895d12c20c2c0878900803b001407f81bd1255001603780010b3e16740988005186606fc090826506620cd4122866a800b04c401d8001000a00745b6833511b6003c068401d80de248c0988001021204840de890d0baa228c49888b5021a0004068807d11460db426e8911116a084c05685df0cd2174c029806900c6239c075888e800b01bc4918131007600040368469079e03041918331066a0cdc008800f05160a5406888d911c6233c5f3801d060e0dc417286110c261864344868b0c86183c2db85ef05620abc61c803b09d2124443388d1029e300c0028175042a08441cc8ba6818304c4000806d08d2119c16d806f0a86153408488a302420fcc0de841308fa0ca406086f3061612f426e89328183000445188c91272249447c82130a1d01b60378923026200ec000811100da0c8c19a800f05160a5406888d911c62f9c183837105c2185433c85d10652014a036c54300de152c16d84db124604c4000854f0a9a186c036828d1146048411a83f5037a066406084dd17d625dc0d788c081830004068807d114600ec08888c916a224941098bf700d2018c1b1406d80de0b6c30d803b0222248c09880010a9e150c036832b11460344090823500fa06f40cc82e300a6174433c86150bba03041c083d3178d0cae03682db0c3600ec47188cf11ba12fc2de41218b3e0482132c03b185104c6037803b0262097408882651866) (q (ReplayFast.packedGroup 6 0x142330c44d081a16d232fca2f01ae27b232ec65d0326063c509465d940e064454546578aca19562ac8c2e8c9f1244157464d864e10c2321c397065119060c08327159229041098aa88c6f12440c0832709c503de2d280f68bfb13b40c0824f09c206cc2fe41ab825e06ac158462b8aa6082a314c62b0c5228cc06d8a008bf317ec2fc462b8c56293a319c5670651144628881208c5b173c171462b944e037c4fc462981aa035c4f8462781b6280a312c1c502a205aa311c0270091055e0ab81590aad187e59a840108b618ec32384768c3701e413d81ec8c332ba41888aee8c2f0df417e461596820c92309c451081a0e745bf46118a4e183e2df86828c1b07040f6460b848605fa302c1cb02d1180e04880d08c03127c2fac5750aad17ce02c80570a3517c61bd82fc8baf0dd42eb45ef881a104c16841f5833a01dc02441ef83ea015c0f745eb81de082a2f4c457008603ea2f2c1c104d1178e1bf84648bc3123c15745df872a0fe419445dd889a169a2edc44d078917662a185a68baf0a6c17c45d58b52169a16cc4fb0a710b3e167800b05b1174e2c58545096117462a984b48b9f08540bf45cd8b56169a2e4c43908ed171e3178653056214fc17145c58aee0fd22e1c577045d16f616085bb873a0f222dcc5b3090516de09781b309c516d61ce83c68b330b1c25a45838b5e169a2bfc5b3027e0a120eec1dd02fd150632384748a471274009451d842a1a142be45118c620ca2287c5b10b4d129e24e849b002504f621d84a6826f04f409b80608a1b029c10544c9985a15f2261c1ad0c7d12f633f86648957124427144a98b66169a253c39708691226149831705ed1216013804680c72fa43094035803e019401a8063173a171a01ac0df0069046e22880fa8117046c04580ca86b714141ad44818912168c242442d8122032a08bc117029110ae26184c90aad0f8622a85a687a70a7c14e855687a3113c1a943b584660b421d9c27d0b4d0ec60fd820682470dec17f40b9824602e21d7c1c303d90eb602d8142836b06d45f0439989fa169a1c8c4530b4d0e3e0558087040d0e36207839d171d0e2e11982d48703015c02a826686e30a4c168436f80220b4a1b5c29305fd0d8e022807d008d0d361be829785260be2119c299052e155a116c22d017501b601280ef00d908b62bb822c845708ac2a4823280c7040403143398aba0ec219bc55d07690cae2ae83b2865315741d743258ab215fa172c5590b050b8e2ae83ac85c3156c25542b18ab6129a157c55b09510a36340863685171a0432a41718d2205c213cc6910c3d09b634885f284cb19e42ec42618c1a182a12ec60d0c01092630685f0848b18342f142438c9e1932113c64f0c81085632786328423193c31241dd8c9e17820d9c6710ccd06be338865e835b19c431141ab8ce2195a088c69b0221069e34d866083331a6c32e41838d3216620bfc6970b3105c6347859882971a342cc412f8d2a1662090c6930b3104463398540821711545c141098ada2e12082c29b16c103fe000887e81db000443840eb822a2eaa060c5af0a7101b603a8047008a05140368142815f16cc59e40ad822a02e203ec505034101be20b856f0b1501b62d98b3e80d711fc24085a680c701fc0564053801e0b5a028c2ef07e5013e041820a807700044394039800221da00ec00110f500666258038800b2204000c001000a006407681cb04ce09a4135820f044e00ec027827917de00741bb8120809f00ec076804f000900ee00280ed0002072c134821d183200140768001039609a41138c3300322fbc5e2826504f201ba00ec00101a201f406680d31146006400e8bc9021e23d200ec8af020a231200cc00500320ca400e803b009f01b443c403b800a0064194801d0002072c1348227041e099c1358c3304f200ec06680d1009e0484069807d06f216ec0da895480770004002832900d6007600c8001003a0424068800f066a017c1af83790a22014200cc329000a018c00081cb04d2089c10e82671866166c029803b019a302406980af10f20a240758c0d000a228449388910b92251400c817f06161712057c03b0002034403e80cd01a60014134820f04ce09ac13c81830b7500ee01d818311a1014e00280630002072c134821d04ce166c05780cd01a201f40278289027601841af8053000a00040e58269041e174433c85dd015a001400081cb04d2087401d88b8809f0004068807d001a03340698005039609a41138279024201641af8bb700a6013c45740af800a018c000806b839609a410e803b11a9018e002854f0a86018c03588a301fe30fc60d8273046101ae0358069000a00ec61a88ca80c70014000854f0a86018c0d3826704d209ac10780af114603340688bed0462034c006807d04e6062c1e885ba815f001400081a704ce00ec46781ab1846234a031c00500020424068800d17b6018c00e8005015e25542f5810a815f018c1af8005003a10b2031c01d000a042402881c7039e042c4aa842b09ba2f7a028c00101a201f406680d311460014133826917da09ac10780530b9a174434486790bca177409680ad115d0076002803b0002153c2a181c104ce09a41398c250461001601d8001000a007446b893d184e228c06880ff001a003c03e805112b62db419a833312b2017c1af837906ee0cdc0c5836b04c2) (ReplayFast.packedGroup 6 0x1382513cb6310d9130624985690a1605842604a138c7e137a503c3d305fd24be156892e94030fc41f9837b08cd26660e680b2931b263437246e993321ba24fdc501057e12da2a0c4390a8210c24fcc4fb0961149e0eb852693e30e8c2ab49ed8b021f6a4e2c1d711b126fe1918352933f08e45c444338c7210ca4ccc3fb0e1d26361ff87009317028c10549898b1a16442b7842092fb25f401380f8930f0b142594827888e209a4c2c377065d245624c891493070bbc18f4981893212ca48ac2ef1229242e2b1890a92ff13ec25b481b8876206a3ccc4eb09da1e624bec0f501f201d4024497b872e2cea4bcc00900220b4240dc439087a206a2fac4990be925de20384090dd11e9e27384ed0f4d25d641f840b1019159e24984c08673159c19c497383aa09ba4b8cb2b14fa11c459847e38aca15843f1496f814e11544b6c3cb12d7155410549678802102c37349658dd2100c387496392c62c0c2398a6e92c711bc2368a6a92c329b45808471160d257624e815a92b7017c02c81f092b303d407c8075029106160de818492af052c31c8b3a92ab13ac27687a292a713b427387bc92a3116c2a08b348f3f13ac27684e70f3d253e27584ed0f41253609d828692970e7420883c49293135c269894786fa0bda486c501121925160b8860704e118f614a833287ab0f54146c28d0c79250e2ba84a10aad2506012893f80ee011249ec4390e9d13262ac84c892770f14153861492732d042be493780520b4a170c2a705c120a62b985569047208c3b184430ee1208e225844510511dbe3b78443088a1d7a3b7c82308961dba49ac9351056112c3b94935888611143b2493389f6247a498c43d103d231e27f88c68c2b13a430a886c925f1a04436492d855621bc340c6810cb124ae27a82ad0c5924a615685c6924705745a149139246244a493c44f090516de22382570b6d06660cc867a924b123c2b08b428a4712dc25882cb0a45248e62385389243314c29c48af80f20eb40f6462d8aba18b22dbc2ad09d615740bf81210b6e08441458347032622ba43cc2a110f1247e2d4852e8f3713a43cd437986f201823cdc4ed09d61e6a48ec1d10341246e0058046923313ac274882e922f0de429a45cf8b9e0cda48ac57309a1244e1bc851e855f2d8c157491182561c6a487c40b0dd51926324857c8ccb1994145886c8bff17fc12745418c76150234dc3a300251826304857c895713a42554215842a19620acc159096104f6061813c897b158425e869a921b0afc429490b87fa1322484c24308f1241e1bc851a920b05c433e82e492071264481466d8cc619b429249038ada1342480cb590aad23fe1d285568b8b0e9405a85c491fb171c33e46198c322712322c6390c8923ee2d784868a3b147419b48f980b6052247bc50b108923d616584b4918f079c46348f3837a07ca478c67d0af923be20283f90dcd23b620087008b6f13a424885b68393072428d45fd84a617f2457c4e9115d039e12a80e690df13a443748eb89fa14e2334c44d0cd1086e0a9821a9127115c44942e189d20b8234dc4e70d35177e22085de91d316942d088e291cf0dec1ee848891cb0e1c23a48e38832120a470c13f10d5237e20783c48bc3057427b85e091bb06fc0b7421b843605b225ec4bd0af9236e2a984d691b314a430782e4918309ec4604877829e21da3a6c25104aa1d3246bc2550ed922be15682e0905b139c27584e91059189e457862714a1235622683c691a710fc35348d18e4a1bec1568708919f01e424048cd8aee15d417d48ab861622aa465c50b1029039e21f80e69193128400948c78b6214d2462c15116ed230e0f684ff03e5230603c8143029207b40f9851988a216bc44f45178a2e017c28c48bf804e011245ec4f5056121d62b0848f10ea0c9245dc45701f522e611e88b783f6082a45ac453079522ce4db89c102e626ba305c60b08f122c61d38556915f037c06a89fa915b14045a548ab96220c4458f48a98aa20f2a453c429084e114c1ce83ca914b0f0410548a18302092a2b3c56705c92276450889d13bd228645288a113cd2296186830b1655228618489e4913f13fc2d346438876190a44ecb1f062a2c8244dc49109d20aba44cc5510a8a0fca44bc48f056113661838b1489ab13642a284d4912b114c2da48938a0a010c1ae488988aa2222448c8911332262406b8996912322444c680db133d224606f80d513151a4e27d84ae80c713dc349403780c600da447c17302ea26fa446c0a70419222e28185d1040d221e28184b6910b05d44f248838932135a440c5510aaa056a43fc37d05f121f6534817714c921ee02e80590291041e02c80570a3d02ce5c581688103041c04080b290f30a8c2ab48778362058a29bc3c1063d14ce29985a10a6d04de09b886a8c7f06cc31f48758cfa194c1584873873a21c62bb855690d313d4434486f855621b624882b090d71144243486985520ac2433c2ab0b8d214e24c84ae8f5707fc050820a8d37142c24984de8d330ad4162801280a7001c029404d804e013234bc56f0d1d1a562b6868e8d131a24258469382ba0b8231bc4eb0c6d1a462b6858c8d1f16b42c6468d8aaa0822345c60b08ed1a262a982068d030854171467989f6169a33bc45706b119ce27d8671893212c2335c503034519a620c83c48ccf159419240518ae6))) (q (ReplayFast.packedGroup 6 0x97c125826f02fa2472556c25f150709445a64a39977a0fba51ac1cb02a705a40a982069463057444d4a2d839602ca150c2a10669171e2e388f086df00241b74a2b986207f41034a2983de289e2818670944b140c25849f784a2304a459cbd70025085e0b0821690df22cc437817702ea2a4a437ca8302f22ab2204c86f081224e24f9c661089a10344f7c029078919361cd864c932f140425b48df88aa0f2a307c39d11bd14a606f80d513ed12fe2b4816118950ea62ae844902e1088e55b8b1b097e2ca2076c0ed13dd04d64f98a2d01ae28d2076ca2501ae28c2072c60f0a51026e0b7816b04462e2a00fc129003e16cc22683c10915007e03280e501da007c1d4846b04d604d42f38265013503b609480e50b661134245841901da266c2d98129090e122c4738a3f061628e2076c03102361d62017c101005d039609485b3089a122c20c841b1452206422681290b66122c20c83c101da121c47380df01ae034c4cb811f01ca140c2828a2a81cb04a42d9844d09160f0420d8a2901da139407180e5054e31d416387270ab6289a076c0df01da12a263ac6fd00661b2a514c0df025216cc226848b078203b42d381290b661134245840d07ee28a2515c0cb12c7001c4b14a2989ca038c07287190ac613224cbca2914560c2c4cb424d83f20932639c6cd00661bfa4b1c00f05a525864b18960838b05440e2816886eb0dd414d82fe98e31b84391812b0d69261614a898498df16840d04c6d89fe0682635c1cd02dd172622d85c8882b16ac20a4c69888a1a2a633c44d0b5e238a632c49f05e6135a5c4c0a71711318e2aa854907e12e565ca86ca98bf08dc5c44c5d887e316e12a8170989308dc1d841b38366312262cc5b1050d24162ac844b04b22412336c66d09bd315e08980ca940f13f428281ee86d32e2c0b642df84360bfc5038011044605b2147c369051e0b7a629c44302e1239622188e497fb030c620421783f2085a017c069025a2ff4017460f8c1e0c92628c5530a8a08c2627c3950c6718cc2be4c4b83f2097c10b4c4989c205f40d04c478aae0ee41054c3782ae062a30fc4390c3d10562b7841486b7010c1ad4b7f89d22dfa270c4e909c123862d988e091eb141447a4c358b5223aa436c4e910d91666280859886af140c606435586ae16941aa4c2f8ab605c2616c1e503be0182615c43d024130a60148b6f0155309e24f82f6882b10542c54c2580520b42490c9210a5d308e0d281a303be062a60fc027005203ca60ec05b00ba146a60cc0b5182f0fcc5ef83f0982b02d41184bd784022f5a609c25f04dd304624d82bb095d26364c684b68997132c2ab411b827e046a133c12504cd303e2ba84d6981b12742584c0b9866134c28a818a91f3015c47c4c09822603423f3c7e71009301e24e89f893e315dc4f84c059546279c0ba8abc9807041c29a4bff834606940f0818a97f707ec3004bbf89f6160c2a584b0958b0b345df4ac385760e7c1e54a8797e214ca542c2f9113923fe2b988fe942b13ec507c4b1141b154c24d849d122d197632e8ac3141a06545424a0994122b1450a8193151d2826504818f032a283a504ca0903222a1a0a4c07902912fe60de818697e3017c5f84bb380b62eca306c3810c192fd608383ae97e301640f64bef852a004a5f6c1e703492fae2a984b097d316c40f381a117b60a1a01ccc0d007125ce12b8972969f01545a74be7839605aa5f1c1cf0a3d2f7e1bd82f88fcf097c3f34bd181a203d248bc98b17a121c62ac8904845b07ec438422b845a08aa198c91706612f762ba82010aad259e1498bc892cb259c4b24a6b887229aa5ecc08f0aad2f5e2bb88fe97ab12c42a9849b093a2f461058bcd813a004a5e4c1fd03fe004a5dfc2bb177d08061008bc89797017417c4bc98406004a566cad5139e05dc5584a5d839a05aa123cacd1612091c52e4bc7800a160a5dfc0a712ed25665df8958931b0b4424d84b092ef1eac10581fd002505660ac818a92eb15dc1d282030aad160e2288582880b10144bb8974917322e4106440590322124202885a91df23bc4c64bc588b61c625e0c02917820b425e1c203041519de0218676978307ec11945cd88a21732043c0870112155a5dfc11901e90d6e22b835a977b02341f9484f8ac615844274bbb89e219525dbc04303452ec622884a8926310ec4984baf86f60c7a5d3c6bf08121aea5cec70d172f10243794701972e2e742048700973b1b9c5cbc3fd080620325cac6bf07fa1b02219c397087610ca378c6f10e150fee38686f307f61c62378c6f107f61c5a1f7c3f301720fba5c7c49110d1138e0be832309c52e0e14982fa96ff124426f4b778fc615f25b3c41309152d8e228848a886710cc0a54b61847a081a5aac56d16a316ac20f858a969f016423440638552018a5a3c455078d18fe31f8b3a968310043884b3587ea0bbc2144b218b622dec1444957887a255a577c57315d3155c464c49f1191250e4a18012959315944914aa9856e0f2a491c49109d2248a545c4e9151516d620785b486330bbc18c46658cca1382327c15d0c9e0b92545c57d0c9f2d04327470f87fa1c3a537c23d0411130e261834294db08e41034a6b887620fa534c4110b69294622b8a32949f0aac40f466f8b5215c43374a418ade105c5c247b389ce13b427487b2946713f42ea44e18922) (q (ReplayFast.packedGroup 6 0x139c2748724843308641314b0f8a92153c2aa8c36961b154c2a4854f0aaa055c6198bb509a5024604880ce925315943e943d588a60e62080c39b07aa0402326c4f51251037622a80dc820310f43264069820201a2554c45315510f4627e83d095a7079c63649f38ae631922dec40f0b79276e27f8bec923f13f448f40e381de038a4eac39d13e5274e27f8be892171574485492f89fe2ffa477c4e9125d1c0627989c48de31c043784665889e2d9a184c4e90cc90c1e149829d07950c164778307061a0c2418289d491df23bc4e98313061e276a4e9cb0d062a274a477c8ef161d29d6226841b0b56120a52cc5450aa6152c097409f814a027c46449278b5e249a2c7c5ad0b1d28ee0e5816e8b8f110c15684070b8d23f647e82e4943b15bc208858a8ad313fc1f042178ad2085a502c5b103d60b622e4c4451285036662080d90b9127b6190836b063d1496278852493bb126444184d1039a275a4d4c55d0a21255e2d98b6292a3070c4eb46118c220c92494c4471251250e12c8120921316bc482c44f090d23be4ee8b1c90d3218c28588649017156c2ae880a90b312840c546e991de1ba43814853805226a2425c49910511ffe1f9808307dd1a6e0e081f100aa17922c7c23b040e15242c7465983b22b4a325c3bb041519160fc86748c4320644088401101d187e5bd8c588c3b05d4559460b8a5a21ba2e7c37f17c514b6296852b0b4d0dde12982510e6d0a561bb829489bf15742e7403780ce005c01b8c428987002400680aa875b015c1d64479801a00444bc852305a90d1e051809d11910d16014838a80eb01d4025433184be1fa216ec0890d350a360fd821197f6250a0eec4a7158d039e12a81dd01cd06b6502833d14e5035e53a8a5901ae2872071c07501c3009402340dd81ba1ccc07084110e31038622986ff01ba0384399841d0de50386226843701c2038a097c3d305f5038e1fb83cf16361cb41cd864d051a0b72070c3cf077a11342d287230706214c58d87290552130a06ec6b5077e114c21b80dd064e03842e8883109d2038a070c3f70afa114c19383bf0ab219f42e8883109d2317206ec44d08a61ad406e86ff09d610dc1fb80e11022103c42585631549038635a80dd0de61ad422684530dfe15641df84370b4616941fb840f08c62c6c38c839b0c3e25445a480e118e20e1c12d8a3b0e621b340f3833081bb0efc22980dd025e13a42e88830825f114c1df843707ee2a94071c3f70aca1f1c438825918be1fba06ec3bf07ee0374275844d086e168c2d280e3070a21642e8885709220aa443486510cb2069c10884df068e142401985350f62079c48287fe81c713ac226843701c60d0c15485d110ad038e2ac8621035a19fc09782590ffe317c4f640dd886e0fdc1c184eb0ab218741a280dd0a7a15f4264868501c6242206ec4eb01ba182c06b895681bb038c06e84790c8a2cea30ec4eb0ab2188430e81ad0cfe18e4325812f0afa11e406c853d167517462d28c7d0ba2082a627cbc9157f00142ab4aa584aa1322508c4a7096514961c3852485470a8c1994a0b89fa16bc59e488595822a9c0ba89ea88e322145308aa508e22a82442c885141605d45328471157d282e4d3847113d122164428aba930f16c427f81e70a7115ae2b583fd189d23b65e4820a8c5718ac25947af855a22f2164c2c911691c7624c89868c93104c4c1454185de220a14ac295066911d621c854108ea14f432447078f761ebc1c387a086f307341bc41918e3a1c1a0c7c191142e282c0c78a108e1f1c3c390870b07f21c5a387c8ed0e1e1c0a476c40711d91bd637a86f9080e1bf24eec30706222772261c43d09d60c9c261864c98fb0aec16683c312ed2b1e28184b485c70e54156844705c52a26054820a8cef31f42248445107910ce2d185a106a506562ae84328327141433b419183222b1c0c98a92832306540c88a88992f168c07d4c7585260bda5fbc1c503452f8662488dc97b32e2c0b544cf8b5e31d2265c4c7099e155a262c4c509952ea622683ca96270df417f41638016251a001c10d04262f845fb8c010006058a040c16317520202046c08d17b1275e1bf851a85430ddc150413182620fd2183c30713ae0c2c589430786060c1c4f14c9582f22a8a649c7e104be2002648c3e307b2155a647c3e707d62e2a096c6d304be1b82034c06902590d261a483b2991b08042e14c8b816e32262bb83f0955f115c1a94a97952e2abc0ba89c690fb21f44d34c8782d608d2642c7cf04be1fe2641c2510fd129b655d81751541292e185830313b128be004801105a9288e27589568c4f0e7441445dd8b5e177209ac6270269284e20c88d488630c9c2758a13086127fe27e852e8d2b08ec34a49fd8a0a2d2a4d5c5490aa613424c9c1fb14d9197e32f8a2281b727f452580db145d264606d89fe931f26444d5898f031e264a4d5c191032626aa46dc54911b526e6461852e93530f0416a4991932226a40ca89b88a4714042914c818a92081a257c501095d22a622982c71152166263fc4eb089605c249cc93910d931f63b384410ee124f621f893c98f7068c63cc077008d31de2418c758b4a14ba609c2ad10d90a3e033828f067600da5ebc48f03551c76203871c978b101c38f4bbd86fa0c7a58dcbc50e452ade2ba8234849f0604127491d98d62374298424b84a2) (ReplayFast.packedGroup 6 0xf361e283cd073e326a59bc51d108d1ef612987bc8a3b165c28e473d84a6095439e474184aa094c3a0475184a209543a8471b96821c6a3bcc4550ef1293638d84450d5926462a08b371229228e3fc88a10f51196e20c87c10cb52116008829d16711f5e4cc82e917911d7e21f875e8e2b228c38a47cd8fae101c3e6475d887633842cb843d0eb916ee20785ba8ff70b044bf47f18aaa152405984f88fab2f245b045fd8af608f45e94223864e088a294c4930bf90fc61f8831707e903b60768529132229323c7c2510f1d11063fd84410fe11f462b087d08d27154c0fe81ff0d321a4a3bcc0a70b69173e2e785328e7f094c12a873e87531de41d488448f971f5420387ca94ef003c0058a7699db029c346820919d70b0c1598bc899d306043ca4a398aaa28e2673c7db080e1f3a672c207041a028c5e4461f84a609443ca413b80ae015402c813b04d2187a671cce30ed2111c3b24ce388923386225881e8bc307f42f040458016011266fc2ad0fdd15062b985408fa3158c2b287d0835306a44a44cdd80be05a23b0c43f087a1d8266dc2bb03fa326a5b1c66116c60bcc3ff475f887a1d7a66ccc1d04d110d60fc843499af0a4c44e48eb8b5e23aa66ac5af0851334e46484d299a3144c17a84d4999f0f244598ccd889a109a665cbb9090112be15c84ae998f068c0d0807701c120ee3128cc6810f021c05548278932220c1498948903b0e9460c4443904e20ec221881c904f11044134bc5978a1c22664c503034932f624d8cbc998f05ac0df81a0998b01e40f84cc39772121a660c45f124132fe64d8976995f10fc3bc498d896e12c44c68553195d2c4e18f8b130a5d30662bb8c18996f15dc1ce8cb6997b127464d4cbb893611ba5bcc1bf013527fe5bc80869227013419045118b5e27fc27e89130a211e3e129878e8e271004389434188b60d0265ccb7912e931a638d84070e09314e27a8c528683096463441978682065a1bbc25506ed20c612987b88eef0e741fa40338eee1edc0198830996f155c2cf83c6996b15ec45c4a238186288a659c3a117b932c6161832090b313ac41841c7838e2162656c009195932be014820a995b082c012892e9957154424f8ca9878e326e0548c9a984f1354269837b184d329e2978059118532962a884c707e927fe2d789fe901313a4275880896c727545b149ef93de0f1a651c9d5081a2d8e1698b6287fb1c641fe870c99431c642008722993f0acc0094c9d810a033a44cc0b51131326e0508012993305946074c8d84b20ea2414c2dd105122f61d18aee900f279c6028c9518622b8a3aac43f0ea91d5e45e8757100d31b62268c6c99170a9c63ec40d16c531b6206848298cb112c62d48d5889e122a32dc0a70cb6235262cc43f0ca9310e32d83c6984316cc610495784aa1d623e0c13f12ad0cc662183310f81310e12f87c2886b060421a463f8ab606aa2ffc0c3073618fa21ac3270736030c2ff84349883111432a463f8c7e18da5e5c39d15dd2cee0618b3a95d30ee40508ae88eab10f43aa4bb980b201740a14aa381f6009c0fa4a49988203e2017c9e7154629240178a7c976f0fdc58fc455163d29be5e58baa91e301dc0f9465b814e196a09bc05b026d196e2aa8a6e8bc3130c10542498ac619520eac077009505ee0ae85e103aa196c124817a917b11242238754826f017409b46818c5a14f4264464d888e0ab42e3853b0a7a1a0445e40c58c9a23c2010c0210189031e2828bb6818b03140638bb88f5f094c09042e384a6195210ac7af042a0b8a620cc0901f52f360518bcc91e701e44794bff8b5e14ba5f2c0830175023604680ba93530e544d44bd38a061a225b9c501015d2c9627a8c2a91b316cc5f244f189e2236258fc0a70a1a15541e3402f803600ba13bc2770b4d143e27e850e94e729cc1054a778156082a539c55511a907b60f6886e94c32dcc20d854711a9295e53089a702ea299246fc1f310dd197e053865e8087010c28281a48b8f13d42e3424d84a20932346c0a70d1a237a471c44d11c5292e2268482946f05e44da49ab888a1322455c25304aa1d0a26cc8ab13ca136458f49998aa615242a7855509ae26644d548ab9156292c4ef49f58b161514259465f88aa0f321b9cc33033d036e06d865e81ab29cc52b80d5146d036e06d80df01aa27d21b6ca7f08e62cb21b3c36706e60db459242d185aa0b44280867094072f4c3de48998aee0fcc44c854d0aaa1d8a0d6c1ad14ed21062ad855d108124a62b1892880cf019c0388a0293e313fc060490b883211341e648b387420f2a3b1c9f11165039e12a80e6812b154404a475d8eb61d8c3ae843b12152fee1bf8468975b122c08c848296cf10f4249850b086122fe1a7848491470ff4384480f88b6203a237cb6716ad11b62378a7b08da25c2237c46f12e11d5e22584470ead1e8645180f28bf32eb407945118b5e113c29c835900ee12fa27cc5490aa6134a25fc359117e0d4a0cac195105e13e43da419589ee13d43d040cd849a17e425f4093819e03340458093001e017417c83f481cf0e5c06181950a2211bc0734bed88c2322a5f4c4f109de20c25f1c16b0c4a06fc0cf4b6797be22624b4c2010aee25a4646436186760d825b1c39d0bb50d861b08018812b0254464424d84be0932065c42d16fa032a5a4c4e90e352c7627487048e4b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d72276cac312da0b344bb418b80ae062a0eec5d103ba082c56182cd17911106164820884971b4c12585650dc20c9434382610d9a04b44b9425f8ab2097c2018c2b0ded097e61586e28497159412f85030dc2092c192425f84be160437086b5088213a439444418aca0c9433e8c8d0e19097e12f83f70af6170432285c10aca0c9433e8653088231f4153886d0e51110627685810aca097c22085fd04b2193c38884030dd5193e2748c588883110439444ed8b82159436f84ed04be1b6c36a8441888217062bd85c103ba0aec16687d48b8316042b2825f07ee1b84327839d0b82196412c86750cae13a44878b488ceb10dc49d8a4c8cb31aac20586a28b831594192867d0ab20e342e086b504b2195463f8b388c9f1c6c274864f04b23162327c6ab08021aa2322ca7303ba336c5b044418aca15ec22081f716c1185616081dc8bfb1aa420186a28b8313a442c458184be0fdc2bd85810bfa1c345cb88b90b822d822fec3fd04bd170605182e68b0311540538c4289db322c30a4441864a19f42ac84910c2a19d4153844084bf097c36944db89da193a255cbc9040d0eae24c862684bf097c2c0857b047a12ac37085fd075512ae2c08730871f10a41f7435d8a9210a451c43238bd2010c47980c684df1a3415d8ce484bf1ca4137825f0b0215942be867d0af608f4274832306ba136c3848c8d0d610d7627486a10db2112432a857b06ee1d2c45c844f06ba0e3a191c5650afa13a4137825f0b021a1c13084ab0b822e3c19145c18aca15f433e855918ba1ac2255c5650afa19f4329886d054e226c248867f0af608f42ac86a102ba1ae45c788a918fe1bcc36b8c7715e50c8e0ec8cf484df12ac19185650afa1a1c13085c11a0e0764649826e8b8312ac2c0885e89570c8c2c085650afa19f433186530af608f444d886d111a12ac26dc5650afa1a1c1308736895723440ae8ca50d910eae0f78658864720042b2857d0cfa13a42c0867b0af608f42ac888d040e07dc191817107561fe2191c5650afa19f4329889b0af608f4446820703ee1a0c0d7815d0dba13040fe85530a92155445c886d054e1244274866306460d6c32284091a110c8e2b2857d0cfa19ec2fb865310da0a9c33187eb0de61fbc3f98bcd05d20a941918b7f0956142411f85c109b51b762be867d0ca621b4153849109d2198c36e835b0f2111061c9866884bf16042b2857d0cfa194c33f855908821c943c6825f11361ab4526894284bf2e3c12f478d8d422e3c4d54443834630e40d244418b0215ec11e84410e4a2234394857b0aca15f433e86630cf6248c5b081f70886329435f82510756195a221c5650afa1a1c13084430e6f07644fb44438886094443844418af608f42208af3111a10a2220c57b047a15942c08ced0e6e1ecc32284410f1d191667685650afa19f42ac849112461e341cb86448e6f20042bd823d19da15942be867d0cc632943f787f88dbb1fd406287ec8d1313ec34445c785762f222c0c58109f615ec11e86888b0316042e386dd0aca15f433e85fb11411b7636e85c68327224c5f781928b8f20042c0c7370b8e228c2b28a8b06ee097e2c0868704c219ec2fb856504be312c0b9826e8e6f228c2e385650afa19f4329889b09d20ddc39b843f10e11cde0ae8736914713fc4518581049719f434385fb04c2092a451c4ff0b8e13a42b2857b047a22e4103854f03fa24bc012838f0bba24f45c7865483d313fc02b81e90f172c3c0d045c78af615942e389390b0219f445c8097047a0a9c346862f0c86228a2e3c5c70dbb160434382610cfa17ec27f824a8b8f15942bd823d0afa171c33e86530cc6226c44686dd02ba1e34062878a8dbb21b41538aae8b8f15ec11e8565111a13fc24884e90afa19f4329866310da0a9c5b0835b0a9e160c36e86d70b8e1b623f7c0c50fdd32ee222887093ff27fc0554aaf89fa2abc1918ce909551e3e3c786549147160433e85fb114526ae4d586dc85cf152451c82e717912d8e2b9839d081a2d8a652c4e91949283e2818a0e994b124449c82a706b522a667686a10ca613a443682a7171e04843228445072619a436e45998b3232f445448a191421b120eec7ab03ba2b1c2a98a889823140c6088357096e0b3465f4c778a0a33fa164c55505912b1624c8cba8c9b151465240cd84a20332291c4070c9912be257852290832b144b744af893612ba336c5591081139e2ad81208677139c3364037867600da23cc00908f1000e0db8002886310f421848ef8b5e31da271c44711dd0d6e06384e306b5342e27489118d5a244436f492d80520e3a204c4090de51cee12a82530e751cd612a87348813165c204853d1259342612882530f192e3e128886784aa1a823a5c74b018a1d323a5c25104aa1d2a3f5c57d0cfa194c2cb859510ce2e3c12887ea9a0f09444004b35966a2d5a1aec505008200a41ae4aa98aaa0814554470f8e1e2bca682c81b10e1340e5da84d49a0300a416b4cff88a610341a98cfd820a136267dc57305de0e7420783ee99f3155c11983bb1849284e50986688db7100c36d4cf7873a19844ea80a115dd33d6096826e87571564248861507560442679c96f19d61432678c96715dd33be21c843f0ee533865b6829507e92aa655482c983fa326c1648bc896830fdc245870e9673111437c4a1385860acc64d83a11425) (q (ReplayFast.packedGroup 6 0x1a3c4c485430b990e26019801f00f60b6c1c482cf000a29421c4c23b11190b6e00f8425084e029c08d8a15004e0e24169829305b50e2605382b712ed0b6e22a8a15014e046c01382d30532317c09f85b106de223c286854f0a92274c2ee862303ea23ec4a684d70b9d01ee2c7807a8413115422b82ce80f7007c03d8b1f003e285401985b10de20b3c07f839880f700cc00f845508ae2854167403380f600cc00f820904761a34210813f0afe312447d81250dae2c82104c01f12de109203dc01f0b1e018e4b786f30de21fca019c01f08aa1144210858f003e115422886e90711007e0318033041208dc45187ab00f60b6c1e0820b03fa2aa4450851302da0134067886f04f6007c06d86b48a272664149861c85b700cc2d888a300f611340318209046e29cc4c3848b175a001413d8ba500c20b6c1ffc16d10dd01ee451820900c600cc11d842707fe03fc16d893b00f60f1c152c90f193506a644787ed02d101ee104803300c608ec21385b10b4a1bcc44e82931125018e104823b1146018c1fb83ff089a176c1cf86f307fe0fdc0d4406380c61bca030c5330a261454030814100f5018e01989870066082411d8641084e16e403184d912720bdc13d837b11f5018e10485b9114608ec320842719fa001403187ab12da00440c4800501520ee410288c9054a10ac26584dd82021372320c209114616e411d83c5073e0e240d486f28b73228c104823b089a109c48343c995161cf216dc5b107aa0024008836f12ee0f0c33c403380661bca0cdcae3192a279a019c8a3041200cc008800912ee066c1e083c3077607f411d85b9113a0ffc5c180ff099630120cdc0330022082411d88a303361fcc1ff844d035316cc320889c8337082411d8005084e018c0198009000a228c0088977077207f416d88a3006607f40048005094200444bb893f02b621bc0cd81bd03e20164076c2f709b100ce379803301da24b44518209046e0f2400580a9041615242a981a913310f2607688a30f5600cc66b801281db228c1048237006608ec00283f7084e0f041e4820b155203b400580270c3a05b443781d104f6007c310c4f10122036a30ec5530a9226644a48cdd091103b61058aa9046e1eac11d8967019e26640b6886f03a209ec0fa801f09e2036e06d817501d90f26104823b1146109c1de84a880671bcc104823b11460014019893b0792109c031c209114611344b6820504761d1c26c40339146082449d80050de600cc554806312850b6e26584d880c7228c4c086f30066001449d88b501522e3449f85050c4100ce104823b000a228c49d82370f5602f41e483f7084e1c7c2d9844d04f630c413983b312da02a41028c9b119207d43ea855f0066077c3f582db090e11640318701042604063ad861d1539018e3e381010fa500ce4c081d10e6615f433e803300c61c04109893d0f191e1652383111485018e329878900c61f1a380ca99156205d44e7403391ea1c0410980330f19084e4ce8213136d1c063e287dd0f0a0e1438048f5806628621e4c8a307920f142d288f48e3f228c49d871e92cb223c437493b8aaa0e7c64d820a8e3f082411d88a3127602a438f896c9277082411d88a312760814002894389b2132c43748f5841208ec451893f0bb623d249fc2090476228c21383bf095124f663984f087131fcc1c4493b8742333a38fcccd07910e0e1c1871f070a1be2104cc49040e08242a785490aaa0a0e2d98a97145628b414146418c82122a49cc4d90c33251c29942099146081c0fe820d0152082430c83c1121f0a4c4654619921e163c1ff86188c4333f43a543ff87fe1882496cb831139243e3548426920f163c47a83898c421e442318b3084132f24104438387060e2437d47118e221bca47ac7f307ff25941ff48f38a8e0a92468cc6b10dd13c635886b30d4a0e1427848cb913a1bca454c4d90de5228e62485e10d521bc4212880691432b4c5da88c69127251c29746198c321bca447cc310c0a0a1a445c88b111e26b40bb8a8e91172aac51b8a8090bf00a40434859840a00a453b82d48e6f00a416a464185ee1cdc5b441338d3e1a7432086a480cb01940994825936a2ad41858ab8902f1f4426448118bc2201a407c00f001602aa3faccd705a91fce4f38b1706222caa3c5cac70a061e2c25447ef8b66122a2c9c593066e1e9a3c5cc23004e0d3c45f8c79076a015c3c547ed80ae016c0a247eb893e135448382a48fab135c1e98012839f073c66c4791901e20423c7c02904191e3650f8311143513764f089bb09ba27aa2dcc5b9113a0dec63a475b862229b23a5c507127e0d523a3c2370b6617c452c8a4b0af2311a39cc30b165d007e4d3801f13291cde1bd85b88e232bc44e3831115d511061e082b708810ffe39083ff0e2d1bde105855507911bae46588168dbf31242f246dd938e2bc41858aec8db7154c24f84a10413326c10446d780be2fca355c2c113011a1e2d686868d372a245744289911624b4106428585121a6c14246a98b5a08ec343cc810b190806253820110e519d621e843f0ec9193e19a8b5f1772242221cc43d087220922e0c5970b8210fc3ad4645887a10fc39c41e983d2011c49744e7887e10f43a3432b864a19fc27342b18ca618bc158853f065517f6282820b0bfa154c5cc45fd841623b42a988f48b8313ac61545818b26) (ReplayFast.packedGroup 6 0xf641f180b305ea000c070820b0a3613e2001c01f09b20f941ee827304f60bd4616812701fa0bcc11d823703be0f641f180b302620634135815b085211ac1968701005612e426c83cf040a02142158aef002a22140dd836700061e34016801900ca06b2001c9b7134e279403880028127007c01e8075046e06f437984d907c60f640f181eb0bae024c2f0895b08ca0612049c237047600f40e8801f04fa01d40de86f309b207ac0ea83e307b2078c1ee83f704f607c404982a581b613c20f8c3bf0a0e169a0f5c03d03aa007c37984d905e607ac015c20b00562f220f5c237007a007c03a86f309b20f8c1ec81e303aa056c19685e1040a10ac0c2c18509b9078e0df80b2837b007c01e827d00ea09ec11b81e30de613641f183d907ca0f7405981bd03d6121c267837d0a3d07ae37984d900ea00f40f5804b003e0f8c1ec83e507ba08dc0f180b3037a175c11d827d085207c4105802b07962f242d282f1124107c63d5823703c602cc26c8205077e02a41e9852d0026055c26e41bd807a09cc13d801f19a22dec0938c9d0122082a0adc7ab071202a40154075854a01d401e827d04f608ec11b801f0132169425684fb0a06122c0ad820b023607f419a415b840a30a41d582bb11ba145c64d815b037a07c402c82f905b722743758884813312c43388098854b01d411b801f042712cc4c0809880eb00f413e827b047608dc00f8213041615240fe8a39111e0c3c16789670cc2009c048880701b601d2109c30f059e0dbc15240db81b622420d4cb0106222bd201ac9cf133a266c4ca89a7042600d20a0c89d06e203da098c785133903ae64884d680eb1964359406382c21aba030c8ff117a004a01ec06300c200f401c8b72807b0184031801f007a1984105862b0bc2153c2a485530f1627e40c4804d031e1af416d86bb070a1b2201ec06100c608dc00f803d081a1784614898107fd00f6102806100c616cc11d8237003e00f407580e3158a33244fc84b309621e7c614859d14960e7415d8cf717be155c44e855f0eaa20644ab8654807b007c0318061040a16cc1438c4d158a12cc2588c290b3a0e7467b803c80c3018c2d9823b046e007c0028061015e2cfc272807507ee10342f08141041615542a481ff0de606242e7847d015a315c0988b6d062606a42dc8351031e1afc365869d0d8a1124204868083530c440d442658732121a0a0c01f00c601d420680050b66018459f8237040a216418a847d028204e40758ba506aa21bc13283790ae6193464884d0862b007c0318075081a17842d9823712c901d6031823b000a16cc0308b3f015e08dc00f80750cc21784379843306a203da03ac063047600142d98061167e08dc03a85e1062a2e94219c189031e17344034315889e1fba03ac2050b66007c3d58c6d13aa31f45e5845f056e10ca030c0630b6608dc00f8075081a17841678061041615542a481ff0de6259423e80ad18ae04c419685b905b60c44189c9a113c210bc4f44061803e018c03a840d0bc2018400285b3046e2594071847f0952141c1b9886e80eb018c00f80750cc20c4a03ac07506270b3c187c6f301ef1fcc07b8313061e279207bc9d9062a2c5203ac205000a018c11b801f0f56275463e8bcb01ed018603188eb0a26178403182371142173c09c80750a66018446845cf8b6625922e6cba70d9516e64ec8a9d02f22b62289c0630a26150e0028a0a8a27018c00f8c7d046e2d8c07b40998aa2154c2a2849b158a082c53787fe80c7018c11d82370132082c0fe8aa908520cd62028806813308ec11b8099085210144084099847602642cd820500c608dc00f87ab01522f2c19a8c61056e21bc0b7805f08672a143794335803e02642cd87ab015208145e58063046e21bc0b7816d00be004419a84328137003c16a4099847608dc04d8429013113b62d2853880c71bcc03185b107060b6e4f281a9954205e4570411b8ba213b2031c063041608dc0fe81a910dd01ee167807a80c708ec11b801f040a046c03187ed05b610a405487ab10de05bc0028bca87330f7426c43898ae627cc4648c4e85b7046c11b823b0132046c04dc0630fda081400f839d0f5602a40028aef013621ba08dc205047608dc00f85a10b36168c08d842918c20e743d580a915de21bc132c16d02aa3244454411b82361014614807a82370e743d580a9078a2bbc07b84a7096103de1b783fe80c708ec07b8063085103de11d823700c6026620285e10352222a031c0a90f56007c1ce8287040a00e4577803d90de072c04d4033992e17e4143401f803e026411d806301ee046c2108033007904de0928136807b08ec2bf88d903823124672801117b6031c60d803d03e1046e220868c81ef026411d820d1892007c0518099023608ec2bf88d9027e081c2a785cd03ea306c07b411b803e026411d8063111a108204cc063003e0264213813f08a223642bf8425014e2e2460d80f48133007c031842501322aa42864099803e018c21280a708aa13b400f8063084a029c213813f023616cc11b8005176225bc013836f03ea2592031c58f003e2c7c378806308f23124403407f963e0b3a034c26b0706278c5228a9f147a006c03f809904ca179c034817914f209ec56f426f896618ac24e849b1799018e031801e80f71fcc3794033803e16c4019807b05b608ec1c484fb04de))) (q (ReplayFast.packedGroup 6 0x15842b287ca824f009c0a040d581aa049c3c941f18ab62f5a093c0d5024d07ae37f870d0a461c8a0f2c9250871077e1288447125506f66198d02837725ac1e341b98566326a0dbc7150e5d06a61e081a88363185c29741a9901e1cda0cdcbad0286122a067c0a9019d061666182fc82b70b342e3409384c6024a081cb1b02050506524804900aa034201bc9cf15fe2bf45828037143104ee24f88f309a104de47b8846824f09643a1410d939e2c141858afc8207273457d830b1605040663d81a081fb195c3f040df8ab6157438240d584b6095c3a940cf8742284a065c3270b6d02be58089cb06162be2056c1a9139502662ad82ae812704b42318b1b160d021635987170e4e1bf42ff86ca80f710ec469407590b6116c42a406788b6208200fcc37033d00661e983f28007312400c801f000615fc2d9813711b21b7c2bf403d8a1614a2019c34d1139007e0018019040e1524106809d111a007c34785490aaa1bcc2028429071e00cc3f94019800631146248003040e15242aa8283000631140338c4900ea00f400182070066006203ac003007a007c1ae820680e32c8c39c89ea80d30f24264403d807a000c00f84530a1e01a403885d708a608341038599015200cc1a983550b4214143a58b9e80e30bcc36d82c90c4d01a601e801f0006081c37985491472110426c403d989200f4033c0030d2e007a01ec003041a007c01e8429080a30a4109807a807b000c106803d03fa1524001801f1936019c149871080cf02841ce83ef078222a2032c2f3133100f6001820680671e3c4b34017837206c45674003800a000c00f8017006604fc30980af16e61bcc01e88e107ba0f7c26c8351117608141a2403d8b6604fc22b848a8067005c019899705720b2c5e4820b0066005c001809d095d00ce00b800308ae08ec00f803304f60ecc379803d06a222ec05380a318c21fd201ec015085203da019c017047600f4026823b0006007c5c08032807b08ec001801f002a10a4019c4050335005e001801f006609ec13e803d002e21045b7806708a2122c47083d707be11840328bd080cf000c01e8841047610a400f823b000600f40198a15002e019c13d823717022dbc10585491472259c0138c1f0f42034408f8c6280cf027405380a3040a31846128405117a050428b86eb1665019604e80a3040a129c2ab403d806609ec001801704120b3c1d980a71545005e00f8003006600f413d827d08a2005c245403d803e000c00a823b003100ce0018065006604fc22885b3184204dc01e806701e900f600f861308a204fc0518205076a1fbc1ef88e08067007c11d8003007a2104214823700ca1014038820b16de152451c8967004e00cc0568a15199225e40c48a0901a601a43cb4071908225e45b780a3040a129c414816d1115019e301820a80cb00f43158003007a02740518a10807b000c11b803d00ca0b3c053820b10de086c1b98999007e259a032c23700ca000c01e8209059e258c00f80a7073a141c10583e104fe21bc07d821b004e33c44cc4065800600f410482cf12c6029c11b85b1113e25f40328c09050d019613a80fb0276188a01ec003047608dc00f830f002a10a409f84510b66308424383d707be28b443740178b6604fc228848707ba22a200ac39d1111000e002803d047608dc00f8003002a019400b8b750a022dcc2148098802f005c01e8003002a09f413d823b046e007c026844f015e1034243835110b211e41ee83d707be1184105888f11b6032c06d86b4809b31842148aa90415005e01e8003002a0194139827d04f608ec11b88d5009a063428281e516a60e4445f840517ee2cac53e8b0913ce288455e8b2700ce040c00b81b706c1013601e827b04fa000c00a88d5046e007c0268003003e225411d8405041607f411b880680cb0d2c1a4404d840a00a442c87ab07aa0adc5e5895b11ba0be444e80358dd600b628b8884802b000c01e827d0476005459f850507220066214830e802b0c3c001803d04fa09ec11d801f002a229c379844f04c9005600f803d04fa0c3c001827b047608dc102894111520d541f183d907ca0f742eb8c9103c6056c4828b34800701d4001801500460064015c20b0aa6289200cc015009a01d4011800307ee00f413e827b03a208ec11b8019023617845b7888f019e0a943794023878230a200cc9f90cf2154c24d83bd184a082a00ac003110e000c03a803d04fa09ec11d82370c5612cc4bf8981096e127424d895b11ba169464d82f90852136424386eb0bc62212001c03d003e01d400182cf081a0ef413e85a704f60f041fb81d104761bcc00a81e7033a006200ac03d04fa01d400182cf07820dbc026823704f6223c4b183f70476033c00a401989e20e0c50f8a7b01be28fa00ac0db0d5a1a7426d86b28007007c01e827300ea0fdc13d81d1047608dc1e7809303ce077c0f286f309b20f8c1ec83e507ba02cc09880030bae005463c80e10016082c17c887f09e201741af88850e0210b40dd831301aa00b418884bb14b5005611b823b007a09ec139809303ce1bcc26c800300ea007c1f281df07b20f8c059818d07ee074400a820b0c4200d200ac4d90bae0f9409883e3031a08141e9887f0e02221408681bb020226bc4d389e5132a27644f0802300e20d82001c237007a024c0ef801f00ea079c0f286f309b2) (q (ReplayFast.packedGroup 6 0x2e641881990f11021604b8642804300e450a8039004207ec105809d1316312442084a705c601a64a9861f0e5a24c40c440218072092c00182c5056a2f24105809d094e27e41258039108200841fb804d8f82339c5e28199032100860028020805f1f8c09b8847054a1ea2010c0391082092c00182c5056a2f24105857b013a129c04b82bf060209ac15380d3004204fc47080b9009a104c017404d8af209f2010c7e300422cdc0724039809a12640348575007207ec0bf80850ce105fe0348c49009a19cc01c8377173a05fc4cb818682ff01a401c804d0ce60a9c624837705ca19f4317817f012e164c03d8870809b01340348c4906ee00e40d7897f13f6069a0d7c04d00d231241bb8039057e1cb467189550311069e671879f0e5a06262b08654830f338c3cf8870809b00e45ce804c82bf2fc429a404d809a265c0348c490072069a026c03900d231240fd857b02be0ec410585e11852203c0148189015602240c38c190a2201320c3cb9d06ee15ec212884f01fe282c0a38c71030e33a453341a786ee338c4aa8870830f051c6388a5f134a05e4304415f973a0ddc062895305ca057c438867d0d060ea40d7820d0a1615842b3417f80d204f66248cb481fb31c443e40c583de21ba01cc06903f600e4105808781520284508403980d20b042cc857b189207ec0438575093219cc0f7803919f222e2043c06905820aec2cc8c49010e0e7406283f71832001416682bb040103161ce806905820b3415d859912aa31241bb80c5081a306407f8200818b24d413a4087909e25541bb8087064a19fc12f40878cea25541bb887080d315ec01e824b13f6000a01ec03d00d2092c03a879b010e0314001843719c6183c153824d10ea32ba062c6550a76159404c815d0f11021e3cd873d0ebe03f2042c71d0b3a021c1054069807a01a4125800300ea338c2f089910fc6255432a407584a609543a24069807a0e7412580030f5616f4160840f0152129c5b8403d8e66021401e824b0aa607fc0fe80030d3212ca01ec73300ea00f4007820b16c201a404b858112521e6c09e83fd099101a604b892900d219cc3cf8981054e1d7432a87410e760a0c28e40698006025c494806909f627e42d8854b0cf225fc21b82a7018a15f433e862f066e1cec3cc8328818b0fdc58940758f5600f63998075041600f404b80ab16c2000c38e892919c60ff4386817f0f8e03143f0417f8e5215ac0628820827b1cec196856b11ad01d63998075010b24a4042873d01cf248c366408592521e6c32a84e70c8a2b243af4075807a2d84355800280d31e7c4948ce30682195201ec075007a01a40d3808480d31e6c0f28265125201a41654075807a082c04b8579027a01d400185e108461a64190407588c6098c125894f0fce01d44af80e6827b02a45b084a700060b0425a859d0b42155c0e583a11102061c5fc8ba1036d00f61058579007a04f4002817e827b2d84001803d083204f41648c66827b11340028507095100f65b080030686178434c897f027a22ac01e82ae86872d840018349041602a416080cf094e257425a834302dd0d261a485e103110d265b08003041602a416084a7096a061c1a1c05b00be11a447443418e820d04196433587b2132a0f2c76f03ca057432243278a06130c1938c39198d0c9e2618cc9064e062e0c580e0864f06840cf8503004a27fa171c5010961030627d80c084f308cc19d41f9898a29720edc327105d074e12c89a882830acc47641118cb6000a072c79f1036195c3e684c88043206c2ac85210f3e0b8c0a087a50f3a1e1c3d683270aca07e43338397070e101c23a867d0cf618cc08880e508ba09e431d8495092e074c0ed8343004225ea171c5210f3e206c17181990f060cd43c042e38ac20b8a19ac493066905061298871028219521a0c1990e7d0cee680820a866b142c193838706750cb612987348653156409084c90c6214f42b1856506521f2218ac71d0fad02562a9809485e3057404c406980d2057417841998cce06642604313872a0fe42714289847a0a2210bc897042e1942141c28317290ade3298a3084cb1b2c15b815d04c9069e0d3871b02ba1b0c20086c085e32a9434e42cb8e7a1dbc43841cb91ba05bc0e581b6856f22ac3af82b6842f17dc10b40cd82560d02061c0c301990a960eb8610836f1fb4143403d8d661cac368803d0d9504f62c087d1027a2e5414181b6827b1f443cf857d0cfa18ec152813d064e1bea152c7d10afa1a0c2df81af09921cfc260850b0a4e1ada141c4f305c504f6384813d0d61069e3cd871b034e249438941a7913619440d386c30c6e1be2132c79b03ca02143cd87d10792205a0f2c82303ca1dba12ec0a91795049e524812712f909363d58cfa844f094412a875282ff203c261826481cf039c128822681cf19dc090818301ce05fa113c677054a1d4a073c631044e097412682cb01ce0a0a126c7670ed6177c3b840e78596039c061824d0fb10b2e41c8bfd107900f60fc80c300790b265d789ec857320dc225877e833711340cd8a4a856f20bc3ba87df0f6a10d442642af90661f9442887bb0ef61d8421a42a58fee0a0e07387fc84ff10ec33f85c084fb08cc4584275899209ce2b0872c84cb128c480425b9416108c387419b969e066a11dc53b0131084e4df84bc841b211c224877c8283) (ReplayFast.packedGroup 6 0x174a015c003047a02bc2d481e502b6008c01540db84c6036c099402b805616a4001820c82b7000c11e80af0b5213ec2e940af83ca000c11e80af02b6162450788ad108207bc4bc83fe82b702bc58f81e50006283c0cb40af83ca000c11e80af0b12008c01581e5015e000c11e858703de056c001819783de11e41ff415b876e07aa011c3c10046073c21040af83ca2e0c001819702b6140c0ee85fd0bc2110c0138c79015d056e00181e5032e056c0f78b83015f080413183fb025a02ba0adc15b0415065e28b81e51706065c60884c302da0b6a0cbc00303de079411e81970b421614258855103d5065e001823d032e30a428085d2832f000c5c182c7113a066c3c88196841b24cc5fa82d88403145c13186eb03ef0cc456b8a9b02f227420f2c003047a07942c384b7096625fc281855103de07ae1b4886e83cb07940f3c5a1096d079600189f50479073e2808b3c832f1bb437386ef032e1b8a0e5c20316f9057e17e861702bd044e0898148833315dc0cc41b788b610c20d9c0a104b906be28b886915c906ae2ad8c52834f18b429f863e8333080c60a419390f20cca0c5c8eb03070b3c26c40f581ea293a0c0c157020100be2bb88c902ca00ba09fc09d0325039602d805d0a3d03660be83088147092c021c03d01b2039405181110502010a051c5e9013a028c088859b030233940088192807300e43864111800a27f2072c0d908ae000c2bd80e50b6604fc0888665168224a40c1857c81cb03940c1c67d056e1b32072c2e5064a159407241818a0a115c1d98042829715ec37a40e78aa22ea2072c7db19ce102c20087c3071a1f4a06cc24b0302039405280030ab60c9433e8685048613a4073838d194233bc32a8cef0c76062c46b80d90d69039e07284e90296165c27483250cfa156c62d86b481cb029407285b3000a2cfa072c0e501ce14ec2b287890fb61d2419684f7088a0bc20a5c65508761da4620883e817f13dc05f40e5800602942d9814b030203920a5c44f057a238c20c86691216122c1508ba506a9039603a849109d20c945a186550cfa06bc224865314621ea206bc50503ce0392052c0210e52029412881ab014900960128442814b1bfc0a58935034e02940a584f503320a9c01e8c71028e07ec2ac86b5030621c412283f71942082c1ce8097193a0f14074859f00620cfc19e88730546035a0a5c0a5087a13d40cc82a718fa15640a586550a7a288a0d7c15d0e89052e124876c814b13d42ac80a50a7a338c0cc814b055a18e459d8768835700f443341a7807a092a0ccc559065614ec0d5419787362d9a0c8c0970561061e007881c82ff1284655417588b211b205fc15d017101a627a84ef106900f6001803d19e602fc0f58174807b02fc0018c490042156449a803d00d2061c192867d02fe20d43b28be918b505fe01080691892000c0c383250e5219f42ac84f502fd062e62d877280d300f4034418980120044476403d930e00f205fcc49017e06062b286d2817f1bfc0018c490af602fc32d8175064a19f43298c130e1905d60108728817f000c624803d004202fc0ba882d030e156419281810cfa31743b241878fc6093449441818ab20c9433e817f98ca1ad20bac03d017e01a662486d30aca01a2072c8c70a1206ca05fc1e713e102e611d8654807b31242bd80bf007a07ac40d80210f3615643db8c6905ca19fc3d7403d8af602e4010803d0e521b340ae800301ca24a41fe8a8a807b15ec01e40f5855a0aa440640bf800633cc01e40b9822200f2012c025017d02ae38c84030de502962ac832504fe1952044c05f17210216205872280c3115400380a5149100be03080130aaa0bcc1fa40218042283c0174039880e1c8a017c57b007207ec0108553158e056c017869300060a2201cc021005e082c05c86730af603d42cc89fb195a092c40780ab011200e4010820b005e02e404240f5804200bc1058503195a0d5c05f892e8173000c4ed8a0513f60382042c021041600bc33985030af632b405c85e1107624bc05f89fb01ea2b1c2a58a0b028e31c4214808481eb150c630814718e2021205fc18b020102e66088020810b297c5318175134900be0108887004200bc0018615057e312451387e300d3338c37f86b50e6209545dd403987ee3064378402f8af6008445c80290a0600bc2a585530a8a1264253849d1822020c125883b064e08d41c08bdb00fa00de0e081f2805f2894010c021130200e44208069005e0afc5ce402f80d200e401781fb041600842ba8499108200dc0028cf880d30a9c01c802f03f6082c04b802110821c3419c8393009b00142fa402f80422604010867300722104069824b000619c418a84e50416025c04e802f006f0fdc4c183fc805f24341538037005e01a4026884680d30ce42238395104101363d489290afa19f413681d7138a165c40f8181032d00de48684b9122a0bbc324863d0be6073c5a28c1d1a0a188c0688037048208fc52a402f925215f433e862f066e0ca412987a8804300844bf8039108200bc6248069141a0b8a017c03910822834171802f07ee0134125402f804200e442084b50b42169404280b916ee19f42fd881b0b2e07dc3cf824b027e0a14102802f01ea111c05f824f0f4502e63cf88710f7a094c05c40e588261f02042c79f00721f8c420820b0afa19f43178085005d)))) (q (q (ReplayFast.packedGroup 6 0x4245c380030fd211443ac87c301862052065c0bd0066036c40c40bd8b5e120c22885a51496249c24080cb01da070c30d80bd063e0c841be829316ba08f40fd833b058a056408040ed8b5e13b424140cb8b5e120c2d285390b5e292c49388cf017a0c7c19083af05261e3c5e982d6806716bc525892701960c04339803312fd036e2d7848308a2249c05240cb86020b3c07b40bd890204e418f837d16f5024e1cd81b68123000c131406389e6149a030c2390045012e2d08670808f00e439940458b4207bc013814d034500ae053813d0145009e02d805503e5008e00280450056008c286896f0f5607f44cc82930026009c03040238046000c11e802b0ada082c2aa85531332011c149894900960bda023c045000608f401580230416011c21081fd0432018c048812d00fd024601a8c3118aa13e203fca9915aa05e44e74063841615542b6806303c602cc0e6853280c71144105860b09f1011e11e856d032d01160228003047a024c011802b0ada082c2aa85531332011c14984891292012e02f80b2808f03744b64045800608f401580230126040c2108589008e266407d8023008e024c0158003047a266404881fd020616242b6810d00fe018c00184210096113c082848706aa0dec5a7804505ed012e0f7886f02d2015c02580ca80c7000c11e809308420794015856d00461624379804700fe04344cc81fd00c62c3405e886f033e05a402b805f01d902f6618848712a213e2031c5a5161a04040d0800b00c501fe08681ff0842266404880bd03fa154c60580f90842041400180db00fe23ea065c263025a18a435286ad0d421a9c065869c80ff0dec234805b176601fa06dc003141616942678539099a075406d410d884207f400183ad08fe1fc40b481eb0b4e000c1d681690a5621ba081c56d0c56209c23c8169039a017c244890281f70b3c4738489089e330a07cca0b03fa227c0f48163099d024e0118003047a00ac2b6858b0b4616ac1058555078e1ba404940378886068403b803681db246c17b40478416008e001823d00560814023802280c703e407640478ada029c1a38557108a2d62011c205000608f4015856d008e1624011869b0352203c03180fb01da203c2f084d905ee017c03f40ed800600d407640fb8842203c0d480f90c32062a07cc00309b20bdc4a3805f194d008e011898080c7018c21085e1000603ec07c81e50f2e03140e2860502d2015c1988b9b0cb903e63ab83f7012e000c40480f881f7018c21085e10ada000c61881ef0402079407d85a5090e254461340fb800600940f740f98daa1b9c37281d30d45018e2108a0b0bc2018c299851500ff05a4437406383a220240018c8306621d5c405807e808f0814001823d005615b42c585a30b56011c0bf8557077603dc09940478056000c11e856d0b16168433885ab040a0d140ad403580be0a42015c005000608f401a85a9008e00ac528896f014e15a422a87ab024d00ae001823d015a161c03180470de600d401580fb0b52040c00180f882070bec0d885a5060d03ee10281a9025d02b605686f281f3118c131812d020502b649680f680c7000c11e8047083603e446540478de6000c11e80350056011c52882cf048200ac01a8047000608f452886f30a32060c17e8617150d011e07d80470de6000c11e80350056043421086e90006051c2d485e1041605b405684fd1466057c0488305069e04d441280630d3d043607d86f3000608f401a802b0b52000c50582cf021a13642f88184821b16940af84d881f71bcc00180fb0dd2108404940ad88421ba41678263015903ee01a84ff000608f42d4802b03ca0b3c0d884d881f317c466582fc80ff2d3436a4047901e2d64001823d0bc2081401580470b0e128c2ab404787f6201a01ac047005607dc1048b83000608f401a810d0416086c11d8323059e01fc53085890b4e21bc0ce80fb022603e211dcb83021a082c10d823a821b0814053810d068900d611f820b043600d211fc209000608f410280a7068a0b3c23c85850bb205b4503886e83ef07dc02341dd8292016c0ee41f7800608f44b781f7048216ac11f820b043613642f882fd00be07ac43542418dd210843f9423f83ee000c11e820501ee161c09741f78006145c375888511ba28ec0fb420d838a23740cf410d8b0e2272023c6f3008e2e0c001810c83cb16ac59f409b800e026a086c263025a04320cdca6d13c902be0d4889c808f02bc0f2819b0842000c11e85870b120834023823b043604be09784d8808f000c59f820b0aaa136417e82fb00be016400581f3008e007a11dc0030189083601a818902d9066e001823d0b0e0814261812f02da066a100c3ad03d7077443741e5800608f4057841b0b0e07940a381330416155455481fd03fe086c04883cb017a169426c837505fa0bec02f8059001630dc023844301b504ce131846302650796001823d015e161c10283b9025e0da40cdc4d9006902be057819a83bb01e40f9419b800608f437b820b0a92065e2c585ab02b71ba40ad40ad825a02b20adc0f7032d02be057880f05f60c140ad419784c60cc4584415b898605b401a40af840a000c11e80af0b561614231812f060a098c099c3310f222c2a057c003047a162c2a385db028e118c07b879118e229fa015c003047a02bc27d85a90056160c2ea84550842) (q (ReplayFast.packedGroup 6 0x7ec5448577073a001400c80531716326a029c01919360214029857703f60014439801900da0e74250815708de175c0d181a1077e0d4c4b78c7881172c64596831113d10216029857703f608d4002887318a200641ce83f30eee0efc09285a704ee326c0ab8c3d18dd00660fd800510e6014c0368c7d0aee00641df808518a208d413b896f18e2051c52b4085800a07ec439849f002220ea036c1fb0aee0e741e083f319120a4c5ef800500630e744398211013e00c2029c07b132607ec2bb839d016a02dc02983c100520014119821105a6004c0ab80c7034601b41d88ba30116232c5ef8481018a1c8412380850de5014e002896f0aee0e740128b8d07ca22a2012c053004901ee0fd820b03f6032c65e887280af128c029c0090301014615985ba809b267c45c403b978600c6624804d016a15dc018803b074a2fb41f8800d00a2080c00782a71936044c00d833b00a62f9c08c4053874a02d410180070aee08d40028b7917b21894505805700fa0d8c1bb818f00f61ecc36381f10d8900ee01d8c4918e100ee02680b50aee00c41d280511892006c0a3803b039500c6026840f0aee0e9405a83f10826044c20b8c490036014c535831707ee116404b8203001a0a9c0938235025605ac0de80e9000a04bc0fc81330b2a139409a81d100622eca09ac53300fa1eca074c04d081e104c1d2800d016a15dc10183f10226049c11a801b00a604ac0b58317037a105c62483f708b2025c1538bcf08ce04bc09980e909ca1ecc01a81a081d31654535800d0a6613f40e88bf10063110c0188b1d066e18d43178261048a191c13880e908ee1d3a099c66d14d604cc26f868b107d04ce11381330ea104be53589111a1604bc113813391fa1d32097ca6b10e2137c385412b82ce00140e541279892049410e8119987a21ba089cc49016a080c007800712d2099c2e1404d801e01340508736809b001c1d280b50406003c2bb804d12d20664622884b17b101361d28203022601340c34113801e003464d8b6f189208e41d280b50aee31846708005089e011c28083a50406003c00385771096073c23d83590b8a0be402f8059006a30dc1b140d182de017c16f40ab842a1bfa017c0210e520ff465080a30226046405580d1005e029c11b8b8e823313a432a85630e31044e1fe8bb7087e1ad2059c23916a202ca082c6951451040e208841d00c103961ce87fe81bb1a7435c812b0d85035e08186d881a713d422382ad0322082a068c41914e5016e003805a806700cc47740cf8942326200cc3a3003103060fd82e6817b08e45aa80b3882a008a03cca6900eb168c50e406b8a2e21a40d78aa702e62b02031c3d302750126024841d0e65012602487310ff61ca4679804f00c60fdc03a82e50d0613a406b8b8f00d501d603a84e900d732ec35a406388321c8a024c41900921c8a027ccf30149010e62480428093103c38c83f70ac615f434185bf009201ac02783f70dfe03743968063057a084c28286cc809f0124027406b8ac615f434185bf0a4a013e285872c80930fdc2b1857d0d0a090c20c840f00922c6c472404987ee158c2be867f0a42156402487250e52028c62481fb0a1a1b842e486b48093243437f4047809e01ac023804909f6263422688fa809f01ac27d804f083e01de010873280d701ac03b8bfb0ce6039203bc5af09f619cc660406b89f62ffa023ca150092242422784fb0b5e19cc2d385d90a9a152c2a780cb017a0a54023404f8b5e00cc2974049809227e42d784fb0ba6105420f85450b1a19bc011404981821a2413d807909f622e45df8143115e046402480cb00d5012627d8927180e0092023c4fd06b212fc022c077180500be20c8a730152033c00884aa8037006c4fd897f0ce613ec16282b5005e008402289f9093a152c42d804702da2a5c027886f152e017c02c805d047a23042d88b5b08e1011e00d897f058a27e44fd8021008a129c41b867310c612742a28551016a011c02f82eb02d60fd44c2837f0445011e00d897f0ce627e416289fb0042011441b84eb0ff6212427d82b5005e29ac2a982a7124216c4402820b141a025c3bf804704b2137a017c5ef0b5e2ffc5de8920803704144c089fb0c7a011401085730e3a12642a08915039a0ad4338859d01660e9408988c505de0f3c18089dd0a3630742f989830c92256c02483db005e09a443280d100361f9c11e8ae680371684143814501a6006c0eb87be8037049c097801b142e2b74570828f15b504be4de898f0e0d049e5488a53085e2a32059cbdd0165041609380450209049e0938517023d049e08981ef12b611945f08884823f2b944f58179154d044e022850306ae289424c883b021b0084016c869005903160ba836d12e1016e0068898809f24842d8823c808b011420b831e808b011403785a1082e016c03785a107d22fac037856f0b36155c027849d0d32079a02dcb570961011617782eb00de16842d68a41082a12dc60689fb058a03145b58467090a011402d816b10dd031603785a117aa33cc086806f0b5a166c520829305ae2f341f383eb191e055c06380c4821b01bc2d685a311ce0fac1f383ed12b2047c5004105804221a2081c70302561a9a07dc5a90d2103e626984d706fa0722076c1190291036e2b6858a8197152c51240bd896a16742ab40338b5e120c01980bd0196) (ReplayFast.packedGroup 6 0x3c0278002801f028c624801b0026003c33e800b0ab201a4370825102e2111c37f401b8016207c0178c49003500be007867f0ab22c92009c0530016010c007867d0c5e19fc2ac81fb0416025c0098a6b005e034c0a58337094a00f412884e9024100be00580530086004c007867d0ff220fc12881ab103d006e12887f88027029427f8bc68017028c02980030026002c008805103f6082c09f880e8027028c001805103f6014c007867d0cc618bc3298505094a13a4248886d054e0d6c10585e1012e110c02080130106006c01b817d18662f6c2708ab7000a04dc65c802f0c8500de0fd820b010614142218c4900fa00dc4788035037e001455b8cb905fe0c7200dc0a300a6003c33e86530cc613a4248886d054e0d6c00180510bc214142218041002631242bd801b0c9e015200dc3d114d62e3c00d405580a22db45af831b0b8a108a029c6cd056e19f400780a28007001c0014051857a0124190404d822a03ca023c0f50de5000e001824a804b2d540124023800e008a022c2ab0de500ee016800680731aa4339803b00722fd4499403b89f616a429c40398a0612c42d48503093200ec0228a15096e00e433540458b5200ec2a58503096e227c1a7866a8073011424240258b56105403086908037003c33e855902e1003e172802f000e006c324800e803709cc192400f85ca3284007801b000d003e01c801505ca0fdc1928561009a102c00780470f72009442e404d90ae00943d8404785de033c02d8cb1193e0c6201cc03905c900a650181d703b21e52007c813004a1e5a003c6f3001e001c26c401782ba2182007c051000e003c2ba801707620884441401783f6081c007800700a208846078299009a214c45b400f932607ec1058029000a014400381fb001e08a4110823315da271c4298016801f0144003800f043e1b72007c0510106001c0fd804715da271c115830d016e003c579404780a200a4002800703f608941198853113900a60148051008e014c110810c80a7001c36e4047800e08e436e4029916e00a4028800703f619bc023800500a6029c1c582cf0aee089412d4053800e19bc0578047808e318444e405183f60134452804d0762001c0fd8479000a082c11c84250aee10a40fd802905ba0fd423d8345039e2f02026c0071139005e1868af2801f0f042124007801e014402980170526001446681fb0006001c0268c751706022411a84c719660b42026c293119a07ec001804d00be022417a8c86809b0a4c0028975009a0be2029c00f052623340fd805500a6023c55f405380a60fa4002822c80ab003c02a8b8300a6013624c804c80ab003c02880b5002f0a4c0018017002501460078293119a07ec0018009001a01442a584a102aa129c17d82f90716017c02c801503d901460068293119a07ec028805307d22afa029cc7500ba02ea028c053000a0142029c009052623340fd80030112001411a822f02ca08e417d873310e6008416a4051801a002414988cd03f60be417b8165179608c416a823900ed01363d5809a802f00a4026400f802e004400781fb053a002c0028211053e1d8c17e805f02d6017402c85f107a615c400180f7084a109c22688b3014e050c47d88de802f0144001838101ee0ec4028821f043a000c107808905f20bdc25c83cf07b20f7400b8005045a2aec0e38a4700a6043c0454053959621dc2f68b650161005e07b800300a2022417b83dd07b20f3c17c84b90762087c10e823903f6083c0028c910856071c00b80530c1a070446181f3002a3354297405395b227640bb8ab2802f0c4409889b713d2043c1b289eb002e26ec43b814f180202040da89a100e630fc4e0405181ee014417b805d000a0ec411c88cd084a109c029808d17ca039a029c3b104720144212800505f623340fd82350996059449d4051919a07ec07b83e507b208d4029800500a1014e17c800500be2f62028c1fb07ca32442638ab6807b200466f87f880770d5c27d8159176a0784298403182c21b4a016c11b0582021a015c0bd01f5009601280a309ee06340ae8c4906ee33bc05c40258056010c0c6861f14d602fa00cc01905860acc4bb877900320b0c207838d002a0e74018802518f203840718055175600b411e856f082a2802016c015172609340838779071a029400c82c1054e103c2c78287118e2184637886901b100960188015049a1de4002840f071a0e74052802d0ade162c2d08024805b083411e89db005900c620780a90182081a00cc40f0641005600a8779002a0064624840f071a07ec1ce80a500760f144f782a7056600140188993071a01ec0fd8577073a21cc246805709fe145c434891903260ae459482270c7e076a01dc01500320e342bb839d0b4a167c0124019881e0e3403d81fb0aee0e742da80510b7632dc5a385a50b3e0b0c01d8bcb00ad00560fd820b00f607ec2bb839d003216744398015007a2e2c02984a3001608cc27f850517c6297426c81f50dd6047a029c01903f616740d9403d802a006427f85050b3a01ec4c981fb073a014c3008ca309aa30742f98a9710de070c0f989d7118200f4238885a80a700644c9850509fe00540538517014a21a40388818802b07ec00c859d10e613fc282807b132615dc1ce83d3126e2a2402980150142000c14680a505f200d4035405387a62e2c26584a28033))) (q (ReplayFast.packedGroup 6 0xe4005801b005200b4017804709ea085a003c72d003e002c0548039006a0054003804515ed001e00a800b000e002c36740238046012a001c0030049013e011805a808f000c023404d80460302024c00314d5010e00180de8037000c00d403d8046247201dc023169500de011806e806b000c167402f8006207a016c0030f9d00a60018842804f000c423402380ee007a010c003003e0fdc374807b0115004601c801e8013000c437816d0012004416b802e803f007c010800b00ea02a403f40218006002c05481c503a200d4013806d11ba172c010803d034629ac06f84e5150601c200fc00b015221bc00580c70e0100660448072801f000c386400782c200da001c00b000e11ac00780030076008c00c865f00e5003e003800f00060472007c043000e01d4054804912c1001e007872300ba003422680070906015c001802300320c72007c723000e113402e848a800f007c021831f003e003c0038003001601dc01a859b002621ba007c04305da0ba40068051005a002c2d1859b010600a403b801f000601340bf804f03fa155c197864b0cbe244c00781c500a6118c53f81ad00c1014e036818f0179003e036800d10fa02bc00780bc809f010c2d1801f079a33ac029404d80860ba4028800b0b4600a403b85a1003e33cc0bf804d127632a2026c0090202071407c404b8526016201bcab111ba01fa00cc0190586050200cc2b30006003400c82ff024602b4051401381a2004a014c0810025007e02f8012803314dc021401580160242006c00b002600a401080c5006e01e405f801f02d200240068011094207f40028c4f0416025c00c83a7010e324400a401f80260084062801f0c3621ba00fc013005202fc0098029004201cc05180c5006e017c03c800b02220014025801f04f217ac026851b00c6008403980790146001400f898b018a013405d851b009e027448b819f02a2334a027c021018a013405d800b009e06240b480a9159901360098029004201cc03c800b009e017c002801f1316227c27f853901e2015405c8bf7009a03ac054803e80c3019c415403f96362c2a00fc073018a01e42aa81fd00c22f2401f801f125e02ea030c00b13320194030404b80f20cbc14d899910f1010657b8b050082273a01bc499007200a403c804b00420314051800b00d2008c002851b09a6025401b833480d300e428d8095062e09ba025c01300f202cc0394029805201e404280830b42023403980bb009603bc0d2406185d2008a025c00b00f2021404180c5011a028c28d8037041500a60148079010a020c03980a700f2021401485a3037500a60148079010a020c025808d018a3314035806900c2075c0ae8a92805301e4042808300960234535812900521ea412b8c3b0c0e210c3d38c2e805301e4042808314d604a405b8079010a012c04687b30aba00a44a2401f807e007a00aca2f0029031e01385e4809f2e4c02740198032002c04880a91609015e1bd8007800e000c17f836b073e0f12007c15d001d006602b89e4802f006400b40258032035a007c019001d00860128020805700ac010403980720082062c01911f100f601e80208183036c01040bf82060082059c0b3004102f600c80dc817700640ee4035803200d2013c019004d02e600c8148816f006430f40b580322e3a058c0191a1502be00c8910815b29d401040a9803204b2052c01918e1028e00c887a81432d54010409f9482008204dca510041026648f8020812b240c010408f986a0082037c06f00410236084802081172e140104089883e0082043c417004102162c58020810716ac01040818b0a008203ec571004101ee2b7802080f315b401040778b52008203ac01904c501ce00c814680e30064370406d803207ba035c0190d7101a600c880280c30064400405f8b12008202ec41b0041015e02b819a80b3008400c8b5d00be016401a837d1371015e02b8ae10042000451f800b11ba0714618856d001a00442508b8b007a01741908417083a0e9a02ec02100320eec42f8d01018e115c51981ee80b7008403782c880af05e45504029803200a202ac01901d9013e00c81168087000c011403b8042000c20e80238046004a00dcc8500331aa40104015802a276402789de802b01040218b1080270ec40098153152d004e0098a35152d004e00a8a97037e004a00bc6e103b21cc200ac0210d0e002c096401393862a540bc8ad0800f00842d1858b0a8e001c2c8400f83de00a4549400b93260082003c00700160f0c00181410045002e01083c50b46000c2c5856d064202b2003ccb113de168c00180210b1615b40564003804215bc208858f00060e74085800b000e105400c8a41028e00140f7836901f9001e0058411000615bc03c80e5073a003c1498007052d002e005800f80ea252a005c411000615bc03c80e5073a0284054800519e1001e02e8bab182d000e01d89931892000c00a80070ef2264c00d80151326002c2ad80070ef20e7400a8993001e014400981210516005c116848d0131005e2cf82e10c1d002e00b800a809b2324064804d0129014e0dc820a809f0c0c379404386161bca020c3110de500f601c8104806f153c3f8400f887e003a017c321061d000e0018860802f000c00b402180061cca00dc00301a9004e0018194801f000c3bf400b8f7e000e01087290016) (q (ReplayFast.packedGroup 4 0x14004801f0142012401b871909d2004c18986fe80130044394400580221ca40388003000a0024396800b0e621b4c00a800d09fe058401e8017157a022405240178006003455e801914c9005600586d302f61b32004c00500121cc4006c00307ee027c00a8723001e0fe438c40098e5a123c003800100061cc4007809f013602ac38c4007802200341fb804d0016001c00f808f0011001e001800b001a0fdc00b8007018d005e00580a90006005c04f801b08d600744d18055007d0076006801d0035005e00683f7009a002c46e8016803b11cc4e440178e5a002c01889b3018e005c4d8401b801a0fdc391801f002b000c026804f0065003600580030022003400f8071010e1c6400783950e520054284809903be1bfa00ac0110006003400f86d301121c8c04387190e52012427484910026024c37f4013802201c4021808f03a22ab2006c00301fe013400f809f011601f400680131116008c190400d863e000a003c09f009a1b5c4f6400380060016290801e800701c400a8003003e00e401a8041001602a2001c007003e0034005802b09fa001401d80a90072000c0108049016a006c05780b1008a069a00dc01514e1000e00a800b0036000c5384007800e1cb4398800b015213f400a800b003a00ec35a80c30da5001e3968007004e) (ReplayFast.packedGroup 1 0x388003000a02843918003001e001400580090ab6007c02683f7006e001c000800d0fa613a400887c7013603343a4401186260022006c003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22728 : (runProg 6 (evenMask 217) (s22728,get4 s22728 0) p22728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h109 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s22728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5642 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1276 121),Z6937,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2248,Z3596⟩,⟨⟨(R u1 Z398 1),(R (R (R Z6024 u52 52) u68 68) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1652,(R Z7497 u82 82),Z1652,Z1652⟩,Z2499,Z3861⟩,⟨⟨(R u7 Z710 7),(R (R Z6364 u28 28) u82 82),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R Z7787 u104 104),Z1818,Z1818⟩,(R u126 Z2815 126),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6688 u104 104),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R Z2024 u104 104),(R (R Z3094 u28 28) u64 64),Z5211⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5724 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,(R (R Z7032 u52 52) u116 116),Z1375,Z1375⟩,(R Z2290 u76 76),Z3674⟩,⟨⟨(R u90 Z476 90),Z6128,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z7559 u52 52) u82 82) u104 104) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z6440,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z7828 u52 52) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,Z2878,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z6777 u52 52) u68 68) u116 116),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R u121 Z2119 121),(R u126 Z3201 126),Z5266⟩⟩,⟨⟨⟨Z292,Z5777,Z292,Z292⟩,⟨(R u29 Z1450 29),Z7232,(R u29 Z1450 29),(R u29 Z1450 29)⟩,(R u62 Z2360 62),Z3739⟩,⟨⟨(R u45 Z606 45),Z6212,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1752,(R (R Z7632 u52 52) u116 116),Z1752,Z1752⟩,(R Z2635 u52 52),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z804,Z6508,Z804,Z804⟩,Z1939,(R (R u57 Z2948 57) u61 61),Z4934⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z6837 u52 52) u68 68) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2177,Z3337,Z5431⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5862 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1578 u63 63),(R (R (R Z7409 u52 52) u82 82) u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2434,Z3801⟩,⟨⟨Z664,Z6284,Z664,Z664⟩,⟨(R Z1788 u3 3),(R (R (R Z7725 u52 52) u104 104) u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R u53 Z2741 53) u61 61),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z926 20),Z6592,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u7 Z1981 7),(R u57 Z3020 57),Z5009⟩,⟨⟨Z1212,(R (R (R Z6872 u52 52) u68 68) u116 116),Z1212,Z1212⟩,Z2222,Z3456,(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5657,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6955 u82 82),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2256,Z3616⟩,⟨⟨(R u65 Z422 65),Z6044,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1658 u94 94),(R (R (R Z7510 u52 52) u82 82) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2505 u104 104),Z3866⟩,⟨⟨(R u7 Z719 7),(R (R Z6384 u82 82) u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z7792 u52 52) u116 116),Z1823,Z1823⟩,Z2825,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6713 u68 68),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2047,Z3116,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1387,Z7061,Z1387,Z1387⟩,(R Z2294 u76 76),Z3690⟩,⟨⟨(R u90 Z486 90),Z6160,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1724,Z7572,Z1724,Z1724⟩,(R Z2582 u52 52),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z758,(R Z6456 u28 28),Z758,Z758⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z7842 u52 52) u116 116),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R Z2904 u52 52) u64 64),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6794 u68 68) u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2136,(R u126 Z3301 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5788 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u29 Z1464 29),(R (R Z7288 u52 52) u116 116),(R u29 Z1464 29),(R u29 Z1464 29)⟩,(R u62 Z2367 62),Z3760⟩,⟨⟨Z626,Z6232,Z626,Z626⟩,⟨Z1756,Z7654,Z1756,Z1756⟩,Z2656,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z6528 u52 52) u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1955,(R u121 Z2957 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6851 u68 68) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2186 u122 122),Z3373,Z5464⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5894,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z7442 u52 52) u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2453 u109 109) u127 127),Z3823⟩,⟨⟨Z678,Z6308,Z678,Z678⟩,⟨Z1794,(R Z7744 u28 28),Z1794,Z1794⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6628,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u7 Z1990 7),(R u57 Z3033 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1224,(R (R (R Z6881 u52 52) u68 68) u116 116),Z1224,Z1224⟩,Z2230,Z3472,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5692 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1352,(R (R Z6980 u52 52) u116 116),Z1352,Z1352⟩,Z2271,Z3642⟩,⟨⟨(R u65 Z430 65),Z6060,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),(R Z7519 u82 82),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 (R u53 Z2512 53) 57),Z3875⟩,⟨⟨(R u7 Z725 7),Z6404,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R (R Z7801 u52 52) u116 116),Z1831,Z1831⟩,(R Z2850 u63 63),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z6719 u68 68),Z1079,Z1079⟩,Z2055,(R (R Z3123 u116 116) u122 122),Z5244⟩⟩,⟨⟨⟨Z247,(R (R Z5742 u63 63) u127 127),Z247,Z247⟩,⟨Z1391,Z7069,Z1391,Z1391⟩,(R (R u45 Z2316 45) u61 61),Z3710⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z6180 u82 82),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1735,(R (R Z7603 u52 52) u116 116),Z1735,Z1735⟩,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z782,Z6472,Z782,Z782⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z7849 u52 52) u116 116),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R Z2926 u116 116),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z6807 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2160,(R u126 Z3305 126),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5814,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7303,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u126 Z2390 126),Z3775⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z6248,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1760,(R Z7688 u28 28),Z1760,Z1760⟩,(R Z2660 u116 116),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z6552 u28 28) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1969,(R u121 Z2961 121),Z4985⟩,⟨⟨Z1182,(R Z6855 u68 68),Z1182,Z1182⟩,Z2206,Z3385,Z5476⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5960 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z7459 u52 52) u116 116),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2463,Z3830⟩,⟨⟨Z691,Z6328,Z691,Z691⟩,⟨Z1802,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z1802,Z1802⟩,(R u62 Z2786 62),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),(R (R Z6648 u52 52) u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1996 7),(R u121 Z3048 121),Z5040⟩,⟨⟨(R Z1231 u84 84),Z6892,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2238,Z3515,Z5611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5707 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1368,(R (R Z7007 u52 52) u116 116),Z1368,Z1368⟩,Z2279,Z3649⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6092,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1695 65),(R (R (R Z7537 u52 52) u82 82) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2535 121),Z3879⟩,⟨⟨(R u71 Z740 71),Z6420,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7815 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z2873 u117 117) u127 127),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1105,(R Z6733 u68 68),Z1105,Z1105⟩,(R u57 Z2093 57),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5258⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5759,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u90 Z1424 90),(R (R Z7156 u52 52) u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 (R u45 Z2351 45) 62),Z3733⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6196 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1744,(R Z7623 u104 104),Z1744,Z1744⟩,Z2613,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z794,Z6492,Z794,Z794⟩,Z1925,(R (R Z2930 u104 104) u116 116),Z4926⟩,⟨⟨(R u7 Z1148 7),(R Z6818 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2166,Z3322,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5851 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1516 62),(R Z7383 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2401,Z3782⟩,⟨⟨Z655,Z6264,Z655,Z655⟩,⟨Z1764,(R (R Z7710 u52 52) u116 116),Z1764,Z1764⟩,(R Z2664 u116 116),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6576,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1974 u104 104),(R u62 (R u57 Z2966 57) 62),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u20 Z1200 20),(R (R (R Z6861 u52 52) u68 68) u116 116),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2217,Z3415,Z5492⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5992 u28 28) u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,(R Z7479 u104 104),Z1640,Z1640⟩,(R Z2480 u64 64),Z3854⟩,⟨⟨(R Z703 u94 94),Z6348,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1814 u67 67),Z7778,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2792 62),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),(R (R Z6668 u52 52) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u71 Z2019 71),(R Z3069 u127 127),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z6923,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2243,Z3574,(R (R Z5616 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5651 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1277 121),Z6942,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2250,Z3610⟩,⟨⟨(R u65 Z415 65),(R Z6028 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1654 u94 94),(R (R (R Z7499 u52 52) u82 82) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2501 u104 104),Z3862⟩,⟨⟨(R u7 Z713 7),(R Z6368 u82 82),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z7788 u104 104),Z1819,Z1819⟩,(R u126 Z2816 126),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R (R Z6704 u52 52) u116 116),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2041,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5215⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5732,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,(R Z7054 u82 82),Z1376,Z1376⟩,(R Z2291 u76 76),Z3675⟩,⟨⟨(R u90 Z483 90),Z6136,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1704 65),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2556 u117 117),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z6444 u52 52) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,(R (R Z7832 u52 52) u116 116),Z1871,Z1871⟩,Z2888,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z6784 u68 68),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u121 Z2123 121),(R u126 Z3202 126),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5778 u63 63) u127 127),Z293,Z293⟩,⟨(R u29 Z1455 29),(R (R Z7270 u52 52) u116 116),(R u29 Z1455 29),(R u29 Z1455 29)⟩,(R u62 Z2362 62),Z3756⟩,⟨⟨(R u45 (R u29 Z609 29) 45),(R Z6216 u104 104),(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨Z1753,Z7634,Z1753,Z1753⟩,Z2651,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z6512,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1945,(R u121 Z2954 121),Z4935⟩,⟨⟨(R u71 Z1165 71),(R (R Z6839 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2180,Z3351,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5868 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7419,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2448 u109 109) u127 127),Z3803⟩,⟨⟨Z666,Z6292,Z666,Z666⟩,⟨(R Z1790 u3 3),(R (R Z7728 u52 52) u116 116),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R Z943 u3 3),(R (R Z6596 u52 52) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u7 Z1984 7),(R u57 Z3021 57),Z5010⟩,⟨⟨Z1217,(R (R Z6874 u68 68) u104 104),Z1217,Z1217⟩,Z2223,Z3458,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z6957 u52 52) u82 82) u116 116),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,Z2259,Z3619⟩,⟨⟨(R u65 Z424 65),(R Z6048 u82 82),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z7513 u82 82),Z1659,Z1659⟩,(R Z2506 u104 104),Z3868⟩,⟨⟨(R u7 Z720 7),(R Z6392 u82 82),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z7794 u52 52) u116 116),Z1825,Z1825⟩,(R u53 Z2826 53),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z6715 u68 68),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2052,(R (R Z3118 u116 116) u122 122),Z5236⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5737 u63 63) u127 127),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1388,(R Z7063 u104 104),Z1388,Z1388⟩,(R u45 Z2299 45),Z3691⟩,⟨⟨(R Z488 u76 76),Z6168,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1726,Z7584,Z1726,Z1726⟩,(R Z2586 u52 52),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z774,Z6460,Z774,Z774⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R (R Z7844 u52 52) u104 104) u116 116),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,Z2908,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6795 u68 68) u82 82),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2141,(R u126 Z3302 126),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5801 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z7293 u82 82),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,(R u62 Z2368 62),Z3761⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6236,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1757,(R (R (R Z7680 u52 52) u104 104) u116 116),Z1757,Z1757⟩,Z2657,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z6532,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1956,(R u121 Z2958 121),Z4980⟩,⟨⟨(R u71 Z1172 71),(R Z6852 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2187 u122 122),Z3375,Z5468⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5906,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,(R Z7456 u104 104),Z1606,Z1606⟩,Z2454,Z3824⟩,⟨⟨Z680,(R Z6312 u28 28),Z680,Z680⟩,⟨Z1796,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1796,Z1796⟩,(R u62 (R u53 Z2780 53) 62),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6632,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1992 7),(R u57 Z3034 57),Z5027⟩,⟨⟨Z1228,(R (R (R Z6883 u52 52) u68 68) u116 116),Z1228,Z1228⟩,Z2232,Z3501,Z5598⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5697 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1358,Z6983,Z1358,Z1358⟩,Z2273,Z3644⟩,⟨⟨(R u65 Z431 65),Z6068,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z7520 u52 52) u82 82) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3876⟩,⟨⟨(R u71 Z733 71),Z6408,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,(R Z7808 u104 104),Z1833,Z1833⟩,Z2857,(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z6720 u68 68),Z1082,Z1082⟩,Z2083,(R u62 Z3191 62),Z5245⟩⟩,⟨⟨⟨Z267,Z5750,Z267,Z267⟩,⟨Z1392,Z7073,Z1392,Z1392⟩,(R (R u45 Z2318 45) u61 61),Z3713⟩,⟨⟨(R Z519 u3 3),Z6184,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1740,(R (R Z7610 u52 52) u116 116),Z1740,Z1740⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z6476 u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z7851 u52 52) u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R (R Z2927 u104 104) u116 116),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z6809 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2161,(R u126 Z3306 126),Z5300⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5815 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z7309 u82 82),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u126 Z2391 126),Z3776⟩,⟨⟨Z652,Z6252,Z652,Z652⟩,⟨Z1761,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1761,Z1761⟩,(R Z2661 u116 116),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6560 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1971 u104 104),(R u121 Z2962 121),Z4989⟩,⟨⟨(R u20 Z1189 20),(R Z6856 u68 68),(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2207,Z3386,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5972 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1637,(R (R Z7466 u52 52) u116 116),Z1637,Z1637⟩,Z2472,Z3833⟩,⟨⟨(R Z699 u94 94),(R Z6332 u104 104),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1805,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1805,Z1805⟩,(R u62 Z2787 62),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z971 20),Z6652,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1997 7),(R u121 Z3058 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z1233 u84 84),Z6897,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2239,Z3528,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,(R (R Z7014 u52 52) u116 116),Z1369,Z1369⟩,Z2280,Z3651⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z6100,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u65 Z1698 65),(R Z7538 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨(R u71 Z742 71),Z6424,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z7821 u52 52) u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z1106,(R (R (R Z6746 u52 52) u68 68) u116 116),Z1106,Z1106⟩,(R u57 (R u45 Z2095 45) 57),(R u126 Z3195 126),Z5262⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5771,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u90 Z1433 90),Z7160,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u62 (R u45 Z2354 45) 62),Z3735⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6200,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1746,(R (R (R Z7625 u52 52) u104 104) u116 116),Z1746,Z1746⟩,Z2625,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z798,(R Z6496 u28 28),Z798,Z798⟩,Z1928,(R u57 Z2939 57),Z4927⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6827 u52 52) u68 68) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2171,Z3326,Z5310⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5852 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1520 62),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u45 Z2402 45),Z3783⟩,⟨⟨Z657,Z6268,Z657,Z657⟩,⟨Z1765,(R (R Z7716 u52 52) u116 116),Z1765,Z1765⟩,Z2665,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R Z859 u82 82),Z6580,(R Z859 u82 82),(R Z859 u82 82)⟩,Z1975,(R u62 (R u57 Z2970 57) 62),Z5002⟩,⟨⟨(R u20 Z1201 20),(R (R Z6864 u68 68) u104 104),(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z2219,Z3422,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u104 104),(R Z5996 u68 68),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1649,(R (R (R Z7481 u52 52) u104 104) u116 116),Z1649,Z1649⟩,Z2486,Z3858⟩,⟨⟨(R Z704 u94 94),(R Z6352 u82 82),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1815 u67 67),Z7779,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u126 Z2809 126),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6672,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R u71 Z2021 71),Z3071,Z5054⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z6928,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2244,Z3591,Z5632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5652 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u90 Z1317 90),(R (R Z6944 u52 52) u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2253,Z3613⟩,⟨⟨(R u65 Z418 65),Z6036,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1655 u94 94),(R Z7503 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2502 u104 104),Z3863⟩,⟨⟨(R u7 Z714 7),(R Z6376 u82 82),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R (R (R Z7789 u52 52) u104 104) u116 116),Z1820,Z1820⟩,(R u126 Z2818 126),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6708,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2042,Z3104,Z5216⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1377,Z7055,Z1377,Z1377⟩,(R Z2292 u76 76),Z3677⟩,⟨⟨Z484,Z6144,Z484,Z484⟩,⟨Z1706,(R (R (R Z7564 u52 52) u82 82) u116 116),Z1706,Z1706⟩,Z2560,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6448,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u45 Z1876 45),(R Z7834 u104 104),(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z6789 u68 68),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u121 Z2125 121),(R u126 Z3207 126),Z5272⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5782 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u29 Z1459 29),(R Z7283 u104 104),(R u29 Z1459 29),(R u29 Z1459 29)⟩,(R u62 Z2364 62),Z3758⟩,⟨⟨(R u45 (R u29 Z615 29) 45),Z6224,(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,⟨Z1754,Z7639,Z1754,Z1754⟩,Z2652,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z6516 u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1948,(R u121 Z2955 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6844 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2183 u122 122),Z3353,Z5458⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5872 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7421 u52 52) u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R Z2450 u109 109) u127 127),Z3805⟩,⟨⟨Z667,(R Z6296 u82 82),Z667,Z667⟩,⟨(R Z1791 u3 3),(R (R Z7732 u52 52) u116 116),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2772,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z958,Z6600,Z958,Z958⟩,(R u7 Z1986 7),(R u57 Z3022 57),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1222,(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),Z1222,Z1222⟩,Z2224,Z3469,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5671 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6973,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,Z2269,Z3620⟩,⟨⟨(R u65 Z427 65),Z6052,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z7516 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3873⟩,⟨⟨(R u7 Z722 7),(R (R (R Z6396 u52 52) u82 82) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z7798 u104 104),Z1827,Z1827⟩,(R u53 Z2828 53),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,(R Z6716 u68 68),Z1076,Z1076⟩,Z2053,(R (R Z3119 u116 116) u122 122),Z5237⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5740,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1389,Z7064,Z1389,Z1389⟩,(R u45 Z2308 45),Z3696⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6172,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1729,(R (R Z7586 u52 52) u116 116),Z1729,Z1729⟩,Z2592,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z6464,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R (R Z7846 u52 52) u104 104) u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2913,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6802 u68 68) u82 82),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2157,(R u126 Z3303 126),Z5293⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5805,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u29 Z1470 29) u61 61),Z7294,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,(R u126 Z2386 126),Z3762⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z6240 u82 82),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1758,(R (R Z7683 u52 52) u116 116),Z1758,Z1758⟩,Z2658,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z811,(R Z6544 u28 28),Z811,Z811⟩,Z1957,(R u121 Z2959 121),Z4981⟩,⟨⟨(R u71 Z1174 71),(R Z6853 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2188 u122 122),Z3382,Z5470⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5910,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1614,Z7457,Z1614,Z1614⟩,Z2459,Z3827⟩,⟨⟨Z683,Z6316,Z683,Z683⟩,⟨Z1797,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1797,Z1797⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6636 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u7 Z1993 7),(R u121 Z3046 121),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R Z1229 u84 84),(R Z6887 u82 82),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2233,Z3503,Z5605⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5701 u63 63) u127 127),Z35,Z35⟩,⟨Z1359,Z6988,Z1359,Z1359⟩,Z2274,Z3645⟩,⟨⟨Z436,Z6076,Z436,Z436⟩,⟨(R u65 Z1692 65),(R (R Z7522 u28 28) u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 (R u53 Z2524 53) 57),Z3877⟩,⟨⟨(R u71 Z736 71),(R Z6412 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1836,(R (R (R Z7810 u52 52) u104 104) u116 116),Z1836,Z1836⟩,Z2858,(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z1088,(R (R (R Z6729 u52 52) u68 68) u116 116),Z1088,Z1088⟩,(R u57 Z2086 57),(R u62 Z3192 62),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5751 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1393,Z7078,Z1393,Z1393⟩,(R (R u45 Z2320 45) u61 61),Z3715⟩,⟨⟨Z535,Z6188,Z535,Z535⟩,⟨Z1741,Z7614,Z1741,Z1741⟩,(R (R Z2611 u82 82) u122 122),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z784 u12 12),Z6484,(R Z784 u12 12),(R Z784 u12 12)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z2928 u104 104),Z4922⟩,⟨⟨(R u7 Z1145 7),(R Z6814 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2162,Z3318,Z5301⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5816 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7341 u52 52) u116 116),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u126 Z2393 126),Z3778⟩,⟨⟨Z653,(R Z6256 u28 28),Z653,Z653⟩,⟨Z1762,(R (R Z7703 u52 52) u116 116),Z1762,Z1762⟩,(R Z2662 u116 116),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6568 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1972 u104 104),(R u121 Z2963 121),Z4991⟩,⟨⟨(R u20 Z1193 20),(R (R Z6858 u68 68) u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2210,Z3388,Z5489⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5980 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1638,(R Z7474 u104 104),Z1638,Z1638⟩,(R Z2475 u64 64),Z3835⟩,⟨⟨(R Z701 u94 94),Z6340,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1808,Z7772,Z1808,Z1808⟩,(R u62 Z2789 62),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z6656 u104 104),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2016 71),(R u121 Z3059 121),Z5045⟩,⟨⟨(R Z1234 u84 84),(R Z6918 u82 82),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2241,Z3550,Z5614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5714,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1372,(R Z7022 u104 104),Z1372,Z1372⟩,Z2282,Z3671⟩,⟨⟨(R u90 Z472 90),Z6112,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1700 65),(R (R (R Z7544 u52 52) u82 82) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z6428,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z7823 u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R Z2876 u127 127),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z1118,(R (R (R Z6762 u52 52) u68 68) u116 116),Z1118,Z1118⟩,(R u121 Z2112 121),(R u126 Z3197 126),Z5263⟩⟩,⟨⟨⟨Z288,Z5772,Z288,Z288⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7163 u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u62 (R u45 Z2356 45) 62),Z3737⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6204,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1749,(R (R Z7628 u52 52) u116 116),Z1749,Z1749⟩,Z2630,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z799,Z6500,Z799,Z799⟩,Z1931,(R u57 Z2940 57),Z4931⟩,⟨⟨(R u71 Z1158 71),(R (R Z6834 u68 68) u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2173,Z3328,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5856 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R Z7393 u52 52) u116 116),Z1553,Z1553⟩,(R u45 Z2403 45),Z3784⟩,⟨⟨Z660,Z6272,Z660,Z660⟩,⟨Z1773,(R (R Z7721 u52 52) u116 116),Z1773,Z1773⟩,(R u53 Z2735 53),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z6584 u104 104),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z1976 u104 104),(R u62 (R u57 Z2971 57) 62),Z5003⟩,⟨⟨Z1206,(R Z6865 u68 68),Z1206,Z1206⟩,Z2220,Z3425,Z5496⟩⟩,⟨⟨⟨Z387,(R Z6008 u68 68),Z387,Z387⟩,⟨Z1650,(R (R Z7484 u52 52) u116 116),Z1650,Z1650⟩,Z2487,Z3859⟩,⟨⟨Z705,(R Z6356 u82 82),Z705,Z705⟩,⟨(R Z1816 u67 67),(R (R Z7780 u52 52) u116 116),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u126 Z2812 126),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z6680 u104 104),Z1023,Z1023⟩,(R u71 Z2022 71),(R (R Z3092 u52 52) u64 64),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z6932 u82 82),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2245,Z3594,Z5636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z6950 u82 82),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,Z2254,Z3615⟩,⟨⟨(R u65 Z421 65),Z6040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1656 u94 94),(R Z7508 u82 82),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2504 u104 104),Z3864⟩,⟨⟨(R u7 Z716 7),(R Z6380 u82 82),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z7791,Z1822,Z1822⟩,(R Z2821 u117 117),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z6712 u52 52) u116 116),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2044,Z3107,Z5217⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,Z7059,Z1384,Z1384⟩,(R Z2293 u76 76),Z3689⟩,⟨⟨(R u90 Z485 90),Z6148,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1712,(R (R (R Z7566 u52 52) u82 82) u116 116),Z1712,Z1712⟩,(R Z2581 u52 52),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z754,Z6452,Z754,Z754⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7838 u52 52) u116 116),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z1129,(R (R (R Z6791 u52 52) u68 68) u116 116),Z1129,Z1129⟩,(R Z2131 u109 109),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5274⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5787 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u29 Z1461 29),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u62 Z2365 62),Z3759⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R (R Z6228 u52 52) u116 116),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,⟨Z1755,(R (R Z7641 u52 52) u116 116),Z1755,Z1755⟩,Z2655,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6524,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1949,(R u121 Z2956 121),Z4955⟩,⟨⟨(R u71 Z1169 71),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2185 u122 122),Z3372,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5890,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7430,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2451 u109 109) u127 127),Z3806⟩,⟨⟨Z675,Z6304,Z675,Z675⟩,⟨Z1793,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1793,Z1793⟩,(R u62 (R u53 Z2774 53) 62),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z961,Z6616,Z961,Z961⟩,(R u7 Z1987 7),(R u57 Z3032 57),Z5019⟩,⟨⟨Z1223,(R (R (R Z6879 u52 52) u68 68) u116 116),Z1223,Z1223⟩,Z2226,Z3471,(R (R Z5508 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5679 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,Z6978,Z1341,Z1341⟩,Z2270,Z3632⟩,⟨⟨(R u65 Z428 65),Z6056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z7518 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R u7 Z723 7),(R Z6400 u82 82),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z7799,Z1829,Z1829⟩,(R u53 Z2837 53),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z1077,(R (R Z6717 u68 68) u82 82),Z1077,Z1077⟩,Z2054,(R Z3120 u122 122),Z5241⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5741,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1390,(R Z7068 u82 82),Z1390,Z1390⟩,(R u45 Z2310 45),Z3708⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z6176,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1734,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1734,Z1734⟩,(R (R Z2607 u116 116) u122 122),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z6468,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z2925 u104 104) u116 116),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R (R (R Z6804 u52 52) u68 68) u82 82) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2159,(R u126 Z3304 126),Z5296⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5810 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u29 Z1472 29) u61 61),Z7298,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,(R u126 Z2388 126),Z3763⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z6244,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1759,(R (R Z7687 u52 52) u116 116),Z1759,Z1759⟩,Z2659,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6548 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1968,(R u121 Z2960 121),Z4984⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z6854 u52 52) u68 68) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2189,Z3384,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5918,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7458,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2461,Z3829⟩,⟨⟨Z689,Z6324,Z689,Z689⟩,⟨Z1799,(R (R Z7759 u28 28) u104 104),Z1799,Z1799⟩,(R u62 Z2783 62),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6644,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u7 Z1995 7),(R u121 Z3047 121),Z5036⟩,⟨⟨(R Z1230 u84 84),Z6888,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2236,Z3505,(R (R Z5607 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5706 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1363 u28 28),(R (R Z6990 u52 52) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2276,Z3647⟩,⟨⟨Z440,(R Z6084 u104 104),Z440,Z440⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7529 u28 28) u52 52) u82 82) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 (R u53 Z2525 53) 57),Z3878⟩,⟨⟨(R u71 Z739 71),Z6416,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1846,(R (R Z7813 u52 52) u116 116),Z1846,Z1846⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1100,(R Z6732 u68 68),Z1100,Z1100⟩,(R u57 (R u45 Z2089 45) 57),(R u62 Z3193 62),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5752 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u90 Z1421 90),(R (R Z7150 u52 52) u116 116),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2348,Z3719⟩,⟨⟨Z538,Z6192,Z538,Z538⟩,⟨Z1743,(R (R Z7621 u52 52) u116 116),Z1743,Z1743⟩,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z788,(R (R Z6488 u52 52) u116 116),Z788,Z788⟩,Z1924,(R (R Z2929 u104 104) u116 116),Z4924⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z6816 u52 52) u68 68) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2164,Z3319,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5842 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1515 62),(R (R Z7375 u52 52) u116 116),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2394 126),Z3780⟩,⟨⟨Z654,Z6260,Z654,Z654⟩,⟨Z1763,Z7704,Z1763,Z1763⟩,(R Z2663 u116 116),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z6572,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1973 u104 104),(R (R u121 Z2964 121) u122 122),Z4992⟩,⟨⟨(R u20 Z1195 20),(R Z6859 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2216,Z3390,Z5491⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5988 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1639,(R (R Z7477 u52 52) u116 116),Z1639,Z1639⟩,(R Z2477 u64 64),Z3839⟩,⟨⟨(R Z702 u94 94),(R (R Z6344 u52 52) u116 116),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1813 u67 67),(R (R Z7774 u52 52) u116 116),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u62 Z2790 62),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z6664,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2018 71),(R u121 Z3060 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1235,Z6919,Z1235,Z1235⟩,Z2242,Z3572,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5716 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1373,(R (R (R Z7029 u52 52) u104 104) u116 116),Z1373,Z1373⟩,Z2285,Z3672⟩,⟨⟨Z473,Z6124,Z473,Z473⟩,⟨(R u65 Z1701 65),(R (R Z7557 u82 82) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z6432 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z7825 u52 52) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z6764 u68 68),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u121 Z2117 121),(R u126 Z3198 126),Z5265⟩⟩,⟨⟨⟨Z290,(R (R Z5773 u63 63) u127 127),Z290,Z290⟩,⟨(R u29 Z1449 29),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u29 Z1449 29),(R u29 Z1449 29)⟩,(R u62 (R u45 Z2358 45) 62),Z3738⟩,⟨⟨Z599,Z6208,Z599,Z599⟩,⟨Z1750,(R (R Z7630 u52 52) u116 116),Z1750,Z1750⟩,Z2632,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z800,Z6504,Z800,Z800⟩,Z1937,(R u57 Z2945 57),Z4932⟩,⟨⟨(R u71 Z1161 71),(R Z6835 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2175,Z3335,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5861 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u29 Z1554 29),(R Z7407 u82 82),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2432,Z3789⟩,⟨⟨Z663,(R Z6276 u104 104),Z663,Z663⟩,⟨(R Z1787 u3 3),(R Z7723 u104 104),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z917,Z6589,Z917,Z917⟩,Z1977,Z3018,Z5006⟩,⟨⟨Z1210,(R (R (R Z6867 u52 52) u68 68) u116 116),Z1210,Z1210⟩,Z2221,Z3427,Z5497⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6016 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1651,(R (R Z7486 u52 52) u116 116),Z1651,Z1651⟩,Z2493,Z3860⟩,⟨⟨(R u7 Z707 7),(R Z6360 u82 82),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u67 67),(R (R Z7785 u52 52) u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u126 Z2813 126),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u71 Z2023 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z6933,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2247,Z3595,(R (R Z5637 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22728 ok22728)
