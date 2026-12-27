import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24690 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150548916650155622428) (lf 155653) (lf 155653)) (node (lf 4228243499) (lf 1130517868430622782) (lf 4228243499) (lf 4228243499)) (lf 14698586323) (lf 25636552798)) (node (node (lf 1695889) (lf 8043645201829859950636) (lf 1695889) (lf 1695889)) (node (lf 4228276267) (lf 7453151215494289850380) (lf 4228276267) (lf 4228276267)) (lf 6510321749) (lf 3309873)) (node (node (lf 6107144219) (lf 9150611998930776129622) (lf 6107144219) (lf 6107144219)) (node (lf 117111747322053) (lf 7453277321781414592534) (lf 117111747322053) (lf 117111747322053)) (lf 128108474425509) (lf 3473785)) (node (node (lf 15235113123) (lf 138001058578458) (lf 15235113123) (lf 15235113123)) (node (lf 119860593516738) (lf 114361557975110) (lf 119860593516738) (lf 119860593516738)) (lf 202317119488048) (lf 116561655005256))) (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766673) (lf 1130531063778312272) (lf 106114751766673) (lf 106114751766673)) (lf 120960574963908) (lf 3383707)) (node (node (lf 9731940489) (lf 8043744286519220420662) (lf 9731940489) (lf 9731940489)) (node (lf 532543) (lf 936825693675978764) (lf 532543) (lf 532543)) (lf 14832738461) (lf 3227975)) (node (node (lf 18143888187405) (lf 1130493675550572552) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1071971070590451734) (lf 56630151028807) (lf 56630151028807)) (lf 13208400238713586335782) (lf 3506559)) (node (node (lf 1324114369164140578) (lf 114357061681184) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 121510062301381) (lf 936856480001867844) (lf 121510062301381) (lf 121510062301381)) (lf 1859763) (lf 126458065109076))) (node (node (node (lf 145136608681988) (lf 119860189937736) (lf 145136608681988) (lf 145136608681988)) (node (lf 12416491669) (lf 8559982879317617229832) (lf 12416491669) (lf 12416491669)) (lf 135254830145686) (lf 3293455)) (node (node (lf 12013723795) (lf 7896161336625625464904) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047702576) (lf 675621312663830548) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1008928926708908190) (lf 3391835)) (node (node (lf 6375612447) (lf 1130496974353940492) (lf 6375612447) (lf 6375612447)) (node (lf 4899528713) (lf 1044942872669356064) (lf 4899528713) (lf 4899528713)) (lf 7047274569) (lf 1572928)) (node (node (lf 385067) (lf 1130507971215212582) (lf 385067) (lf 385067)) (lf 6376005711) (lf 7986667575) (lf 112160655638556))) (node (node (node (lf 112711552868493) (lf 119861129461846) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 1044909887320539144) (lf 135802102669479) (lf 135802102669479)) (lf 52232909905995) (lf 3326235)) (node (node (lf 954848892909928580) (lf 9150539935839179931724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 936830091722801172) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 1130488178931875862) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127557309112516) (lf 1071967773129261094) (lf 127557309112516) (lf 127557309112516)) (lf 24294211658) (lf 136350985551916)) (node (node (lf 97318390292621) (lf 138004682588202) (lf 97318390292621) (lf 97318390292621)) (lf 114912858317001) (lf 140754200477880) (lf 7379562406379015110684)))) (node (node (node (node (lf 548883) (lf 8412724189696705167388) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 138004682752062) (lf 12819243183) (lf 12819243183)) (lf 14430134467) (lf 17249018049)) (node (node (lf 113261375897744) (lf 9150593961442522431532) (lf 113261375897744) (lf 113261375897744)) (node (lf 1414164371881738266) (lf 1071938084570038284) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 6241820701) (lf 3440955)) (node (node (lf 120407194837147) (lf 9150612001129799385178) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 936849887629803542) (lf 125907571875973) (lf 125907571875973)) (lf 128108474179749) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 1130514567479771162) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 130855843856464) (lf 44535388921869) (lf 44535388921869)) (lf 974899) (lf 125357748158536))) (node (node (node (lf 2483134469) (lf 119858981978166) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 5460866824533992112136) (lf 864788446912544912) (lf 864788446912544912)) (lf 120960574849172) (lf 3260681)) (node (node (lf 14026940553) (lf 8412724203990356328502) (lf 14026940553) (lf 14026940553)) (node (lf 516143) (lf 7010555458514021908492) (lf 516143) (lf 516143)) (lf 6510338135) (lf 3162443)) (node (node (lf 86322065875085) (lf 138001058430984) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504451858498) (lf 936833390257373210) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 131407143526567) (lf 100066027552796)) (node (node (lf 127005875298467) (lf 16846274592) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323533) (lf 130855440302150) (lf 130306155323533) (lf 130306155323533)) (lf 958565) (lf 125358687682646))) (node (node (node (lf 9664798852) (lf 136352864600136) (lf 9664798852) (lf 9664798852)) (node (lf 11946721428) (lf 101164197134344) (lf 11946721428) (lf 11946721428)) (lf 8120885333) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 8043744296414825070664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744825) (lf 693635711173345300) (lf 141300197744825) (lf 141300197744825)) (lf 6510338141) (lf 3277151)) (node (node (lf 4228112407) (lf 137998105100300) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 936859778536783904) (lf 44535120437257) (lf 44535120437257)) (lf 8121032777) (lf 1753174)) (node (node (lf 11678351531) (lf 1130517866820010022) (lf 11678351531) (lf 11678351531)) (lf 14027448523) (lf 16577781975) (lf 125354795368476))) (node (node (node (lf 918828891648401540) (lf 136354072559706) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968320663) (lf 1071984263790657544) (lf 135801968320663) (lf 135801968320663)) (lf 12765561280206010400794) (lf 3244321)) (node (node (lf 1252047977422446610) (lf 8412724216084984234060) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1017928978064244931) (lf 1071971070456234004) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 15504023779) (lf 3441009)) (node (node (lf 1335331) (lf 1130500273559961622) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1071961176327831594) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 116560447045686)) (node (node (lf 130304007577765) (lf 1130517867491098672) (lf 130304007577765) (lf 130304007577765)) (lf 114912724066449) (lf 958557) (lf 7822320292945868685340)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 138002668585030) (lf 16040452267) (lf 16040452267)) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 3288473613) (lf 7896071254737473241142) (lf 3288473613) (lf 3288473613)) (node (lf 499757) (lf 7453160222693544607756) (lf 499757) (lf 499757)) (lf 14832853205) (lf 3350935)) (node (node (lf 119857371906203) (lf 137997837049864) (lf 119857371906203) (lf 119857371906203)) (node (lf 125908377182341) (lf 8560145016600784257046) (lf 125908377182341) (lf 125908377182341)) (lf 1044961022799544484) (lf 3473789)) (node (node (lf 11611185285) (lf 138004682457114) (lf 11611185285) (lf 11611185285)) (node (lf 12249052440094493409292) (lf 8191237178713918963774) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2056439) (lf 117661435084876))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (node (lf 1499315) (lf 5534689829625983565832) (lf 1499315) (lf 1499315)) (lf 52232641470535) (lf 3195149)) (node (node (lf 1543675923) (lf 7822338327135587500096) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550638) (lf 1071961174314565644) (lf 105565935550638) (lf 105565935550638)) (lf 123710025195735) (lf 3457357)) (node (node (lf 120956816408724) (lf 1130517864806744072) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120453701) (lf 1044919782925189146) (lf 44535120453701) (lf 44535120453701)) (lf 1071984270166999206) (lf 116558702215196)) (node (node (lf 126456052375714) (lf 1130507971080994852) (lf 126456052375714) (lf 126456052375714)) (node (lf 8117504253868195217548) (lf 1071984268219842634) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147495) (lf 136354072559706))) (node (node (node (lf 13422952585) (lf 125358016593996) (lf 13422952585) (lf 13422952585)) (node (lf 11437512784544503578662) (lf 7231979435594699227144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510256201) (lf 3227927)) (node (node (lf 1243039678521843716) (lf 9150566955237920948296) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 140750441922744) (lf 81368558338068) (lf 140750441922744) (lf 140750441922744)) (lf 6510321697) (lf 3391845)) (node (node (lf 12819095707) (lf 137998641659924) (lf 12819095707) (lf 12819095707)) (node (lf 7047094345) (lf 130857453813792) (lf 7047094345) (lf 7047094345)) (lf 136904835899593) (lf 1884262)) (node (node (lf 26941055131685) (lf 138001058709546) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 2039929) (lf 7084324429206577840156))) (node (node (node (lf 385041) (lf 126459138850916) (lf 385041) (lf 385041)) (node (lf 9076653868811560468630) (lf 6051198665889813790732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224371956933029675210) (lf 3162407)) (node (node (lf 118209782145171) (lf 8265105231896812109908) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 693636810684973078) (lf 55531042054213) (lf 55531042054213)) (lf 15504007331) (lf 3391859)) (node (node (lf 11208532131) (lf 1130517865746268182) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 8191210149419573297200) (lf 6107553867) (lf 6107553867)) (lf 16040902830) (lf 125356540198966)) (node (node (lf 1062946280693907596) (lf 138002266783818) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8265082710607389065360) (lf 2105595) (lf 8043699236229295472668)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1130517869235929162) (lf 1450033) (lf 1450033)) (lf 5704818709) (lf 3252619)) (node (node (lf 5435957257) (lf 8043699250522946633782) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 693631313126834188) (lf 4094009373) (lf 4094009373)) (lf 15101305037) (lf 3522881)) (node (node (lf 18143888236565) (lf 1130484879457419272) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1044917583901933590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273252903) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 16845832224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 8191291221909447508030) (lf 114912724082829) (lf 114912724082829)) (lf 2056419) (lf 117661971955796))) (node (node (node (lf 11074183301) (lf 136352327729216) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 5682272789415183171592) (lf 12282388627) (lf 12282388627)) (lf 135254830145746) (lf 3162383)) (node (node (lf 10403094675) (lf 8265096213702441074752) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 1071971069919363084) (lf 105015575691422) (lf 105015575691422)) (lf 122610245099727) (lf 3490133)) (node (node (lf 1302559) (lf 666609718516678668) (lf 1302559) (lf 1302559)) (node (lf 5436416071) (lf 114361557975072) (lf 5436416071) (lf 5436416071)) (lf 1908841) (lf 125354795368476)) (node (node (lf 25841543503907) (lf 138004682539044) (lf 25841543503907) (lf 25841543503907)) (lf 8707854109071898083468) (lf 974935) (lf 136354877866086))) (node (node (node (lf 9887652997286160605188) (lf 123159530176596) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015777091751) (lf 882780298453483528) (lf 105015777091751) (lf 105015777091751)) (lf 1549291054145634376) (lf 3162395)) (node (node (lf 10537312389) (lf 9150620998433449492552) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 936849887495585812) (lf 4765294659) (lf 4765294659)) (lf 140752589668572) (lf 3457383)) (node (node (lf 14966841503) (lf 137998641971220) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035269) (lf 8191210142822503530532) (lf 128107132035269) (lf 128107132035269)) (lf 1117020816129425608) (lf 116559775957036)) (node (node (lf 24741897609229) (lf 1130514568553513002) (lf 24741897609229) (lf 24741897609229)) (lf 5436448841) (lf 136905775456441) (lf 9150359765465805717532))) (node (node (node (lf 647215) (lf 7822239236948668891180) (lf 647215) (lf 647215)) (node (lf 16711688377) (lf 828743704692031500) (lf 16711688377) (lf 16711688377)) (lf 6510321755) (lf 3326247)) (node (node (lf 117659959279767) (lf 8412724220483030745172) (lf 117659959279767) (lf 117659959279767)) (node (lf 125907571876035) (lf 855766396733489174) (lf 125907571876035) (lf 125907571876035)) (lf 13134604255219359170628) (lf 3375481)) (node (node (lf 11476983971) (lf 1130493676758532122) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 1071984266475012144) (lf 981897982156300482) (lf 981897982156300482)) (lf 131407076245678) (lf 117660629778496)) (node (node (lf 3288719403) (lf 16846274744) (lf 3288719403) (lf 3288719403)) (lf 1008921229187940496) (lf 2105565) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 286725) (lf 8265123215508996046876) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1130525565012131902) (lf 4228243495) (lf 4228243495)) (lf 14295916739) (lf 25636552766)) (node (node (lf 1433759) (lf 8265006130714777223212) (lf 1433759) (lf 1433759)) (node (lf 4228210715) (lf 7674512144379207122956) (lf 4228210715) (lf 4228210715)) (lf 6510321741) (lf 3359031)) (node (node (lf 6107160603) (lf 9150621006130030886998) (lf 6107160603) (lf 6107160603)) (node (lf 125907840344261) (lf 7674638250666331865110) (lf 125907840344261) (lf 125907840344261)) (lf 125909316706469) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 1130507970409906202) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 127555697705030) (lf 1679437) (lf 1679437)) (lf 958547) (lf 117661166649416))) (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 138004682899536) (lf 864788446912544912) (lf 864788446912544912)) (lf 120960574963860) (lf 3178761)) (node (node (lf 11879456909) (lf 8486466144289054965814) (lf 11879456909) (lf 11879456909)) (node (lf 4362592311) (lf 7010501415318493364236) (lf 4362592311) (lf 4362592311)) (lf 1826911) (lf 3260743)) (node (node (lf 33537319477261) (lf 1130494775062216712) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687899719) (lf 1071984264730181654) (lf 56630687899719) (lf 56630687899719)) (lf 128108608643239) (lf 3539327)) (node (node (lf 1324114369164197927) (lf 138002668584992) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 130306155323589) (lf 1044942872669372484) (lf 130306155323589) (lf 130306155323589)) (lf 1728691) (lf 136353669906516))) (node (node (node (lf 1188989885118226436) (lf 123158724870216) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12349489316) (lf 999873890375434248) (lf 12349489316) (lf 12349489316)) (lf 1108007568553951382) (lf 3326223)) (node (node (lf 14161207443) (lf 8265096218100487585864) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702560) (lf 7674521155976508391444) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1008928926440472734) (lf 3473755)) (node (node (lf 2080595991) (lf 1130500272888872972) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 111055641034784) (lf 57729259986953) (lf 57729259986953)) (lf 8121032805) (lf 1638472)) (node (node (lf 96218878664867) (lf 1130511269750145062) (lf 96218878664867) (lf 96218878664867)) (lf 5302214727) (lf 16712130791) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841255) (lf 130851011084296) (lf 105015642841255) (lf 105015642841255)) (lf 52232909840411) (lf 3473693)) (node (node (lf 1237015) (lf 8265123241897275113548) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 999880487445512212) (lf 15235326147) (lf 15235326147)) (lf 6913040483) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 137998775877654) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044949476249731208) (lf 8560081977201117233194) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 24294211626) (lf 105565330604086)) (node (node (lf 95119232770189) (lf 1130507971886301232) (lf 95119232770189) (lf 95119232770189)) (lf 123709085573325) (lf 136905708339384) (lf 7527136358968959959068)))) (node (node (node (node (lf 548899) (lf 9150593952646429409308) (lf 548899) (lf 548899)) (node (lf 16040468655) (lf 1130525565414785092) (lf 16040468655) (lf 16040468655)) (lf 14430134419) (lf 17248821441)) (node (node (lf 1187857) (lf 9150620983040286703660) (lf 1187857) (lf 1187857)) (node (lf 1414164371881672730) (lf 6493929530858903093260) (lf 1414164371881672730) (lf 1414164371881672730)) (lf 6241755165) (lf 3473723)) (node (node (lf 120407060603027) (lf 9150621008329054142554) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 1044936278686892054) (lf 125908377247941) (lf 125908377247941)) (lf 130307497435301) (lf 3391869)) (node (node (lf 11611185315) (lf 1130517866014703642) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1044957171689521246) (lf 42336231399437) (lf 42336231399437)) (lf 811091) (lf 126457259802696))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (node (lf 105564995960976) (lf 5682227753418909384712) (lf 105564995960976) (lf 105564995960976)) (lf 1761367) (lf 3293449)) (node (node (lf 14027202705) (lf 9150593966940080570422) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 8560081960708442816524) (lf 106115691372719) (lf 106115691372719)) (lf 6376087639) (lf 3195211)) (node (node (lf 121506572230805) (lf 1130507969201946632) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854519879) (lf 999883785980084250) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 135805726941351) (lf 105563585773596)) (node (node (lf 127005875364007) (lf 1130494776941264932) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1044949469739221062) (lf 121509793800333) (lf 121509793800333)) (lf 958549) (lf 126458199326806))) (node (node (node (lf 109960827576452) (lf 116561923440716) (lf 109960827576452) (lf 109960827576452)) (node (lf 12349374612) (lf 936849886690279432) (lf 12349374612) (lf 12349374612)) (lf 6510272585) (lf 3277077)) (node (node (lf 1220629) (lf 8265105225299742343240) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 7674539170375017906196) (lf 141300197695665) (lf 141300197695665)) (lf 6510338129) (lf 3318163)) (node (node (lf 6375596055) (lf 1130517865075179532) (lf 6375596055) (lf 6375596055)) (node (lf 7047028805) (lf 1044949469739221024) (lf 7047028805) (lf 7047028805)) (lf 136904835916005) (lf 1785946)) (node (node (lf 11544125602) (lf 1130525563401519142) (lf 11544125602) (lf 11544125602)) (lf 14966989007) (lf 16577781943) (lf 126454307012636))) (node (node (node (lf 918828892453732493) (lf 125359358771296) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076653869361651925158) (lf 5534689831825006821388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245066907) (lf 3277089)) (node (node (lf 1252047979033059346) (lf 9150593979034708475980) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1613893) (lf 693636808134836246) (lf 1613893) (lf 1613893)) (lf 15369789635) (lf 3457393)) (node (node (lf 2617548835) (lf 1130507970141470742) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 8560226092389193351210) (lf 50033081294923) (lf 50033081294923)) (lf 15906480301) (lf 117659958689846)) (node (node (lf 130303739076749) (lf 1130525564072607792) (lf 130303739076749) (lf 130303739076749)) (lf 123709085556881) (lf 958525) (lf 8043681221830785957916)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 138003608223814) (lf 12819226791) (lf 12819226791)) (lf 1744981) (lf 3195139)) (node (node (lf 5435957261) (lf 8043645207327418089526) (lf 5435957261) (lf 5435957261)) (node (lf 499741) (lf 7674521151578461880332) (lf 499741) (lf 499741)) (lf 14832853197) (lf 3375425)) (node (node (lf 119857237680274) (lf 137999045009434) (lf 119857237680274) (lf 119857237680274)) (node (lf 8412670172896167502018) (lf 1071961174985654294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1062975421309026468) (lf 3506557)) (node (node (lf 15369347237) (lf 137999715434528) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1071964476204941374) (lf 114912724082885) (lf 114912724082885)) (lf 2023651) (lf 123158993305676))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 5682263782215928414216) (lf 1466531) (lf 1466531)) (lf 65427317907527) (lf 3244301)) (node (node (lf 1812111379) (lf 8043699256020504772672) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550622) (lf 909804095509413900) (lf 105565935550622) (lf 105565935550622)) (lf 123710025195727) (lf 3178833)) (node (node (lf 120956816408716) (lf 1130525561388253192) (lf 120956816408716) (lf 120956816408716)) (node (lf 4899528773) (lf 8560226083593100328986) (lf 4899528773) (lf 4899528773)) (lf 1108013067185963174) (lf 117658213859356)) (node (node (lf 126456052433063) (lf 137999715713060) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707800064226900869260) (lf 1071984268622495824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479) (lf 125359358771296))) (node (node (node (lf 109960827576452) (lf 126457528238156) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091763) (lf 855758700689211400) (lf 105015777091763) (lf 105015777091763)) (lf 8120967253) (lf 3277079)) (node (node (lf 10537312403) (lf 9150593976835685220424) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922736) (lf 936830091722489876) (lf 140750441922736) (lf 140750441922736)) (lf 6510223393) (lf 3424613)) (node (node (lf 14966579355) (lf 1130494775867523092) (lf 14966579355) (lf 14966579355)) (node (lf 5436416009) (lf 8560054952304818077732) (lf 5436416009) (lf 5436416009)) (lf 1117020816129425608) (lf 2031736)) (node (node (lf 33538393350187) (lf 1130507971483648042) (lf 33538393350187) (lf 33538393350187)) (lf 16040845519) (lf 1693419988264583272) (lf 7379472334386467536924))) (node (node (node (lf 647185) (lf 136354743648356) (lf 647185) (lf 647185)) (node (lf 12953526455) (lf 6124985642184786214924) (lf 12953526455) (lf 12953526455)) (lf 9224371956933029675162) (lf 3227943)) (node (node (lf 100066162565266) (lf 9150548947436481200212) (lf 100066162565266) (lf 100066162565266)) (node (lf 55531042086981) (lf 7674539171474529533974) (lf 55531042086981) (lf 55531042086981)) (lf 1035953273856082082) (lf 3424627)) (node (node (lf 11476967587) (lf 1130525562327777302) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500821782594) (lf 1071961176730484784) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407076245678) (lf 136351656640566)) (node (node (lf 1062944631225090188) (lf 114361558278224) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 941365585509941392) (lf 2056429) (lf 8265060165114212745244)))) (node (node (node (node (lf 106663500726404) (lf 119858310889516) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477613) (lf 1130525565817438282) (lf 4362477613) (lf 4362477613)) (lf 102762974726246480931749908) (lf 3318163)) (node (node (lf 3288604689) (lf 8412634131997808754742) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 7674539165976971395084) (lf 1564735) (lf 1564735)) (lf 15101304989) (lf 3547567)) (node (node (lf 18143888236557) (lf 1130485978969063432) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 7674755344256643710998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 56631493189671) (lf 3408255)) (node (node (lf 1368103) (lf 138001460477984) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1071971073274806334) (lf 121509793849541) (lf 121509793849541)) (lf 2056403) (lf 119860995244116))) (node (node (node (lf 13221666949) (lf 112163608428616) (lf 13221666949) (lf 13221666949)) (node (lf 12416606373) (lf 8559964864919107715080) (lf 12416606373) (lf 12416606373)) (lf 122060220809366) (lf 3211535)) (node (node (lf 12013707411) (lf 8265123235300205346880) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 5682272796012252938260) (lf 1581121) (lf 1581121)) (lf 1008928926708973774) (lf 3227993)) (node (node (lf 2214846491) (lf 1130484879725854732) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 936853181466918944) (lf 57729796874311) (lf 57729796874311)) (lf 7047274597) (lf 136349911810076)) (node (node (lf 3154485291) (lf 1130496976098770982) (lf 3154485291) (lf 3154485291)) (lf 1695823) (lf 974903) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 125358553464916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015777091735) (lf 7674728314962298044424) (lf 105015777091735) (lf 105015777091735)) (lf 1549304248956272724) (lf 3195163)) (node (node (lf 117108525670533) (lf 8043735291414593568844) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 1071961174851436564) (lf 5033730115) (lf 5033730115)) (lf 1153045214564942032) (lf 3359083)) (node (node (lf 999903581552459926) (lf 1130514567077117972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455598217) (lf 1071961175925178404) (lf 114912455598217) (lf 114912455598217)) (lf 136355080093896) (lf 117659287601196)) (node (node (lf 33538393350181) (lf 1130517867088445482) (lf 33538393350181) (lf 33538393350181)) (lf 6510223437) (lf 141303956185273) (lf 7527091322972686172188))) (node (node (node (lf 1216014783430770704) (lf 8264961094718503436332) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 136352328261814) (lf 7010429357724455305228) (lf 136352328261814) (lf 136352328261814)) (lf 6241869909) (lf 3178801)) (node (node (lf 963870386419851410) (lf 9150593983432754987092) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111747289283) (lf 936831191234117654) (lf 117111747289283) (lf 117111747289283)) (lf 13134604255219359170596) (lf 3408249)) (node (node (lf 12013854883) (lf 1130494776270176282) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532354) (lf 936853188446388286) (lf 113263389532354) (lf 113263389532354)) (lf 7047094321) (lf 125357211287616)) (node (node (lf 3288719399) (lf 1130511271360757822) (lf 3288719399) (lf 3288719399)) (lf 5839167571) (lf 1941725) (lf 8265096193911231774748))))) (node (node (node (node (node (lf 548869) (lf 8412697168098940895260) (lf 548869) (lf 548869)) (node (lf 11879702699) (lf 1130531062570352702) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 210014640521278)) (node (node (lf 1695903) (lf 9150539918246993887276) (lf 1695903) (lf 1695903)) (node (lf 3422904347) (lf 8191020978444014092300) (lf 3422904347) (lf 3422904347)) (lf 6510321693) (lf 3359035)) (node (node (lf 6107127827) (lf 8412724223781565628506) (lf 6107127827) (lf 6107127827)) (node (lf 125908377215173) (lf 8191147084731138834454) (lf 125908377215173) (lf 125908377215173)) (lf 130307766132933) (lf 3187075)) (node (node (lf 1351717) (lf 1130511268944838682) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 15973417030) (lf 44535388921925) (lf 44535388921925)) (lf 974947) (lf 119860189937736))) (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (node (lf 105564995961004) (lf 138004683014238) (lf 105564995961004) (lf 105564995961004)) (lf 117112082825364) (lf 3211529)) (node (node (lf 14026940557) (lf 9150548930943806783542) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 8560027917512914272268) (lf 4228309039) (lf 4228309039)) (lf 53332690034775) (lf 3293511)) (node (node (lf 51129505521677) (lf 1130496974085505032) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027664488512367419458) (lf 855768595756744730) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 131407277777063) (lf 1277980)) (node (node (lf 10847144912193109418018) (lf 138003608223776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724033677) (lf 8560226106682844512324) (lf 114912724033677) (lf 114912724033677)) (lf 1126035161941164210) (lf 119861129461846))) (node (node (node (lf 1188989885118226436) (lf 125357748158536) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12349489300) (lf 1044909887320227848) (lf 12349489300) (lf 12349489300)) (lf 6510272597) (lf 3178773)) (node (node (lf 12013756563) (lf 8412670170690432434248) (lf 12013756563) (lf 12013756563)) (node (lf 1441187618913386528) (lf 8191029990041315360788) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1004422578034032798) (lf 3490139)) (node (node (lf 4228112411) (lf 138001058463756) (lf 4228112411) (lf 4228112411)) (node (lf 5436416069) (lf 114354578571296) (lf 5436416069) (lf 5436416069)) (lf 7047258185) (lf 1671244)) (node (node (lf 95669055742114) (lf 137999849930790) (lf 95669055742114) (lf 95669055742114)) (lf 6375989323) (lf 16712130775) (lf 119857237147676))) (node (node (node (lf 774704907479523460) (lf 136353804124246) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100617327796375) (lf 8560226073697495678984) (lf 100617327796375) (lf 100617327796375)) (lf 12765570287955625001034) (lf 3178785)) (node (node (lf 47832446984211) (lf 8412697194487219961932) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161633475) (lf 7674755343157132083220) (lf 14161633475) (lf 14161633475)) (lf 827491) (lf 3375473)) (node (node (lf 10625756967207516225552) (lf 1130494776001740822) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127556839309448) (lf 936849888971980842) (lf 127556839309448) (lf 127556839309448)) (lf 199018181902378) (lf 109963377180726)) (node (node (lf 130303739125925) (lf 138000521019440) (lf 130303739125925) (lf 130303739125925)) (lf 123709085573321) (lf 140754200363192) (lf 8043645193033766928412)))) (node (node (node (node (lf 1161964990027153412) (lf 9150611967044938924060) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11745452199) (lf 138004682801220) (lf 11745452199) (lf 11745452199)) (lf 14698569923) (lf 141303889002688)) (node (node (lf 1140957193) (lf 7379562420672666271798) (lf 1140957193) (lf 1140957193)) (node (lf 1414163271698956314) (lf 828744804203675660) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 105180088500219139439820828) (lf 3506491)) (node (node (lf 86871888846994) (lf 9150612004428334268512) (lf 86871888846994) (lf 86871888846994)) (node (lf 117111747289221) (lf 130854232965142) (lf 117111747289221) (lf 117111747289221)) (lf 1062977070778040516) (lf 3416479)) (node (node (lf 125905692565667) (lf 1130525562596212762) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 130857454469224) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 136352864600136))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (node (lf 105564995944592) (lf 630578716770140168) (lf 105564995944592) (lf 105564995944592)) (lf 6376054855) (lf 3326217)) (node (node (lf 936845489248239752) (lf 9150611981338590085174) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691372703) (lf 936849886958714892) (lf 106115691372703) (lf 106115691372703)) (lf 6376087583) (lf 3342667)) (node (node (lf 121506572181645) (lf 137997836664840) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 936849887898239002) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1108016365787996386) (lf 109961632350236)) (node (node (lf 100067236438178) (lf 1130496975964553252) (lf 100067236438178) (lf 100067236438178)) (node (lf 130305886822541) (lf 130855843004486) (lf 130305886822541) (lf 130305886822541)) (lf 2023543) (lf 136353804124246))) (node (node (node (lf 109960827576452) (lf 119860458373196) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 1044936277747367944) (lf 1499191) (lf 1499191)) (lf 8120967255) (lf 3162391)) (node (node (lf 1243008891726479364) (lf 9150548940839411433544) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115624272048) (lf 8191048004439824875540) (lf 106115624272048) (lf 106115624272048)) (lf 6510338081) (lf 3514795)) (node (node (lf 6375858207) (lf 138004682342412) (lf 6375858207) (lf 6375858207)) (node (lf 4899512329) (lf 130855843004448) (lf 4899512329) (lf 4899512329)) (lf 128108608659657) (lf 1835104)) (node (node (lf 11678343330) (lf 138004682555430) (lf 11678343330) (lf 11678343330)) (lf 16040730831) (lf 16577650871) (lf 136349911810076))) (node (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925142) (lf 5682263784414951669772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610245001371) (lf 3178789)) (node (node (lf 1252047979033116695) (lf 9150611993433217990732) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 46734412161093) (lf 6493947550754970746902) (lf 46734412161093) (lf 46734412161093)) (lf 15369789603) (lf 3482023)) (node (node (lf 2885984291) (lf 137998776188950) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 855785096081817648) (lf 50032947060803) (lf 50032947060803)) (lf 130307430383788) (lf 119858981978166)) (node (node (lf 792728653582860428) (lf 138004682637360) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085524113) (lf 761917) (lf 7822338307344378200092)))) (node (node (node (node (lf 1335443) (lf 112161729380396) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 138004279394374) (lf 16040452263) (lf 16040452263)) (lf 6241820755) (lf 3219847)) (node (node (lf 2214731785) (lf 8486367065097252634678) (lf 2214731785) (lf 2214731785)) (node (lf 4362575917) (lf 8191029985643268849676) (lf 4362575917) (lf 4362575917)) (lf 14832853149) (lf 3408193)) (node (node (lf 119857371898002) (lf 138001460928574) (lf 119857371898002) (lf 119857371898002)) (node (lf 7822338331541218279556) (lf 7453367393773962166294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1062977070777794724) (lf 3539325)) (node (node (lf 125905692565637) (lf 138000118136864) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 936853181466984510) (lf 121510062301387) (lf 121510062301387)) (lf 2023635) (lf 125358016593996))) (node (node (node (lf 11074117765) (lf 119859653066816) (lf 11074117765) (lf 11074117765)) (node (lf 1466515) (lf 666607513789169672) (lf 1466515) (lf 1466515)) (lf 52232641372183) (lf 3260685)) (node (node (lf 1812127763) (lf 8265060184905422045248) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 1044912086343794700) (lf 105565935485086) (lf 105565935485086)) (lf 123710025162959) (lf 3244369)) (node (node (lf 990878240020267148) (lf 1130531058946473992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 999889283538255904) (lf 57729259987013) (lf 57729259987013)) (lf 1108016365787996326) (lf 119857237147676)) (node (node (lf 1035927981531652258) (lf 1130514568150859812) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707854109071898132620) (lf 8121147447) (lf 126458870415456))) (node (node (node (lf 1155085) (lf 136353133035596) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8191210127429340741640) (lf 101717107957927) (lf 101717107957927)) (lf 8120868937) (lf 3293463)) (node (node (lf 117108525670547) (lf 8486529204579442917448) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441873584) (lf 1044916484389994516) (lf 140750441873584) (lf 140750441873584)) (lf 1153045214564942032) (lf 3457381)) (node (node (lf 12819095703) (lf 1130496974890811412) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 7010555471708161441828) (lf 57729796874249) (lf 57729796874249)) (lf 136355080093924) (lf 100067101294636)) (node (node (lf 26941055131661) (lf 1130511270018580522) (lf 26941055131661) (lf 26941055131661)) (lf 1071978771065200842) (lf 141303956300009) (lf 8264916049926136627228))) (node (node (node (lf 385055) (lf 136354877866086) (lf 385055) (lf 385055)) (node (lf 16711622839) (lf 6272559594774731063308) (lf 16711622839) (lf 16711622839)) (lf 9224362949183415074970) (lf 3260711)) (node (node (lf 117658348609682) (lf 8412697198885266473044) (lf 117658348609682) (lf 117658348609682)) (node (lf 112713432342723) (lf 8191048005539336503318) (lf 112713432342723) (lf 112713432342723)) (lf 1876069) (lf 3473779)) (node (node (lf 12013838499) (lf 138004682424342) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 936845484885590064) (lf 120410416455883) (lf 120410416455883)) (lf 16040706222) (lf 109964048269376)) (node (node (lf 1062946280693858444) (lf 138002669437008) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008921229322190992) (lf 2056413) (lf 8412634117704157593628)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681342992) (lf 138004682850378) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 117112149942421) (lf 3350935)) (node (node (lf 5436088337) (lf 8412670160794827784246) (lf 5436088337) (lf 5436088337)) (node (lf 4362592311) (lf 855760899175350284) (lf 4362592311) (lf 4362592311)) (lf 14832804045) (lf 3162439)) (node (node (lf 51129505521691) (lf 1130488177992351752) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670172896167501956) (lf 8560199059796312801302) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 65427854647335) (lf 3441023)) (node (node (lf 1324087980348203042) (lf 16844898336) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 130305886871749) (lf 8560289153779092930622) (lf 130305886871749) (lf 130305886871749)) (lf 2056371) (lf 123159530176596))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (node (lf 12416606357) (lf 693629111553441800) (lf 12416606357) (lf 12416606357)) (lf 1108007568553951382) (lf 3244303)) (node (node (lf 14161191059) (lf 7822338331533634011208) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 675621310113693716) (lf 35738356162593) (lf 35738356162593)) (lf 8265145767599913156766) (lf 3342681)) (node (node (lf 2214846487) (lf 137998104789004) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 999903577189629984) (lf 44535120453641) (lf 44535120453641)) (lf 66527500755045) (lf 1409068)) (node (node (lf 368683) (lf 1130500274633703462) (lf 368683) (lf 368683)) (lf 5436465227) (lf 7986798679) (lf 100066027552796))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802505339063) (lf 8560172030501967134728) (lf 135802505339063) (lf 135802505339063)) (lf 1549304248956256328) (lf 3244315)) (node (node (lf 14295474325) (lf 8265096220299510841420) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 8560172037099036901396) (lf 5033746499) (lf 5033746499)) (lf 140752589668560) (lf 3391851)) (node (node (lf 53330676293661) (lf 1130517865612050452) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595131529) (lf 1071984265669705764) (lf 128106595131529) (lf 128106595131529)) (lf 136355080077512) (lf 123156845821996)) (node (node (lf 26941055082509) (lf 1130525563669954602) (lf 26941055082509) (lf 26941055082509)) (lf 6510223433) (lf 140754200477928) (lf 8043600157037493141532))) (node (node (node (lf 1302673) (lf 7379562415175108132908) (lf 1302673) (lf 1302673)) (node (lf 4228358187) (lf 7231790286609372577804) (lf 4228358187) (lf 4228358187)) (lf 6241869901) (lf 3244337)) (node (node (lf 1269787) (lf 8265123247394833252438) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 999881586956828694) (lf 125907840311491) (lf 125907840311491)) (lf 13134604255219358924836) (lf 3424633)) (node (node (lf 15235080355) (lf 1130496975293464602) (lf 15235080355) (lf 15235080355)) (node (lf 119860593524939) (lf 936856486981271620) (lf 119860593524939) (lf 119860593524939)) (lf 24696914000) (lf 136352327729216)) (node (node (lf 4228259887) (lf 138001460543550) (lf 4228259887) (lf 4228259887)) (lf 6107619411) (lf 140754267504860) (lf 8412670146501176623132))))) (node (node (node (node (node (lf 286739) (lf 9150566931048665137180) (lf 286739) (lf 286739)) (node (lf 11879702695) (lf 130854635348030) (lf 11879702695) (lf 11879702695)) (lf 14698602707) (lf 17249018081)) (node (node (lf 1695919) (lf 8412724198492798189612) (lf 1695919) (lf 1695919)) (node (lf 1414164371881738282) (lf 8559955859918876213260) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6241820749) (lf 3391803)) (node (node (lf 10404368998033204142098) (lf 9150593986731289870426) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 117111478853765) (lf 1071953478404145174) (lf 117111478853765) (lf 117111478853765)) (lf 130307766132901) (lf 3219847)) (node (node (lf 1315075282931302404) (lf 137999044624410) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 51132727140427) (lf 1044949475108126800) (lf 51132727140427) (lf 51132727140427)) (lf 974931) (lf 123158724870216))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 97318457409680) (lf 138004683096168) (lf 97318457409680) (lf 97318457409680)) (lf 990909030104334484) (lf 3227913)) (node (node (lf 11879456905) (lf 9150566945342316298294) (lf 11879456905) (lf 11879456905)) (node (lf 516151) (lf 8560054939110678544396) (lf 516151) (lf 516151)) (lf 6510338139) (lf 3342663)) (node (node (lf 85837127663780156267462668) (lf 1130500272620437512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736546106405347394) (lf 84667093221402) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 135805324288167) (lf 94568469331996)) (node (node (lf 100617059360931) (lf 138004279394336) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301325) (lf 1044946171204288582) (lf 121510062301325) (lf 121510062301325)) (lf 991349) (lf 123159664394326))) (node (node (node (lf 145140366835721) (lf 126457259802696) (lf 145140366835721) (lf 145140366835721)) (node (lf 101167016476820) (lf 882806691161735176) (lf 101167016476820) (lf 101167016476820)) (lf 5839167561) (lf 3195157)) (node (node (lf 14161240211) (lf 9150539933640156676168) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 7010456383720266088468) (lf 106115691389105) (lf 106115691389105)) (lf 1843297) (lf 3178845)) (node (node (lf 6375596059) (lf 1130507969470382092) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 127550328717344) (lf 57729796874309) (lf 57729796874309)) (lf 66527500738633) (lf 1736788)) (node (node (lf 95669055742114) (lf 1130514568285077542) (lf 95669055742114) (lf 95669055742114)) (lf 6375989319) (lf 16712130743) (lf 123155772080156))) (node (node (node (lf 918820095555379332) (lf 123159932829786) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015642742935) (lf 1071971069650927624) (lf 105015642742935) (lf 105015642742935)) (lf 12765570287955625000986) (lf 3211553)) (node (node (lf 1252030385236402194) (lf 9150566957436944203852) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 15235375299) (lf 8560226080294565445652) (lf 15235375299) (lf 15235375299)) (lf 843875) (lf 3408241)) (node (node (lf 10625756967207516209168) (lf 1130496975025029142) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 127557309112456) (lf 8191210146121038413866) (lf 127557309112456) (lf 127557309112456)) (lf 15906676941) (lf 112162400469046)) (node (node (lf 97318390243469) (lf 1130514568956166192) (lf 97318390243469) (lf 97318390243469)) (lf 123709085556937) (lf 2056411) (lf 7527172387765978988572)))) (node (node (node (node (lf 1204357) (lf 9150620974244193681436) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 138002265882694) (lf 12819226795) (lf 12819226795)) (lf 14698569875) (lf 3162371)) (node (node (lf 2214731789) (lf 7822284278442500816950) (lf 2214731789) (lf 2214731789)) (node (lf 532541) (lf 7231799293808627335180) (lf 532541) (lf 532541)) (lf 15101305051) (lf 3522875)) (node (node (lf 981871590655615122) (lf 9150621013826612281444) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840311429) (lf 7674701301061115166742) (lf 125907840311429) (lf 125907840311429)) (lf 1062977070778040484) (lf 3441021)) (node (node (lf 15369281699) (lf 1130531060154433562) (lf 15369281699) (lf 15369281699)) (node (lf 12249052440094493458444) (lf 882809985267433534) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13651122103079349665842) (lf 116561923440716))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (node (lf 450611) (lf 8559919828922833928200) (lf 450611) (lf 450611)) (lf 5839052823) (lf 3178765)) (node (node (lf 1204243) (lf 9150620988537844842550) (lf 1204243) (lf 1204243)) (node (lf 864796144030826654) (lf 8191210129628363997196) (lf 864796144030826654) (lf 864796144030826654)) (lf 105784551419033653416149022) (lf 3375437)) (node (node (lf 86321998758028) (lf 1130514566271811592) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646665) (lf 8560172040397571784730) (lf 1646665) (lf 1646665)) (lf 9076870068535266394278) (lf 112160655638556)) (node (node (lf 126455515504802) (lf 1130500274499485732) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132676) (lf 130857453813830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 991351) (lf 123159932829786))) (node (node (node (lf 13422895236) (lf 123158993305676) (lf 13422895236) (lf 13422895236)) (node (lf 34638307581975) (lf 130854232850440) (lf 34638307581975) (lf 34638307581975)) (lf 8120885321) (lf 3211543)) (node (node (lf 10182981046450943836164) (lf 8265123239698251857992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027620231119024) (lf 855765297221861396) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 53332689952801) (lf 3375461)) (node (node (lf 10671579287) (lf 1130485979774369812) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1044957166320730144) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915977) (lf 1867876)) (node (node (lf 1417261) (lf 1130500274902138922) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 1117028512710705334) (lf 6715389547731715719196))) (node (node (node (lf 253969) (lf 136354475212896) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 666609712812425228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 120410684874907) (lf 3195173)) (node (node (lf 10256777044239291965458) (lf 9150621000632472748108) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55530505183301) (lf 7010456384819777716246) (lf 55530505183301) (lf 55530505183301)) (lf 15504007363) (lf 3359091)) (node (node (lf 2886000675) (lf 1130514567211335702) (lf 2886000675) (lf 2886000675)) (node (lf 6107537483) (lf 936849889374634032) (lf 6107537483) (lf 6107537483)) (lf 16040902862) (lf 123157516910646)) (node (node (lf 1062946280693907620) (lf 16845832262) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1008921229322191048) (lf 208914994659388) (lf 7896125283639350624284)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 16846274630) (lf 16040583343) (lf 16040583343)) (lf 6241820741) (lf 3227907)) (node (node (lf 3288473609) (lf 9150449851752004452406) (lf 3288473609) (lf 3288473609)) (node (lf 4362575901) (lf 7010456379322219577356) (lf 4362575901) (lf 4362575901)) (lf 15101305045) (lf 3473729)) (node (node (lf 1286173) (lf 1130480481410842632) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 7674728322658879438870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3359103)) (node (node (lf 15369281669) (lf 138000520839200) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323595) (lf 130854634963006) (lf 130306155323595) (lf 130306155323595)) (lf 2023603) (lf 136353133035596))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 666607516339306504) (lf 12282388643) (lf 12282388643)) (lf 122609976631447) (lf 3326221)) (node (node (lf 10134659219) (lf 8043735284817523802176) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 8560226075896518934540) (lf 864796144030826654) (lf 864796144030826654)) (lf 123710025162911) (lf 3391829)) (node (node (lf 120956816359564) (lf 138004682309640) (lf 120956816359564) (lf 120956816359564)) (node (lf 40136939708425) (lf 936842186350477344) (lf 40136939708425) (lf 40136939708425)) (lf 1108016365720846502) (lf 123155772080156)) (node (node (lf 1400875) (lf 1130525563267301412) (lf 1400875) (lf 1400875)) (lf 8707854107422429315212) (lf 974951) (lf 136354475212896))) (node (node (node (lf 42334217805837) (lf 119860995244116) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 1071961174046130184) (lf 101717107957911) (lf 101717107957911)) (lf 8120967241) (lf 3326231)) (node (node (lf 14295408787) (lf 9150611991234194735176) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 765693305211404308) (lf 1597507) (lf 1597507)) (lf 123709958095056) (lf 3424615)) (node (node (lf 14966579351) (lf 1130507970007253012) (lf 14966579351) (lf 14966579351)) (node (lf 7047028745) (lf 8560081973902582349860) (lf 7047028745) (lf 7047028745)) (lf 128108541542600) (lf 109962706092076)) (node (node (lf 33538124898341) (lf 138000118366250) (lf 33538124898341) (lf 33538124898341)) (lf 1712209) (lf 141303956299961) (lf 8486276978811053899804))) (node (node (node (lf 647199) (lf 7084369473998944649260) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 6493920523659648335884) (lf 136902151184567) (lf 136902151184567)) (lf 1810525) (lf 3309863)) (node (node (lf 117659959222418) (lf 9150566961834990714964) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111478853827) (lf 792716001010778134) (lf 117111478853827) (lf 117111478853827)) (lf 57731139018789) (lf 3252619)) (node (node (lf 15235063971) (lf 137999044313114) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 8560226095687728234544) (lf 120410282221763) (lf 120410282221763)) (lf 131407076245678) (lf 116561118134336)) (node (node (lf 1433647) (lf 138003608961118) (lf 1433647) (lf 1433647)) (lf 1008921229322158224) (lf 2105581) (lf 9150503880653881835548)))) (node (node (node (node (lf 872488965) (lf 125355869110316) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 1130525566220091472) (lf 106114751783085) (lf 106114751783085)) (lf 121510330671253) (lf 3482023)) (node (node (lf 5436219409) (lf 9150539923744552026166) (lf 5436219409) (lf 5436219409)) (node (lf 4362592303) (lf 76970511826956) (lf 4362592303) (lf 4362592303)) (lf 14832803997) (lf 3211591)) (node (node (lf 15944730714125) (lf 137997836353544) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 8560226081394077073430) (lf 47834058006599) (lf 47834058006599)) (lf 13208400238713586335814) (lf 3473791)) (node (node (lf 1324114368627269666) (lf 138002265882656) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 112713566560397) (lf 1071984267414536254) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 125358553464916))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (node (lf 12013838485) (lf 693629114103578632) (lf 12013838485) (lf 12013838485)) (lf 135254360342678) (lf 3260687)) (node (node (lf 10403111059) (lf 9150503904843137646664) (lf 10403111059) (lf 10403111059)) (node (lf 35738221944865) (lf 6493929535256949604372) (lf 35738221944865) (lf 35738221944865)) (lf 1008928926708973726) (lf 3359067)) (node (node (lf 4228128799) (lf 1130494775330652172) (lf 4228128799) (lf 4228128799)) (node (lf 7047028807) (lf 999906875724562464) (lf 7047028807) (lf 7047028807)) (lf 8121032807) (lf 1490998)) (node (node (lf 3154468899) (lf 138001058676774) (lf 3154468899) (lf 3154468899)) (lf 5436465223) (lf 7986798647) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 936823494653034504) (lf 101717107859607) (lf 101717107859607)) (lf 52233044189259) (lf 3277083)) (node (node (lf 14295408773) (lf 8412670172889455689804) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 909808493555925012) (lf 13624713411) (lf 13624713411)) (lf 140752589652176) (lf 3441003)) (node (node (lf 10625612834976808796176) (lf 138004682407956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107132035209) (lf 936849888703545382) (lf 128107132035209) (lf 128107132035209)) (lf 6644391979) (lf 125355869110316)) (node (node (lf 97318390292645) (lf 1130531061228175402) (lf 97318390292645) (lf 97318390292645)) (lf 101553310987325458780586000) (lf 1153058410315186360) (lf 9150404801462079504412))) (node (node (node (lf 1433745) (lf 7822284272944942678060) (lf 1433745) (lf 1433745)) (node (lf 4093992987) (lf 666609715362562060) (lf 4093992987) (lf 4093992987)) (lf 6241869853) (lf 3260721)) (node (node (lf 1946378259) (lf 9150593984532266614870) (lf 1946378259) (lf 1946378259)) (node (lf 125908377182403) (lf 1044917583901622294) (lf 125908377182403) (lf 125908377182403)) (lf 128108474425541) (lf 3449251)) (node (node (lf 12013887651) (lf 1130500273828397082) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 1044942878038360132) (lf 119860459299010) (lf 119860459299010)) (lf 24696913968) (lf 112163608428616)) (node (node (lf 3154468903) (lf 1130514569895690302) (lf 3154468903) (lf 3154468903)) (lf 14430150867) (lf 7986733119) (lf 9150539909450900865052))))))
set_option maxRecDepth 524288 in
private def p24690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31cc03d4c898dee194263fc65118f31bdc31e4c738c7e2fcc07346818c361a02638c143028e25ca635c005064d3186382864c98b7008c04a8c578082311603d8c399872188a621c43501dd309610982590359197e371865e93f317c403e8c2481ff17cc63080ff0642084c4fc81ef02f207324fcc3210cf627e2610c2bb02bd19ee163825905610c8662283208c2b093415d8bf8864303fc4dc89cd02d6185463f8c61064227b410481e113c207fc610867b057209340ce86730dee18f404483bb00f519ee630861503c227840ff8159144a30cc03d863d0c3219cc61f824d0cf5308630a89a918fe025462b467b98b60ac2190c0ff137227340b58c61039e17cc10c81ef06420acc04d89a88643083c63f83bb186602240ac8a24856707ec03d8c3b0c7a0aec30c82b10ce609340ce40ff8c2a31840e781e303ce27844f681f901fe04e40ac8a25135230cc04d807b0c7a18643398c21139a30ec61f82bb049a0ac207fc61518c2079c2f880ff04260ae415a825905a903fe4d4861518c2079c4f68c71126e025c0f189e1139a05bc190811718ea264401a8c7f00ce07e40e78c4305660ac415d821d186e19ec5118611074a0e643078a0d143a009416d80ff001930861098171184206b2327c14301cd0c864d4832118e224da190c61518c2078c4f0864f042627340b781e713da07e415982b105760c82159c61518c2079c4f681e313c205bc0fc824d18d60aca638c615006a31fc0244bf9843a2fe40ce46598e0a19c2327c61518c2079c4f681e313c200d463f85f1056a0b546388049126d18564a68c61190e26a404782090cb2278463c8c8902b205540a88a2512ea264408d80b51866310c639807b03fe27340d6824d01ce193432786110c2a199432d8161094e041a644cc61190e08246444c7998c2321c1048c791913316c15a4c79929a31844d4801518de264408d865913c217cc0f98171139a07fc00c808f1886179c042815902aa0e045128975143a30cc05a846318f119664a68c61190e26a40478c430412073c2f381df039a26e400a8019005231bc4c8811b00b218bc308865919120ad4042815902aa0e045128975143a02d423181069913318462d8c878be632160f881f5041e320263fcc610be601f403f82b5044231fc0f88c8383ea32060b981cc98ff318403e807f056a08844f682bb1862073c2f880a5144626a416a8c4304b227340fd8c3688830e0c2f3839f0732285c5068a23077e0b641988c7b144a0f3c26084c5098e10ac2204c7d8e0a1a7263dc3bf028e01ec31c863d0c22186435986a107be12941924c79820e01ec32d87070c7531ce05a8c72984f17c46134c77856a022415d83bb02be01ec61c866498eb179c0884c718136310c0fc8c7102b205540a88a2512ea264461980b500f631ce31c863b0c7a184430a86190cca196c3288161020e12940744c7183f20ae415a8259057627340b7832098df054461143218136310c0af86650cd2184430c86390ce2189c03d819f008e0c8450b4c6b833a19c43088623012e310c6358c6d80020102635c0e7033a31a63298c678dc619d2632c0e70082318e32687050c45318639e8c47037a278262fc15f019a199c383864698bb1c643774c5b858e27e262cc39906f9315e49b8c5580560122629c71b18a31c3436e4c4f84b603ca626c2090146089a625c67700f6186c3204c498bce30f2623c20f039131164d48c438272179c09d813d132230f44ba4c4180ea30fe0b7819c85670acc4ba4c3d817e045261dc21d00f619ec61cc7050c7130de04f821d0cf6184431c807b077e285a61ac03300c930ce1e38a16986301f4617c07f057130b61098c2b82e206b2614c2130dd705c40d7461f8c3e1baa613c07f014e309616a82b4809700c40254c238bce04525e1c5af1785308612c89f88567096c4fc42b18566020c1584c1f860205f624e842082f705ec0be85a4983b153c2ee46938d260b0a310c6f90c421c5c60dc5af0c0930661188244982f171c13a85e084ef171c30482770bc130565f6801a982716ec3024c1187fe127c06e84228d071c643414c0f892617f2379c6f30b1d1a3636286cd0d191afe38c86be89e7005400b84f2981b08340e34c0b893a159c18583ae9813181c2ee4c078c0215f41fcc7170e321b921f7c3ef01020fe2602c50d0bf61082601c00f002e0c52600c20f038d2ffe053804897fb181c2f24bfb86a2299419f8a5e97f319c4382867a97ef01f404084c086a30d4419c8a6097eb1a8c5f9c6e30ca52fc62d484fd17df17bc36986ff0e1d2fb60ba81770b492fae1e78380882302f42084be989320ed25f3c5930b3e10f2571cac5085e2b8a5f2c6090bc92f8e2e185e297c302dc0704bdf89320ee25eec55d0aae170c2f085f10b492f6e1ae804c88830c941ef869d0e0a1aca21dc4410b2a10ea5ecc5f10bea137a5ebc92f08c624ca25fc2df17ad12ee25f808509750d6e1e584c0809702a41ad804a97af0e4c1e4837897ab17bc160870b0e1a1a525e9c197031e006a5e8c56b0b362f3e25085fc979b1c6438441c582f207125e5c5a70ba613ec5e4c6fb0da31c343684bc78ad62f1624c85fc9787174c30186f917831c6438b4bbf818e043a5dec59f0b2a14cc296821503592eee201840500352ee610d8580976f08bc14e828f050d2ed60bc820d0369) (q (ReplayFast.packedGroup 6 0x19946938c2104820b424c9c08d0732039467881510272016431986310dee1c1c328863b01da01ec21a820113f90e660a98085010615d451240e599e20e640a981510272021404185e7049a264c4e58a03134a346c04a89dd040226cc4db802302da316c02086230e0a1a743078d4b14360e04509801905ae0b7c0da800d1416145c07283370651352e1e18a129327264c6a3c399010a020c2ba89cc9947007c010893f0252254a4c9c0850106264c4cec5751865264e0a8899d0d3a1c1431189930046328c6a3899a9947264c011899d0d3a1c143118d1b194626546a3c0950081328e4ce86a10dee18f409c80850106080403d89ad812a351a4c9c99d0d421bdc31e824d02a204e44d989ad1362264c100809500f526b668d89b3135926764ce8d1b049a054409c80850106179c0d680150032044c1c08117133e27fc4ec8095040201ec31c87050cca0a8c0af49b3810630aa4cec24d19e2020c4ce8ca30a2e327461589b29947021404181b50af205c44dc499d9a3633c40a88139010a020c6a585791a36145c64e89fd133a328c4eb4d4b941226a44f08ca38402316a414c5250af10e66678803f10520e64634c0951976265a1ccc3990272352c632c203000f32443658677033a001c0018c6490530e640a981390106352c1018c69105232443658677187e067465189dc992318ac32a8c9098d3352c10183990272020c04a808d127a04a40f08951132a02c461f8c6901cd20a66a58203073204e4042808310521b8c31f86750346145c03d8579186520a61cc88291a9a353a63ccc790345353e04280831a8d20a61cc8c4902a216742c8819b04e2179c4144d4b873205440a981390bce33b44cd8a03012a010431186270e0a1bdc326866901ce03b405784a91a95353633586530272179c07380ed015e12946a5c113022e05826a4c1e7044d351e2ba89a887330e646784d0980fa020c1154cf1810634221ccc1510106179c1278ced1336025402086230c4a1c1438386390c9a18c41cc81fb03fe278c4e98cf103c207340e78947002a016408b8112873305440a98a0302720e644ab80b101d210d44fe439982a2266c04a8153140604e404285e70172044c08b807b078a0f041e3839913fd35164f1824f12d1308609c807d010617cc0f989931842088a679c20919e5320605b8244935f26bc64089ce9a8735044c84d3182e634c26a0c28313c134fe05b8c4e9a7b1a4435341e183c2072269dc3bb139a34e6105857498b3316403d4d378042025408c80430c8e033269ac13918ea32e2699c28313c534c60ef81ca9a5f33240af4c2582e23092696ccc70c6534ae05a80e69a53054410482b49a1b343403d4d038b4e340a693c5f50bce081c111807d01460444692cc23017204da691c20503991a1e38686869a43025409e815f01ce347e64486688c6f1a4431b4cad8146079c6564d1d830a092268dc179041a0732684cc491a11346610381ac9a2f174c2f786fb0e1a1c2a68ac33d1a2701ec61ccc3900853446007802b1a1f04dc0894d0d8dc618fa685c07d191d34260428d078aea25d2682c2071855340e2d785d2984f167461346c183ce04da349c70d0d811a1667586850e321a4a37ec6ff0df934064c18c4912d533fe62489808d6f1c3435b4cfd814e323a67dc1cd13a533e6163898099ef328467ac5170add33ce0a882b899e3072c0e480150106308a677c53d179531260a78c488253179c0944ced8bce007c010894712ae04a605c8129022533ae11782a7051133a610b8cd3879a15d2323c6470e0e1892256c4ad01fd309e66c824497af01f4613481b805e335a40ccbd7123912b66238ce90b22167410b82b919a620641378c4919c60ad415d85e7103615d41dd83d1079a0f4c2568c3b013e287c50c8463131512b608184ad1319206610b8ce90572334c133881919cf0f4c2ba48198bce206c2c8859b0886339c40c4ce999a6179c2c8859b02aa056422189f7103612ac40c4ce7895627da672c3cd0111338e0fc81fb1375324e4ee89d71926310e0a58c4299c30b740064cdf878e271266ec15504b60ae266dc2170ae9336605c8c6e986b01f461a4cd7809202042ba4c4f82aa313a669c0ff042e334c66ac0850ae9334e07f821719a60ae265cccb912c204ec4b14cd384e60ad2668c43f09890ace10781c9039a073c0b482b28733179c1be83990706333e00f805a999b31e461f4ccb8dee19ca664c669198f1bdc3134cc581420122661c07b18fe03ba660c5e7085610d426289ca997f1c643424cbd810a0ae21ccc5e706fa25241cc8a109977026c04b891e997304f40a18976996f00840204cb58e0e18c25e6c24d187d1bbe2c785ef179a1bba302ccb30c09306e2d38c1b196717bc5e6871699632f043674caf89f631762c78c5d0d9d32b601a806498f331e43394c6b8276046c03d805b18b318e4382862e8c3b0f2462c461b8d4e01ec30e86428c2319c433b86110c36188c3528c6a995718f403d461980f618e431e86110c32188c3508c6b98d60112654c07b064e18f4653c6f70d4132960f181c8994705a40e64ca182de067a64fc2dd065931662f38c58993b0b7421a832c993700540e64c99833a30fc0b489cf192f083c0e64c958ca2039a649c0af016a31bc4be4c91808200040734c8f805a0122646c3c90111322e63f807a98e7) (ReplayFast.packedGroup 6 0x355c6acc3d10ae9355e4ff82171aad27e64fc83cd1a9e336c4e949f9803a17d42f385f31ab20f441be8d530702274c16f821719ba0ee404480a313f135664ec89ff041e355e66e89f098d7118c1418c6b13ae354c5074d55814a07d26a9c211039a00642f383d10701352628b81e298d70a0c08183c708c6179c6a483d7079a353c4ec89951a760df404a801f070631ac6a8c1f70ae9353e1e68d4d842215d26a4c3c708c600742fa85e70be626d41e8837d07020e0c00c82d705be0ee402a8d4918f634ec6a5c211039931ee04c833d18f535260fb81fd0112073405189ce936b267c4ec8a19012a346c10881cd067a271c0b98203136a30e603d80231871351e512843512e935164a6861d1445264e5018a01128e118c4c94d3b93ba25044ed84630c3a2762321c64300f534ae4b9846312dd349e68d8d0793ae0a0c4fe4cfb99162822678c283132a04644aa4ccf8046010a64ac43512dd322e10089e098d3009419b804298cf09340d64c6593c2312e07f8283141131165fa832a8c330d0c30c4c3585fa144a01fc4351985007600e8085010615d407f8d1b007e350c5044c218dee32524e1ca17078628724d6c63900f5264e30e89fe92a7282c0fe89d2803b02140418575003925464be816f03c5224e1e38986854b0f1c4fe401d803a0554152866d939a080c50442a587e200740aa82a50272020c5048a25186601ec31c87050cda224c4f081cd039205a40b981cf1372008c0c34893807e19fe141899087e302544d441e39896067a00ec01d03c50a9600e815703c702140418d06803b00746a741a198ce30fa0adc5e7054e224a00ec01d010a020c072c57501fd00760728095007e04e400e815b073206844c189e3016a34ac690864d022e046c38283f1128e188c0218cad004626c20d0c15b0272007404a8c6482b7007401f80e5012a020c4bd89c1016a0684690815b127d007601f80e5012a020c00e897b1382068449f82a502b7045c08c8953186a078c0ad8953137e17cc12081ee8cfb0214313c0830ae9078e0e781e103c626f44d581fd063f008c10e8041198e19f2152c1a1127e00fc4bd80e5012a04e4041815f0cd60a9414186e3137619fc0e481e1039e08744de41a1807e25ec07280950272020c08d815f0cd60a0c37189bb0c6a07240e7801f00b1056e04181e1050626ea00ec03f012a04e404185f50be2093c4c180b5003a045c099895102be0b4c334866b03c21bdc37189d30c4e194431f81ff01d201ec0ad8043063e27f20adc07d0106008c6a489b0803b093c4c9809501c604e403e83f1135a28040ad801d003e008c0128947136227ec0328067195a073c1cf8d4513fe07ec1de8c3a81cb0254071813900fa0aec072824d05620684127895107e2264c4d68a0102b6007400f8023004a251c4d889fb00ce32b41cf8d4513fe07ec1de89b3988a011a0adc03f130602d4071815b012a04e42fa85e70be2010c31187050c9a03a421584df097526b61f8803f130602d4071815b012a04e404285e7135a010c31187050c1e193400680e905ae10ac1c084bb13fe131c4d949ad80fa007400f8025128e26b44fd49b3807e260c04a81390086188c31387050dee183c334800d02c20b6c4d989fa9327020c0b4816f19f50fc6197835314020fc41a689fa87e300fc4c180b5012a04e4042807d132603a432687050c5e19944d98161098e0fc41c183a5199e251a4d9c07d0232046c4ab8947006626b61d2806692a300fc12682b1049e260c05a80950272045c4a881610cd21bdc32880e9132710bc4fe49518bea00fc099824d0562093c4c180b501c6056c09c85e7098e12ec21580e90c9a1c143118951065e131c042807d09a628041a683f1074a27ea4a8c095008d068615d80e5049a0ac415189c081cb0aec04a803f027203940d0897b1a56193432987050dc6188c31f895100f6264c4d5899d804601024c9c09500fa010400e801f127e32b403289bd03c6338a4a8ccdf139605644e082bd1a7626f20d0c03f027201f40418399034208ac4bf41a182720e640d080951a56193438286231a12250c32ec01f00810e6604a81fb000d0a7e28b85788377278469889b881cb03942fa803f0266068609c81bb1a56193438286230ca61b8c33a8095027202140418007008207ec0ff8003004626bc0d081e10a2e15e44f041bb812a00fc09c8083000e07ec0ff897f03c225f2072c5f5007e04cc08b8095027202142f3897b016a34ac32686530ca21c1437186f70c4618fc32e810701ca271c1be861d073e27144e489c3067a009402140e58272118c4e5815913820a7c1b8807a807f351c04280830732267401f8d1b010a020c2ba89e0807f26b40728cf102a204e401f800119da039c1008c8a807f26b41cc80e519e2054409c80850106179c01f8113002a005c057838101ce194c371863f0d4601ec10081af13fe145c64e89fc807f00fc0dd8c6902a206ec505811707320394678813900f618e431e89510e0a1bdc4c986650ca2075407689b3132d282e10081f913c506ee08b839902a204e40428083037626b44a8807b040215d4504495181ca33c409c86390c7a1c1437b86650ca2039c07680b112a226ce254816092a324f40948950935b021404189ac8377045c68d8151027217d42f88055011a04dc4c981cf0376076403d86390e0a))) (q (ReplayFast.packedGroup 6 0x80c03d863b0c7a1c1c37b865b0d42250c64e832d12e235de2158d788c6f363c31b8d771af9363e6c883bb077e363a6c8c6371b2234e433685e7003a13142158d39028a01ec31e86f70d42285c6c9c33d0d4d364631b83d30cda0f4c0ddc283028a06ec03d49498782284a31bc9490c6e363e69c8a169b1301ec31c87050c46011400181e2929318dc4fe86370206285c0a283bb010e0f4450789c5040601ec31c863b0e0a1c1c31786ab1b120dcc002828313ae07840e48949039e01726c4c3891292078414189d68c6f18dc69c86310c6e34e433683bf028a01ec69c8d2b850606ea353c32505ae0b746bd8a1c8c6f18dc50189c1028e18c404383bf02060f444ff82dd0d4e24fe4a18c7a8d4f1a7c35087070dee1aac31e837300f60e240ff894703c2274a31bc3bf028a18dc336807b0c761c1c32d86a70856351c081801d1af11a9e31e86f70d4218e43828623067a0efc6c54637828a021c1df801d0c6e10ac6c4807b0402080c4e589bb086a07344b2801501e918de1e88145010e0cf41df8d8f00f6080410189b513760b740f081c9064a24fc0e786a7071218dc6954d8f8c7a1bdc3508a0d064936261e88087077e18f437b86a1141a250c6354d7981ea33c60a28087002a02bc05b81cd19e2041a506c14505ba0a0c4da4103803a040c5068d790116025404b80991336265c10489a31aff0f2c0444d799af228343188cdb1afd361e66d863097b3179c5ec84c09aff35fc50689fc98ff01ec63f80e89aff283431883411af235fc6c38d511b120f0c08185e7003a130450680fd0bea17cc2ba8217042228044f189ff13a618741be894703e204cc4cd83e7023607543e94d898682040c2f3801d1af213142158d891b1b01ec31c863d0e0a1bdc31186a11b170c9400280449b13283409d8575042e266a6c3cd79141a361c6b586309b0f179c081801d1af213142158a0d0c62361619e83bf0aea07dc10b821113a627040b78d83064a0b5c16e8d7b13fd360e35286cb0cee33d40cf4cb981fa04ec65c899b1b03099c15c4d7f9af228346becd390c6135ee2f383809af328340818d7787a618c2506ca0d012a023404b8997050624f26bac207011124f64ca81e11279252e4a581e113b528361418a0c9ae7179c1c082df06fa17cc1038a090112028c5ef4d719a72270a6b7ccc902c935b610385749abf0f4c50b4d55810e089a6a2c3d31ad51b7636e870d1a5b1c6c3004ca587960f4c5114a0d828a040c2f38ca5079e0df41c0838300320b7c6aa8d5d1aa6072c0e78a17077e28346a28c69004a34b402e4d5d8bce0f3c1c082df003a13041be829b01fa17d42f889d713aa0efc19b89e113b618746ac83e7128204cc105899505a6046c4e782bd0fc135562f383cf07020b7c14d8d5d1a36354c3368d549abb179c1e7838105ae275c6ae86a10dee18f403d81f71ab2322a6aec01d0bce13142158d5c994b040c6af8a1d1386278468d829b0cda051403d86390c7a1c1437b86230d42285c4dcc2dd068200742f38325008a10ac00f8023098a25344dc8087194906ee31e86f70ce6278468d89cd053619b400e81bb040a05ac0e6819d002a093412780f312e9357e1e98d5f1ad708542ba4d5f9ab635946b48d5e800f093c0034d699ace283c4eb83bd1a9e28426b3c3c3077e27646a78a189acb07f410189bc9abf0f4c0a2807b0c7a1bdc35086731abe275c6b08d6384220a7a6b0c9c513ae08440e68169033d357e2f3801d07a6131421589b505ba35761a08324936b27646a789b49ab70f4c69c4441849e330a0f0c20503c1040e08184411449355e09d89a49a7702041154441820611043184ce1849a0ae2220c283088128261e480ab0111110608184410c6303fc504444199c2110404381f71a7608146ab8097013218c430e89e89aaf040c2f38ce107020b7c61981471aab01ec31c87050c4631a650b8c69141934ee08189e0888333840818d3b0882346c4f04d3b803a022c04b808d013234ec04483c913d207844a5444182060a6c3368ce11866051c03d86390e0a18bc2204d2b803e0172220c01d0bce27840e481cd039e00640b9837f13720e0c220802300ba2532670c4630206287266ec0970786186263dc3bd05ba31ae19e8326936f30fc4a18610932701ec31e86f70d420c9c4a1c5170ae118c604b808d12850a9604b83c70a3218620dfccf503c504162f981c9039a02240b98d548207040c0808105037e0a944c982170c62280a4c9c973003a18c450182b9056a093415d8d2113490a96080810318d626dc1eb8cdd03ee082c10b82111326274c15289e3011a007c0ea8c5900b126de63585f50bce17cc4db83d106fa0e041c182d705be0ee402a8cdd03ee085c4c98c7b13f933766ac89b693f3074425649b798d6118c0df81050202007469589ff042e0ae415a824d057634844cf41bf820a040c0df86311406085c66e89f68c630a0c4ee8d1b0422354c0e689cb143605a40b98203136e008c3188cd3143d18c604c83bd00f618ec383861319c2284a0dfcc6b037e27f410b8d5a837f31ac23181050202040c2f383c713f2355c1eb83cd19d2264c4ff808d003e0df41c0838305ae016c31986310dee1c1c30b863b001a06fc03d4d5788c631ac2fa85e70be6355c1e8837d07020e0c16b82df077201546ad81f7042e31ec4c94d5b88c6) (q (ReplayFast.packedGroup 6 0x7447e89e1020a01fc08181bb144601ec31e86f70d4218ec38386ab0c721c1431183210bce1a9c6348a25097e0a9450e8a2705ba0d644d548fd853e26bc3368321010e278449f81c8853f06ec4d780e511fa27444d98a0b05060a7c4e049b3837626bc47e89d11a9a275a4d7c1450276266a47ec8fd12920394505807b135e0a0c4e049af8c7a1bdc33983cd19ed25260dd8283140123f608185e712920f346a78d5113a6051403d88fd0c760cbc19b870713aa1aac25f8a0d0aea26d403f89ab86e60e0c1f94949864206ec4e489db1402080c10881c9028a24fe0e789aa864303944f68321053606ec07289e9079a361a190c0e513da03940dd89e91a9e0c844e741bb83760eec1df8a1719b60efc1de8a17129227f45078d53050635720ddc93f0376285a4d5c2a1187524fe0dd801d127e085c15c89ab04b227ba4d5c0e513ca336c00e8217057209341e989c5142607ec0a382b300f633344eb493f8376349c0dd8d2b037624fc4d589af138235340fd829f13a526be0dd893f03fa0a0c0dd89ab0ade145c03d863d0dee19cc6b049ab810e0f4c6bc89c513fa080c03d863d0dee19cc4a189c51942358249fc0e513c90a7e0b781be83770a7c07f829f0c620a7c0dd8d1b1a8106ee14f81bb0cda24fc6be807a927f19b419e801d0bce18e431e87050dee188c35086731b2610ac262842b003a27346a380450006067412680f8853f06ec66d81bb1ad600742f3829f028a35e4262842b1b090a7e19e80e5053e282c4d946378c46011a190c0e51a650a7e0728321053e35940fd89c0853f06ec19e807b11fa354c108829f0c6d23f64dd8cf51b110c8607289e3139e354c1088a10837706ec68d8c650376021c00e83d3064235e46c08c7086430f441e981bb1a36021c19e801d06420ae4126825904ce23f40e0833d00f618f437b86a10ca2363c4fb869d192923f64ee89d912ce0b7464984350cae19ee69e832486430f4404380e513e20f440dd8d1b010e03944e989cf03fa23f20ddc1bb1afa06ec1908c4b0cf50c86190866c8cf717cc072808707ae06ec4f081c9039a05cc0fa801900f618e431e87050dee188c350867b07aa26e450e467b8bce0dfc1cf8c688377021c19e80e5003a0f4c0dd8075028e35e44e589eb056a0ae415d824d0cf626dc4ee467b810e07340e48169039e2fe20ddc3d3010e039400e867b057209340dd89cb13d607ec03d8ccd141106ee07281bb036e24fc4b4cce303fe26f249fc1bb003a021c33d82b9049a0f4403d863d0dee19cc34e8c3f138d1a7603d863d0dee1a8449f41bb810e19ec1e8833d01ca06ec0e6801502e628244b481fb138e26ac01180450c461c1434e893e92d3021c072801d13ce26bc16e8023008a188c382869d064a10ac21a80f512d12826043833d003a0ad415d81bb0392073c03d863d0dee19cc61d801d010e0ae41268c99137906ee4e789bb03f606ea33dc3d1010e0cf40728a090cf607340b98a111382278c4d881fb187128460728d6511f928261e8808701ca27c650588fd93e201ea33dc08701ca273c4e989bb03fa06ee4a18d8881cb00740dd820701ca0eec63c867b0776081c1e183c711fa28246b848fd8bce287c50c8d73098119ee1dd85e7077e0ef44a484c11ae6283a072c1bb040e007447e80e50cf606ec1038a1118f315d450b4a11942e27461e68a1081cb274407289d10376007410382b904ce093433d8d1b01fe0f3465c89db12e202d421a81c1198527460dd82071a3627442ba8c7899730f4c1e68a1e93a319ec0dd8d1b18f20f34500828313b519ee0dd8207003a19ec47ec145197119ee47e81bb040e0a6c33d89d091fb06ec68d88fd18f333ec68348fd8cf635b40dd467b837631e433d88fd13dd365668f816491fb31e447e80fe9b1f0c9400482dd01de25ba47ecc79037619ec1e989f718f206ec00e82070572099c1e9829b1972346c08188fd1b1e070403d4d8f87a231e40dd801d040e0ae4133829b197218f437b86511b1e25bc05a8d91886a03a26c7c63d0dee1a840dd8207127d23f62cd859108860f5c2f885f509b6179c4ca8967099e10d447e4d2b828a27f263ccc791a5635f60a286309a5731e431881bb1a3631e467d8d2a9a0f34ac3184c798376346c1e98d7918f2341a6bcc145028e280a63cc3d10376346c63c807b1aaf070415489d298f306ec10389f1928618de31e86f70d4231ec6358a0d13fd06ee0dd86370776039231bc6370376039610480e493a315d431849bf8b4e2f0a4ccc01d04120ad416389988c6f18dc07f81ba8c6f00740dd8209056a0b1c1e6863713e9251663c807a8c6f06ec1e989450412007415a82c70c6e27ba4a2c1471aad18de0dd8209003a0ad41638637137d1a7e0ff8c3e8c6f06ec1e88209003a0ad4163863703fe250c4f882dd18f6082400e82b5058e040c34f87070d560dcc1c489d103c2251231bc01d04120ae4126807b0c7a1bdc35086730c6e31ac00581a48c6f08244a141bb837618dc6be4d4389161bba31bc637037628041e68630837718dc0dd83bb1a72007407e89c3144628241028d42837706ec31b8ca5028a34e4336807b0c7a1bdc35086a78bce0074262842b142e0d0435341bb828a06ec69c866d1a5506ee6bc866d037534ae695807a9af3021c0a28637020600741e883cd1432287c4e48a1105ba) (ReplayFast.packedGroup 6 0x9c401f85f106e2186222fc03f0342251c1548d6508be328c4e58cdf18ad117e01f81030342251c62482a90aea08446b280070ade253c0b785171a9232841e2867712e61b2c1278c90800f001c4b341bf88c2117c37741a1820635ac08181a118921a9c01f82a91aca15d410881bf138e253e003896e8d4f039400e85e70b22166c66881048553025404b8996837f0b741e18d650bce007408a80af189201ec31c863b0c7a1c1438386f70c46184c3288673037e0aa44b28cc101d10aa62f3801d022a02e40578c4902de0034010894f049e30fa0dfc5e7003a045405c8cb712a9068608180e5131235ac16e83c3007e03944bf81fd12f615d4108897d02de06842f3801d098a10ac1a08d8306490686072897b0aea08444be816f078607f404b8105037d040e01f80e5003a179c04383bb079a0f4c47e81050342045400a80b9039a1a74081895900f618e43828623196d040e01f80870bce00740d08115002a073434e80b901ca0f4c08283cd055206bc28b852502051a765058953139d040e0818a21143233744f442a98bce007401f81a1022a02e407283d3020a0f3447e83bb1aca01ec31c87050c461a741548cb712b51a7647e8cb712b90aa61dd803f1aca03941e98105079a23f4043869c834303941e98105079a23f41dd808712fe26244c5898703fa1a7201fc03f0c6200fc00e82a90342081c49e81ba834325b401f866d055200742f389471892045449e80af040a25d44f089cd0292093c35381a10ca50fc607281050bce007408a80af189228943538c330ca61b8c31f83f100f525b615485e7003a25b4262803f0b22166c0dd8c49087d25b601f82a901ca00742f3896d0702005c611899092db00fc33689c30376179c00e8115015e3124072810512ea351c4e6824f07e2330a49ec5f50bce24f2154c2a9007e06ec62485e7003a045400a80af18ea045c68c824d0102021c11582bb12ea34844d4494b92ce34844ca42a9855232940728105007e19b400e85e70376312408a80af07e21faa154c3bb007e039400e85e701320aa46af81051296346c64589471892045400a80af12da01ec68c863d049a30824a5c0e50552357c082803f0cda02641dd801d0bce251c6248115015e27144b6824f18e5251e07289868553021c01f801d0bce06ec6248115002a02e40e68c8b106a06bc28b82a9079e24fc081c33d01320eec081895b0042344a154c03f055206ea41ac0870bce007408a8015039a02bc6248835127f05244ba4835991602643f5c3bb00f618f437b86510d4f27344ba83d5849e039a154c0870bce007408a8015039a322c00b833d01320f5c1dd80e5020a0f541bf8383144a01ec31c87050d660f7c26789a8854b10cc21886ee837703944c8403f81ca00742fa85e704160c8447e803f1306280463a811501721fac0728d01130633b41dd83d107a627fc50189fd05ba1a9a01fc20b0aea0c8447e80e5003a179c1dd83d3020a06ec01f898b1972312408a8971015e10d4154893e837703941e9810507760c8447e820b003a179c0dd89870402312408a807b12da02bc31e86f70ca2039c41a824f138900fe07283d3020a0f441dd832111fa082c00e85e7007e0a944c48a1b0402312408a896f015e10d449fc2a7198500fe01f8d1b01ca0f4c08283bb064223f4105801d0bce24fc6248115002a02bc0d7851718f6040c35182010dc627744b386531b2124fe01f8d1b01ca0f4c08283bb064223f4105897d04021a7201fc0e507a604141e883bb064223f400e85e7127e271c4c48a1b040600fa49fc0e507a604141dd820b003a179c49f8115002a07344a382011293080c4dd4947864223f4105869c927f03941e9810507760c8447e820b12f6080c34e493d98ea045405c87eb8fd6022247ec0950132268a41ac0e5003a179c4c38c49022a25b400a80af01ce093468c403f989204544b780af049e00fa3f5c0a3026d1a9e19e84350c83010c192861d98fa188a190c3cd1a7106ee072801d0bce261c0dd89d6854b039400e85e7131227640ddcc9b022904160a4814d12e631244c641038c3631ea072c0e5012a025c4cb810301ca02544cc4103820618c414180e5012e02544cb80e5011a025449e410382060f3469c80e5012e007404c8d330209040e0728099011a025c4f48a010506252a072c0e501fe03940dd83bb19b5039607282a513f9039619080e503760eec08180fd003a17d42f383c3078e0a0c50189ff0982266c30e837d07ce04cc4a3834102361faa190c94901c90a9614180e482b70a840ad40e581ca040c15289ed0bce17c431882d313520af441a42a583760a7c4e989d7078e359c6ae89dc853f0eec6a6410593d2273c108810483770a7c07f829f042e06ec00e82b906420a940fc864119a609344e482671ad625c44e88cb9016a050c01f464186420a940fc801d053e085c15c824d037630fc33b86cb0c8201ec0a38cb90ae90a9619081bb053e085c674801d0572093415a82bb13b6346c62381cd1392073c0b481fb17f10a7e152863105060a7a30cc2a105a6056a14fc29f1a362784152c1bb135e0c84072829f1a36254c10a82a5050628041e685790a2e14944fe861914090a9610a8d1b13b60f342bc85170a4a275c30c89de853f0a9414f8a16854b0a7c625829f0c620a7c4e680e503760a7c51189af0cda)))) (q (q (ReplayFast.packedGroup 6 0x17c41698d65028a192c6628653800e247c65d82bd1875192e00385f50bce17c4493899713d602842318089079a136c4f484cf054222ea014c67d0052185614189d887e3150460342b38b3216441af82b2805317c400e82d300520f346b285e707e2130426386150506192a326c3e70099192e00381bb124918562fa8133050605142f389cf1282265408d8091057a17fe0b187e50cd60dc468644618c7e01ea1f8c5f1003a0b4c08281bb0bea04cc14185e7139e25044ca89dd02360af423187e4856714cc2b74029803a17d42f385f105a600a40f0c2830be217d426d85e7139e26544ee89db057a118c26788ba820b001c141892480530f4c26f84c0803b0074014867d132101760178bfe805300740428d390c6200740428d39010600fc14189e100ba073200ec01d040a0734014805d007d040e0558d7e80bb029c02e4029803a040c0408205039a001c014805d1255040e10285748053040c190801d040a07240e781e11a6206dc6b480291a720204102805d039900a60038029125d017600880488053001c49189311242245c10180290712024c62c805c803b00740818d7d1321040e08189831ab60412081cd5b1af1007600e8631003a19fc4f0801d8b3a164400e82710206260c4c4897d12f62584127855f1226179c2c8859b1ab6261c221898d086a22840dfc5ff04fa0a040df4103803a040c2c885e70b36356c221828313fe27f4501896b086a118c43041038b3a164413889d313b226ec4b3824f12ce179c2c8859b1ab6275c22189dd086a118c450401d820600746258990807f001c49b401d864200fc159898b12ee027400e8d38856734e41908103007e007414182a9940202744cd41c1800e247c04e89308207040c4f040538062014a081cd3913b20c844ed83bd000e249401f83d3020601ec0498941037700ac662410393b2275c16e897d13ba118c1de8007124a18ec38386ab06e60e141c489d5128200c4662403f807e08040ff89c0807f25244e9401d87a60eec190807b0c7618f438386f70cb619cc01f801c80df082c115403f87a60204003803f049a01bc081891c80df0204003806f1256040e024800f01e501be040800701e6003c6788049103100fe0378283007e25ea037c9c1007f082c0b789430349007631f86e30d9218ec383865b0776274c4ec897d13b627744ca8463099e35dc2574007800e00fc00e8213057209646138007056600fe01f800701fe001c10b8d58807f00fc003806f01fd0396371864a80df001c00e8217056a0ae415d824d19ce179c00e8115015e31d408b8c49020601bc690814b134901be4b1814112e500fe01f810300de01d400380e5003a25ec4bf81bb188e083c0e681cf056a0ae40b48614837703944c48103000e00740dd897d042e0ae41268c410cee15d42b886cb079a145c352898b18f6261a081c007020623f4154832101fd040e0038103003a084c15c82671a360fc42f38461003a04540578c75022e001c15c824d056a0aec0e0894a88c303940e0897c87e3001c081801d04260ae412c82b50be2118416a85e7003a0454057801518ea045c00382130572099c49e8081077631dc03d83f112c5118600381030567007410982b904b203944c04103800e16742c88103056631241548d2919e60b1c13742b3812a03944bb4103800e00742f3859d0b22040c0fb82b505720aec12682b3189231d408a826f022e005405782c7039a25a44a542b3800e00740fb82b501ca25ec0fd8cf912fd040e00380ff02060eec66d80068207001c08182b3042e03fa159c5e7003a04540578c75022e312400382b505720aec126807b0c7218f438286f70cca19440af80e712c5040e01f8007053603944bf897b02060eec6c3410381ca001c00e807b056618f40dd897d0dee085c3398bcd057100fe00380e5003a16742c88209056a0ae41638cff04dd001e072801d0bce001c4c18115002e00fc4ff838107a218c201fc0e5000e34044c185e7003a04540578015007e0aa408189c11a361a74318821508be11840a58d45140511861f8807a88bf0f0c4fe43f18c7a1bdc3288c6701cd040e07280071a02040c09e899a820700fc00389e301ca34044c185e7003a045405c8957055232dc31187050c9a18e40fd80af00f603a41dd83c5085613145014007807e039400381031a361a740d083f1027e04141e786a7189225da1f8ca170bce00740dd81150552005c05c838107760f244af8a23004234520d0c3d11ad5040e01f80071aca040c2f3801d0342045400b8381106a0f2451141a19aca06ec081c0e5003a0f446a98d7b002e0b7c611898512fe261c4bd897d004a0cdc04b80450c461c143388cf6800f001c01f81031a3606ec62482a913da24fc0dd89c3191601ec31c87050cca007463a811713520af40af4103800e03940dd8c490206041435388351949040e01f80070cda06ec2f3801d022a02bc2c88c490552166c3f58cd1000e19b41f881ba800f040c6b581a1128e31240038149027e258a003c03f020606844a38c49003a0aa42f38115015e359422f84c50856001c4b289c701d2194c371863f08c201ea003c103000e15ba30cc2a11021001e08185e7003a117c262842b007e06844a38c49055204542ba8211015e359428b8007194205bc33b8d490d961954230896f049e03ba230c59d0b22) (q (ReplayFast.packedGroup 6 0x1b1e630863c8d8b02941d280688d7b17bc34782c285c30b8c17085a483d700d40f583ad00d11aee0208c630c791ae610b82b68d6304f462d43c5878a3272356c0b31a6d1aae29c8bfa834b04f40d246a9827a03a21ccc13d07311a9e1df8c6a86a30d4c1a8441b8b56106a2e9c5a70ba513f62d484fc89f316a427c44fb8b5213ea352c6ff0de51a8637f86d68d3b1bfc369464d8e1a1932006c6f700191a6e37b86ba8c931bdc32446998e0a26b2307c7050c1d1a4638286a88d1f1a6c34c467f8d361a3a33bc6cd0d8919ce36686b88ce31bb4370466f8dda1b62336c6ed0d6119ae37686d48cb71c6436d46558d221af2329c6e30cd5184e38386128ca31c1c33745ef8e2a17ba327c7130bdd193638585ee8c971c242f7463f8e2217ba30bc70f0bdd163e37a858e801b185c00646138c260032307c60f00190c6e04a831a8c7b02d4327463b8b8a1782239c5e708e511d62f3847488e3179c2384007800e24b231cc007124d18c600389248c4f001c4904619800e247a30ac007123515e60038918895f001c48b448d800e247222fc00712550e1e00389348643085c672431b9a5e0102159c097196d0aa63058bc4853f15ac0f741c18b8a17720dfc1fd01360af410e415b80fe15da094c5f9059d01ee34886ac807f0afc00e8209058e0ad403e822a803b007400382b3003a001c154803f0382346c34e85f105a6007414f8c49000e249c65d891b123e052415e8129123202c40df815312660f1403d86390c7a1c1437b86650ca2059407380e9049a12940ad41bf800e312448d85e718ea045c0af86690cd61bdc37186510c7e03a403d842b07760f1426289328253001c49289271222179c2f981290172245c0f88c2303aa22040a9855f037e24ca0e0c01d000e0704159c29f12550aa614f892e83830074624859d0b2209c42f8803f05a6070414fc29f056617d40248cc500fa0aa214fc0b91a16308a0e0cc49000e248c493891b123e093c15e8822834b02c4073403f803a070401f80a7034a0072082c017063500fe01f801d000e24bc49b8007123e04fc1038d1b0bce0c84082829f0a2e15e40d7808506e3005408a42bf800e24a201fc01d007e070600381c112550ace01685f50bce3442154c13718e900fe00e803f0383029c0d2c5f50bce012462a800f005a343a01fcc49000e248c497891f1236080c09f824f126e001c1058321126207041de807b0c7a1bdc339803f034a05a40b781cd124900fe1058942803b007401f89910552260c4bb897f057a17c41698215000e247440d897f1a3625f42f9897903de074440842a9807e262400e8d1b1322261c16e83c3042a260c4be8201064204144c5898f067625dc09f809d13250a96211831a820b081c2928570807f007401f810513fe18c410a8cd308be266c09d89e30136346c34e89fd00f618fc37186c90c761c1c35582dd13a624545008d6b07a6280c23184cf06e612bc2af838704fe0a141524105803a346c082861483c305c40cc4105803a346c6a0801d042a334c00e803f0be20b4c68d8d6b07a6078201fc01d007e041400e820719cd0a7e0038925038224c4496893504020ef416e833b1951041600e8d79020a27fc50184630c62280c1e280071256029c68d832114020aa44fe8d5705ba01ec31d87070d560dcc1c289fb023b00c4024403f823a00fa082c01d1a36041408ec05d014e081c68d85f3044e31540f9402983a2186200ec029131200744c18d6512fe25dc08e899113060a7c1e18986853f026c09f807b0c7a1bdc35083d30bce15d42b780830a2e131415f8986823b007401489830be20b4c4bd8d6512fe25dc04d813f131a224c15e811d13220f342ba856f0422145c4a8411d931a25dc003891d131217d42f385f10be6262c26d84cf11760dbc45a81bb076900a6014801d13fe18c44f1899b1382001c495811d06e20acc22f8007125602a424689b102d60f4c04d813b03f6078c6b1829e8bff08442bc429f93a6026c09d81fb053e01ea159c3d305651236017804c853f18f437b867307a60a7a1b8c3d30c4e2f6215fc42b193d04764cd813b14060f1408e8d4f13c6026c0fd807b0c7a1bdc33989d3079a278c14fc1fb19ed04764cd813b13c6026c0fd8a03078a01ec31f86e30d9218e438286c708c617c41698007125624542fa85e71402136c26788bb095e0afc2dc86030e2e1c6c38c870d0e121bc408e89d3042207343258011198904762af82850bde163c08e838707f61232014c029143a0a7c04185f1003a0b4c01485ff02ae35040e489a9039e16742c8827102b635940a289ed057a026c1b88c3a8bff0074014865313d90a7e0148a1d0be200741698029053e27b432985ff0c9a001c0dd891e8c9b359404d82bd028a001c2fa85e70be224dc32a84c109be193433586e30c7e01ec1e18a168c9b131c050802b02c6045c32680668cab021c65281c9039e30da2ffcd650bea179c099864b010e130426389a9057a026c0a285ff023625322ffc5e70bfd194e00e80290ca606ec01f46538be20b4c2fa813313520af42f38a25129a118c08d87e48c9717cc64181c8853f3504014c029042207240e7801d1aca051432589e7133e0af404d829f1875192e00e8029042233542f98211039207340b981f50022073c6b28145000e0a7c32583d30112028432989268c97) (ReplayFast.packedGroup 6 0x444042838102a20072619c6070c7511ae0a9846a984f17ec2fb84d4984308440444c0d8802257a602c20703652ffe0b881b097f716842994bf9812e184247ec2d9065101ae052806a8bff0f442ff461191fa18425edc3d302b213025ecc47b0912121c3f84bcd8e621cb422a873a9793125c211479b8f3611fc3984b558a8a2d52487c5450a8215244874bc3867a2a625dfc5cb09d214b25dbc849143f14fc42346ab943e1aaa1a8ca1f06a2299250fc341143d2e8e4228b558a9221ca593c2f305e220ea46cc53b0a8a150c46c48d591ae14fc46a4b1782e60662567c40108e52b1e0a9895a957b13c400d42db85b60e141b94aa982f23032551c0c708de0452506c3cf141915c605b825701e515be2b780870ae12a7e10381ae93bf16c427189df0ba52a7624e84269537159c5e742c584360a541624a9995320d241a78baa95332e841aa8ba2952f124c1da461382de184a283c5070ab9287619d8a1c951f093c1cc4a3d837a2eda51ac5a30b2e110a516c09703f61a6463f862318d928ae19f834b14b10d5e1a683571745289e0ff8ca08c4318846814a2594c20ccc52e4a23827a05924fcc9f90c61287e1a983571755287619a8a5a943713a42874a198b3e164c21f45358aba156c27485128a6314d42c98530942f12744964a1394262c9c08f8a9e9427048408c8a9894233184073493787fe127449b4a0f8b5e1802506c46d0981282e2b58063077125fe0a1897e941312442fe4a03940628d4514811b1465280e5018a2d023e28f2501c121023228aa47ec00b000623f2500c5690bf9244616c891093ff0b04347872293fb0e842fe49fb8ad2064c4a3824293ef13a429949f18c521a8c19e8d8a8c2318440cf49ef8b3e168c0c149ed892a04da026c2d906660c92015c02b009927ae1098d8093d302040ad49e785be0de24f2c17b0359278e0a180b501dd278617385a48973124c1ba84b8809b028402646c38ce21b0a4efc6fb0da213e24eec3ff13b717342d249d9805a013a4e9c403062d1b76178858789ca13e226dc49b09b508b6253822d0b16161c36e8560845b129c11689d2938313a44e049d78b9a10e236fc4e50dbe15824eac23501ae09224e9c479094e11924e8c4e70ac1273e2b5806303e1273617c8309003504160078104939700dc03649c9859e08642bf49c78d3a1ba24e2c5c3138718242ef49c18a9a14324dec3d90af90e2e1c58a93070a2a3a1c5c38907162c5a371c13b0dc526ee2d1824493730f9c26f49b79782180a4dac0cb083526ce25083b4936317bc33f8cea935f17ec0f849ad8b9210fa4d5c497125926a62d382a7178526960ec81d11551267e55181d516a9266e27284fa93330ae41694997957629ac08d8abc932b17ec09949938c7e187c2be468b8ce21a2a4c8c63f0cd613e248ac3c3122924864908562931f32cc3014181852206024c4c5a10491261e4c48987159e047c54e498993122c92307c16f0c1d263620384749317048408c8a9a93132b1c0908a96930f046408d8a7a930b08340bc81ae93070d3c27b88449303081c37542ef90b6212c177883c830306f43258cbf050d05fe0bf81810b4925fe05a8c7e829b080c0a68caa830f05ac0c3497d82a204324bdc5b70c0525e600b8677177603824bbcbc90ba525d601e86ec92e70e241c28a7c92e315fc4b7c61f0e01195632a862c8c3b0efc19e861d0655191e1078088819f0d3420c80430c8e033a4b6c0c502291c8601e801a8cef13bc331c5cb0b490e460a780bf01f5049e245829900ae0e443318126845b19dc39086c30ce215842c28600844b08b403f822492d71284031813692d3082415c496785aa1bdc26f496589c613ea2f5c5eb09c632ba4b1c6090bf9258624b866c92bf125c210495d880e11ca4adc0b902192566180842892af16442fe49558842254e2cf850c92a3100460f494f8802108236fc4f9063b1a7436f43138626004c18e494d814a01a24a5c037073e0b7c18a49498bba164c28749478b42144a4a1c6070bf925062488401084524fe2008426927b064c12449378616109a49ac5cd088524ce182893187fe1092497c305085124b61ff842292570c2c28949298c160b42493c30518092496276801a924713b4275801a9243196c325491f880211c248ec0dd0491246e0b981c68cdb182c2fe46638cda198a48cc49308e9163e290866f0b1d245e01b8066922b0b741a188fc878b10d41e28bf501dd18be013808f122a0694630862e922b048402c4913893604da488c025066e23f6193861d8c3a010a2b9c20b079a15ca25cc4b9080e11c2450c14f017e0432449c56b076d11ae2358bbe89bb020403f857489af13742fc84d6910303140864861814e00c45ed4835829e03ca18dc2bd027e0c6a1eac14907a92066203848f096211c2408c199046609123f5c227010e0fca38cc0ab044d08a610482288e2f0824163870c8e2b0b8418a471387fe1082388c2cb0bf91c3e11882428e1b02ac115470b814608aa384c15701e51c1e10582268e0b12742fe46ff841208aa37bc20902b2040a37ac0e10176090a379c4d307bd1bc621580f48643055419046ed85c20c62371c01f02360c6a370c3d30aed1b6e1ae804e8db3127421146d78152012236ac4d302c11b4e11d85a48d9b01fc03e82b48d97006418b4577842e15da364c6b307bd))) (q (q (ReplayFast.packedGroup 6 0x19026d9c5a90c9936c6110821f011136be23e8616980700ec60180e09b5b00ec18a4dab846a09126d4c18509f9369e0fa81f3043e07326d2cd671ae5368e2ca85970191368627582ff0a19367e29585a4856b056415a4d638622358a679c4ed031a143a59ec5cd19e527e60cb8b3c92bb08c433b48eb89622572257c639095a12ba470c2ff0806109a355c5c90d55220e44188fb09062382441c481090e23aa1b8c371038d189e31c801d13f2189a43fc87f0902220a458c481090622c2085c0d3021604d20e4c2050391276e20389da9a4b17f469281329b3b00c40274d9b853626fa6ccc14f01e9357611a8d5c84531b3411444ad988e12b40ea86309b2f05cc0e54d9382a204526c8c133026e31bc05c8cd9007600746c7c2df0035362e1bf84eb05be144a4fccc4713f131be00c80150bce045463780851b1335ec00e4d8785ca0de26c0c26f04d6055407a4cf99b0235cc67c4d2980fa34a26c2c6cd00d1360e10981ae92ff10d44bf42c3851e0a841614d818462276a59ecbd31ad22cf26bec5cb1ace169244bc2a1112d2cf6069824490470a9c1508822899b2cf42664d7984de35de06185a494930cec1aa8a489ae717343554d718a1e168427584ed049235b6069801a9ad308cc11a801a9ac70bfc6b14d67846e359a362c0370d89359e11c801a9acb08540d74d6381ba358244bc2a7112d35864ea82490466006a3bec0dd04951dde3bb877c99df173420582390b49035624f8bbb0036035421149b384960924118827a8f5f064c0fa47a780c626ca3d2c7a50f5e12ac3d349f193e233ba447c2a7111d250e24d89429abf02ec05e85a4912712844494d5d822a04ba6adc0c1087d320e150897a8ef311f464147778eee11243bc44178b5e16a44bb8417187d35466a887a28eaf1d6422a87568f3311543cc4d578eb211243ad4d53872e17f26a8c78d088e1eb26a7c43f0e1210e2648c367192201222b2c1b70ac935261d184de8acb0da42b242b780fe01f415b4d4789ca158269bc60b1a6d31663688c589a83182c69cc49b09bd34de2b685fc8d7f1afc3254d3389461362697c27b048534b613c82d0983b170c3038c1c9a57181c4dc4d2981021312659c2a3196625ea693c53b03ad0f8e1f583e30111348624f84229a2b17242d28abd89de2af2689cca50035322e17d8426941f00f418b801903311c762a1871d141d215e24088568cb711343a4431d881219da0ebc5a903ae19343258c8b0dce196c2bf81d117dd075e18e86e70da231444cd81d717dd344622487a6936f09ec12246e5936e1b92687c2750a9e2f8a686c69d186d33c667888589a0f182413c863a9a030614121431d89ca15fc0e981db063a2fba3d2c4a709521e9238fc71f17df13942b14bb997de161a47ac48108f223d24acc21b17721a5c16043e9894203744ac43e187c20fa2361c6c30ac133fe170831699f716a464549e5842a2792677ccef0f0133c667887868d2f187c34b4cf988122f4a67bc5c519eb09d42f14cf388121692466c8cd08a6115c41e48cd919a21621d7c36905d60eba35fc6bf08cd33c622387a699df112c3cc4ced81b2065c12445e58c1209e42f24ce9843615fa673c3090a21338e0b8853299bf17dc16a4c938c9a34b2483c3cf06f523fe10d8cb691ef13a464948f389d21442469c01100320c52331c4e90cc5233622a8786918f120423d89069177120423d88ba91871edc3c684510f45230646188cd1182231a461c8c311e6234a478c47911ed230e47888fb089e230a479c44908aa232a469c8d3088e23fa463c8f30896231a66ac4e70ac5334606e8ccd893e10a259ec44d08ae1e0a266c787089e1e9a265c4cb1732134c59e44cb899a132c59d4cc589da060a660c2df06f508b61b7822c997717dc2ee4cb98a96178a4ffc9ff0c0532de4b88d02995f14fc2be4c69835214ca2c2c56718d10e3e2c2860280af0f6c02b838e8a3f0c8c28f4ca985be0dfa652c5cb09e21692651c2eb084d32862e485a4901732843fb848310153286245848511d523a64748483090a1fd2629c48b0f8d23a6474848b101127464e88c5312f525de4bb8586993f00f418c4601895218024f0c4e30b6233ba492c5150a1e0c3c49248dd85ca27823fdcc9f11ba1fb424187fa91bb121424588dc993f121c24084890fe51ffe3ff848b11c132760ae86bc99330f2426a4c95814a019a649c5c90a5932461b0803106cd322e2728bef09f531b603f808118d91ece0ae87b2990716e42558604851b1a341464c798106021463643e987d2022263bc409003531d62dd8c718546180a636c1cd00320e02620c53f18aa1c76620871c98d7167c2c9843898d30c0c4e04c658a8615fa631c4e30a76264262dcc5118b31b9c2be4c558b6e1802460c44d08ae2302355c40b0b490d463558350926b102c078893498970c0c289471f8ce21c7c3014c49861e06542894c418dfa340a61fc64d0df6340a61dc4e518710c7618e84fa987316bc5e546dd8a8a1b72466c45108a6111446649f188a211143c149df889a1e6229ec53d13bd147e2db851e934b02644f8499f934a267a30ec0990c390f160a583c497870f5c5e14a1d868628721abc34106ad061e011818685b70ef416d4a0d82a62832505c4a1141527ae0aa89ea986f14ec4b246b982b21ae241ac0bf106904462f38113002e) (ReplayFast.packedGroup 6 0x1d343a0815d0e492ec614a82970fa5297619e833114b92ea61ff8ca092a70c144a9895e974b0c14389492f892e24ba361c36f0d8611925b0c5e7091e17f257ec56b179d2a662cb85a10a59284e29c83431531034650980d095e3165c5fd4aef94e213dc53e4ad7823605820b1cd3d02c524962b3892495a3165c1214acd8ace1432564c48b0c99246600b840d1232377c2384ac787720ed417583690dbd2b160f98ac18146019a55dc299090a193251fc2f30b0d28ee62e84f8874b0e9448b47b588a61ed251bc5bb054e0a4c4c7499b8c0632c44cd44fb843213ea519cd5b1a9d28c66af801a9413169429b817b14111b2e00886ca9413084c13181ac92df00cc03648959a323414119824290e715a40c98a1a8d3715a42874667893a0c2c21046659b4a006a32ec1430276051c57e46398be607bc31344bf8bce2822256c035129911ae6c482df003911764d584970076108222cc3d319b50db62b3851486d7127c213425d8a7616dc60341698406068a0b3c2a71129058e09f809d0c8504e624e8428824716ac244864c81d32ec45b085191751034653f8ad102362b2200fc01f10e614ec43a405592de160200fc5430a7e21c2006c01f0246023c6ee80550576131c0b386690cce322465a80d10272058c00680e902d2007431c8c87095906e60d981af04c205ea0b4c00d12c103a6305849709be02ac26c83cb07e60e0c02d80010bfa34d430a8007085e03a2006c1630272034400f800d092e182c26c84df079617cc09282d305aa1074563847507460f2c1f9807f02b234a415c825d087d058e06e800c82730aec2638123011e059c3348cc7003e182c24b84df1bba0cbc18283591982131c15d81670cd21a6c20984c7065e04e43a7854308b904e651d845914c1034624b860b09b2137c25f812300aa11b40998724803f125c305800d09b2007c05b82730e11007e30582d10c16125c26c81570c16125c26f84d905aa0824081400d811e048c00680270826131c15d81670cd21924068400d8c16125c26f8ddd00aa244c4d581230c16003409c801f02d2058c09d81410cba366456641638c16023c6ee812300aa244c0068139003e0aec2638ba502c505a615d81690c1628fc2358abb027633220b4c13d199104e64d58a23147e28c451b400d80aa244c305846b011e377402a89130246182c15d8497098e04e409d81630cd2199c3328cb5146628dc00f805b00b213640e783830276125c1e58a3f084625045608d87016a2b7c39a836d06d6003434c8169037207dc0e38ad69467048c6ee89ab00aa244c5198341146328c42178732946728cc51fc9ab092e055c211840501e928ce3058a23892e136232ac1790a4a06ba09cca231465048e30581170236048409181390caa11ac511c341159119760a0813d1589195609c8ddd022e046c090860b146611ae24b846a88b70b8c18b433f82fe300209cc4970c16136408b8ac71bc6048c197808f1bba046c09c8a230796049415d84c7082617f416a8d3f0caa04f40b28669198e1a6c32e8a3f067e10bc282845b0ba21572520c2b9147301fc1f9446b89b211ac2114a238c16125c26c81170c16125c6f18123065e377408d81390796049416946f7827e2bba19fc341067e290232aca3906822bc209cc111091904962fe83a30249048e08d81171bba182c15d8497098e104c09c84d901ae048c1688273158e1c240478a2314722bbc660813f1add049605583f28247125c305813909b2056406b8de3022e3774209895b0c16136408d808f0576131c0918125144628e4660865508b904963058c4f0dee0b52091c60b09b20a6c2518123024a306a511c08f1445116621784589447288c3348cc70d36330422c842f147d330600f8042827304e45e4499780fa02141f94139811e37744d581210236045c02a860b0576125c263840509b211ac519801f008618a43298a2302ca265c09c80f487930f246604de38c16378624b84de851308bc1444ddf82a604326cac13d1b2a039a6eec60b092e37720b5c16b033d377602584de9bb7181c26f435b82ae0d6a36ac09d0da908360bc820d035937666158dd7805e375603f80489ba7020c0794d99817e36626e8c1e11b9f08c413980390489241e00581e28de70ce4379447385ce11d4239851105be241a16dc57d05b6351a6e6c0b701ed326610a81b2896712cc64c84709b97181c0e045e38b8a178a6e4c0dd18310b9e2cf847308ea0b9c4834dc781ba25023acc75d08a61d624e4cd570ec1259629f89a88dcf259461b86d105361b9c4e44dc5977610826e1c2ad05993706205843e986f25ec6588c369b7f09cc60c4db585261932335c2730e1d13ee272866b0ce236d427d4d9b9b360b4c10c8cb6981f179c6074c5b98b615825f5cbeb08711a3601e8d8e88cf1a342334bf983f62fe26dec56b044901361df842f009935fe05481591afd36ee1e182dd0649033e01080ce959f12445674db9812e01126dbc4830c99332604a815f174b33240214337866e2e924b7c96f0ba536d65f78185036e07ba4e0c305138134ae1088cf382fe0732085c4950215224e03188929893126469549a58c16136a4bcc56b189124ae2b3892a91d7123c475494f8ad233ca354c491129d0ece00c897887630ecc2fd83b08ceb19d431480410006067a320c9a5067a2fcc35480090002)) (q (ReplayFast.packedGroup 6 0x29ac0a58a7f086a030c057809b18fd078e30d8907065903ee13f8a7b0a3629dc0f1831f01f629cc05f8a7f14d6118466d8a2914de33841cc446184fe29ec0f1831f19c203ec53980bf14d6050c28d8a770136118428b80c3128909fe28d8a7701f629cc05f8a6b049e09fa28dca8901f629cc05f8a6b028629fc06180af063e082c1e2851b011202ac54183bf14f225fc6398a85049a093c6f48a7a8a372a2405f8a6b028629fc06183bb07a20f4c1e6864315022a145418d3d0a39118654480bf14d6050c53f80c314ee026c28d86431a7a11841e883d3079a2a045428a830a3b0b7421a83390649118618f8a8903c6118228dc1e315120c7c1dd846193d2022213fc1e3013603ec539827f14fe02fc535831f07760efc0448a83015228a45478a6e83c7078c544420198f62a0207dc015040203ec04d8a9f14ed03ee07e820108c2005407d827e88c329fc05f8015063e0eec1e38a89150a08540da808904720324207840b1a51080600a820104260c866ad81ac8403080454382858a4a2a2213fca7f017e29ac0a180af018610bc661420181fa29fc05f8a6b063e14e41428215078a09fc1dd83bf01122a0c10080ab015229bc3118a7718c218f412681c484ff02fc07e8539050a08541e2852914d6050c53f80c3015e005c0078015063e24ec2308bf304fe310c4f18a8508560f4c262840f1afa06b2142cda3153214b42cf80c884ff005463340fb849a06c205fc0fb151202fc53681e3842e29ec108828314e903ee54480fb0ae9051e12d8a7881f729fc1908a8301f629cc5fa8c9b14ea05bc1dd80bf14da030c057893915120f4c1e88a851502051c231833905ba1184655864303c6197c653807b0a3614740838dbb06e609fc14284311a850c86040871914f60c845444bf5878a2a224f5ca29012a29ba38cc0bf14da00541a5c28306950f1618f808b185602241e68a828697073453a40fb9ade03ea100ca83015228a41a1804681f700540d640c381862a22077c34b01dd030e38c81f7015e005407d83cd07a60f445418a7f150a2a0410081b5049a0ce40618a6b086a310c1a5cbf51b75030e00a871903ee08040da893b018609a41338a7b1a560d2a100c0fb0a2e0f4454083d3150a29fc38c81f7015e005418f81cd14ea080453d82b913d609341e28a6a81f71c640fb8015063e02240e68a75040229ec0d780fb1bbd367e2948d9e9993103c262471994e607fc53a81f719351bce18f80f48697080453a40098292331c61586f314ea188c63e80e300121a6410181fd14e629dc1a58a290e3226121a5c179130a0834292834a8d4f052461587211bda188c6638c7d18c2039c0048a7f077e1a9c3798517199137b6615835300851c860a480050002008c0738a710cae260469e87198a2e1a9c53f46138c4a0d6453f8a7d05b21c6453a8613015e1c846f5c20b15111c8638c8a750e2e29ec3148653063e1c3415d8a6f050604fc536872102bd1c6610287189bbb0d7c055805099cb082c6724d77812a010a667c61b064932660548050985702745374aef885e29aa38cc1df0e3124561a08a7e8dc30f1c53f46b18a3229fa18fc67d151107165148a7b057a07f404a8c2b14e20c7c0e781d1038a29d2320ca8903f229dc07d864080e301c428b8c9880e301c43588a771a0a377453846b183f21a7e1068a748697029c10381af009229ac0188a7d0a2e29bc543824d069629fc21780ed17ea23f204cc33d0131187616e83268a57093c34f86791a7a10bc47e4393842a2a220c4c26714f503ee2928a87010201f403f80fb145202a4430816d950615ec53b40fb82da061453f8525150e145c045808100460d0c02289150c46189454080fb0ca229dc0e8818915de15ec16f8a8307260dea07dc0ab150637ac53780ab1506022c040807d18c231f40118517127629fc19e861d0d4e026421580090c52194c3588075040229ec54485290a5603ec535843501ce2a1412686b909860aec263816481f7099c07d80c11aed1ac6358869914d604ec09f8a6d14f6099c1c8464181562a0c6f58a7f14de029c514813d01562a0c045833d0c8210d46678a85198e1bcc53d86e1151137ae1df8a7e9bd30b1c35c4de7885610d46c34de5828229ba6efca79184a29c26ccc04d14fd218605380888e43045c08646f3840232aa359c2e10e41014e12f8a6a809b377c04e83bd009a29dc32a8053195604fc0a08a7b150a1164544404d8d662a14430897314fa029c04e83bd0092003c37986b5194e36ec026842b14d6055c07a46b390c225cc04e83bd099e0f7c35a8ca7085a36ea029cca71b7610ac029813d027629ac6cc8a6c80a719541de809d0d321acc16e8ca7064e145c04e83bd0de625cc1ae80531bc727a4544465583ee07e40fd8a7514e619545444ddf866229f4018832f009d377601189149b4b0b1c53c4d8781f629aa66dc3c719b62a126bfc35f00a1026604c80449adf097c53c4d5b84b229e269aca7d07930e4c1e44cdb877e35fc541409b813629ba664c98514e93306537813b106a29b2466c54d0ad214d202fc05f026d230e46688c28e631cc439b84530e7532d61218c19196300e407041678542059a43bc2a1054e21da1cdc39b0e211d663ac876081db04f421780ec994326144c081f298bb31fc30d800906491f564c387d49837120424287c297f7) (ReplayFast.packedGroup 6 0x961a98046801729fc53b807714e607ec0df842b004a188c63e8659029a01140b6819f00160ca2022c031015a014a012c0bf063e03cc0188a2914ee01dc53981bf0856014c04580bf1276173404c8a85086e0d040ad804514e200940378bed0d6629f204cc1fb078e3794029808b006228a40f1816d15060cf46c64077817e0c7c6b780f280a7014c53f406f817e0c7c079825714f1014e05f831f00a601dc04c405382ca29cc0378a8302da00c4514805303f6026c1a0861081330264378816f078605ac540416f80de2a0c029816514e607ec04d81e302db14640b6416b80de2a0c0188a29063e32341a0806f1506014c0b28a73006228a454481030422146453a8a270cf2196469e8623065200146dc409980de2a0c029816514e607ec0188a29013629ac04c85171512040c0e983c700e701cc5424099951201bc541805302ca29cc0fd80311452026c08185190686337454085ff14ea289c32c863680df014c0b2831f036a2a240378c2114e901be0b28a73006228a402981fb077e026c19e86110a2e2a240da816b02ca29cc0b783bf006228a419e805303f6026c05f831f013232ac6c68ccb085601bc0ce4099877e00c4514833d00a6059453981fb017e0c7c0a48a6b0132067433c86590c4636e400280f5085619ea04cc149013105961c9816515060c7c04483cd151105960b28a870af6014a0b2c28514fe014c18f81af03120222029c05314ed05360188341145102661268cc114d501be126824f1b0d014e029831f1512082c044405394fe021c037822b077605940298031145202645398a6f012a2a241e981c5150a329c0a68da514f507160188a2902060f441008a82813335542fd8053150e0a14650406f82ca29fc0188a29127607145418a890e0e01bc1e88a8118f634f43168099004629c40f4871114f10716029816d82062a220b2c5170ade2a22029c031145202fc18f816d0a2e09fc539816513020714538802314fe0d0c544804507a20f4c3118a81150a31f46dd8a79086a014c6f3427f8d6205b20bdc17b035d05b60b68a8883a70d0c30841c5806227aa0b6c03114520c7c061820b150602241e88a8114fe31ec69e862d06aa30ac0188047145100c60b6851703a600c40e28a768063074c0b6851714fe2a240188a87017e0c7c13f8a83079a012c0448a7d042a084410b833505b229cc53a8a7b144e19e42958d3d14d61bc4194427f806215ec543416d80622a1c0b68a7f00622a1c13f8a730a322a2405f831f038a29dc2bd8a83079a012c0448a7d0422085c19a8a7514f6289c33c852b1a7a29ac37888fc838b29fc5448031150e29bc18f80c3041607145418089150230ac1df833b07a60b745428327099e329c35a83df023a25ca13fca891aca004402481d380622a1c0b6c0a7015205b2018ca7f03a629dc32a804d150630ac537803114d608761df813d067210bc62e41d3951201345418a6f063e071410e403180622a0c026c35f193100c653780bf063e00c40a0813b150a29b453f804d150211b408a4031863e00c453b81d314de08766cc8a8083a72a240e2c3d1041621820dfc0bf0de500c653f81bf14fa00c436d41bf85b20cc41df8655185602fc18f80f50856333a0daca7f14e607ec61583bb15120f441e98a81150a0b7419c8de51956329c216832483132a241e88a8107a62a1419c82dd18560eec05f831f1272066c0bc8a7503f23794655857b194e0c94193855f1bce10cc21884350b1e29ac140818882cb0c7c6ba81651809068e3848a8482cb02ac5418a79049a097c12c8a6b0d4e29ea0adc02301160112081c15b150e29fc28b81b5015228a40818a77079a06fc53981fb14de026c1eb8939122a011c33a8bf90c4618ac32980770dc219643408165150a068c15d82bd049a1ae453d415b836a0f340ad41bf80fe20a20daca87020629dc6bf8a2914de026c1e683d7063e245402386290c56194c34081bf0111059610e816502be0a640da41bf813624e410b821114f629d409f81bf057a074c0b281b589a2264a0b5c57714f5040e54383cd127602ac105857302d60fcc0818a7901561c34388856b044d05ae2928a731bba28a428b832f06b229f40128a790e2e29bc53d80951aee080c31186130cb205ac538410387e612641fb40fb840e0c82061c0ab19c901ce18f80730416040a039ca6f145229dc0398077036a29cc13f8a7b057a071412680c3098e36540b280010cd2331c53f83411aed030e5378a2901860eec18f893b0986130407d85cd080e29b40bd834a838b28a406181c484ff29bc51481b504fe29ca07dca0d01f509fe18f80c31ab60ae20dac0c3063e0e64547824d057229ea07dca81078629fa061c215042e29cc5478a7a817f0c7c00b80bf14d629fc07d8a6d01860eec1e383c3077e2a245428a81150611b41bc8a0d14de0f8c1f382150416085c5398a7714f632645478a28818729bc0da827f150a0f1423080bf14d6030c057813d18fd06d623081b514e602fc53580c3015e1474544821714f60524220451d813637ac53b41b5872609fc54280fb14da031c06280bf14d6030c057801512760f142308a891b3e06d41268cc30a3704f4537446194fe02fc57743c5863e022c615808907962a0a196c393035909fe544827f14ee082c1e280bf14d6052c53f8435018602bc63f427f817e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc09b84951b25028660c82b0812f025c60c82d50bf204c40a882b9042e2e2204bc1e71899023656c807f00fa028c0508b6f1672292c010808d022e306418d82b916f5023659c8ad90142292c01080a316de023458488a1165a02cc08c80cd01ca18a4159408d96722b640508a4b0042028c5b7808b00fa01fc09e8ad9016230641228881165a046462f82bb057a0abc5bd4043818a124c22e8d68801320d456c8b2d016600841228235049605d408b80cd0c8a010c045808d012e2ab45b7803503ce0024698801b16be2d9416b860e80872b640108117165a02cc06680e50c52146c021414f93da053a048c0b10122009c4fa80cd0c8a1924630863300b207545b28aa9067e2d7c1ea8b7a8a3b092c19781910a36013c525451b86822e0228cc4cd0f19054e0a983cf1846005c6bd44d18cce167c495428b836e0a2a267c5a917710a7614e8684898f0f6c2c044b38a9a286a233c467051112be1ff895e88e3121464e443d880e23ac258843c85870574161443d914210f2129c253056111b62cb859d0b4633ca231c10d08e903160628112878f04ec1e3434b89220d2a10ec09d043911862dc860086770cec52e445d86ee2462220c48f096510e6055832c86e7182c1b94435805e0782219c49d191510c664384ae874b0ffc22e414f829e30f2052c0a5074910ae11c8d7887c70a544ac4057890a015a1efc5e713b50c7e18f8d5087a712644dc4237846e32921e8c8c90952233a1e4c03918290f1e0478ad6836306c40d7824d03ee31ca1b8c07d00fe364c1b880b900bd0d161a2834106720ccc52d4345878e0d341a28a5e878f2e841a98a58878b181c26a42dd8c120b721e1c35f06ba282a1ddcd1d09f9055e0ab863a87430e84388417382e6352a1dbc54f13890e6627489f71a8a14b21c9c60b0936259c494438988fe040435f438192e2174a1bcc5a7187d0dce24d84d886971aa41e4891e866b0a5c30b43318926159c1bb82fd076d0cb61e683f6865316a42d588c4864f13c40e6432598b2161a190c6e50af90c7e18c844f0f310c663c084490f050bbe4f88cf0844f10fc05b8d4e82f709b4137821302f50826104822700fa25a2176c2750e1d0b8e282855685bb09e412185970bc1055e1ff892d084200ec18b801705c60b7c21c843f02ae313c0798571003a277216cc23119f10a162518c5485030fcc26f427f8c1234b212bc291051e1f420a3c3cf028d0436086811302a611c2111c38b16290806100822310a10056008801501c1093e00a801911a6249418c422385de08041768844842303640698abc840700ec3764201964e0bba0ffc1bd19a907f605e8c7683f712d421d41f98ac61a2c14341e38462257468941df9246064c03a41d9832635820e9c0b9021d07160198c94837f00cc03341b5832601e62fd8079128e09220d1c6d30bbd067e6b48d890b49067615088908313062429d854110890626423854510e1000e4878002830f0054007819882df00bc027416d9ad209220b5c9890a2105a61868a9c82cb13a42a68ce682b7373c335414d84aa06a4612846b1ae61aca0a3c2df070105063da87a08017002c5558aa503a22a9a096c5f7059d041e1f38bde820703ec3db87a3088a1eb207dc0bf1a221e7205fc45313bd02ee3c7879308a61e5a056c5950b4609b204dc083035d026622c80fe812714ec271857d138e13e203dc3ff0ccd01e617f8311083e358203bc23501a624f203ac5690a2501ce2c98595124d01c617583691125014e0de822f054e0a441434047849201161758da88083064406f82488063231c47888fa804b15ac3d340238486092c05d8033025a019c24e80e0800b0f04049838908c6041c330865f00f618d41b9800500b5002e0058b6303b22d5a005c1dd03aa2d4a004c2071a0a36fc111400391b22352000c009049a000c539800b14d6000402980231a0a29c4320869e80470024126800314e600c4514800100f2014c0458a77015a07e45448a7514fe040c5da80710a2e2a044888d348013000c539800b14d600c4514800100a6022c05f831f001229dc05681f903fa2a2453a8a7b14fe040c0bc8343008e009431186c714d900260018a730002002c5358053001229ec0118a750c8229c40b880fa8047002453d800314e6002c53580311452014c04580bf063e05e40128a6d0d76008c53881df1801002602980ab1506000c539800b14d600c4514800100f201d40458721151201043118009142100964be8c01022a125402f400394f200c451480530116000c538899d0c4a1944000820314f607ec53b82c7044a073c0c340038002080c53d81fb14ee0b1c0ff804514e900060008a7f001629ac01883bf078e2a0c0398a888003002c535851b000629cc0058a6b00a6022c0188a2918ae00040118c7314e2093403b40038006002c28d8a6a8007009453b800b14d6014c045803114521a646558c57145a188c6658003008e067c1918a7e804b002c535805314de04f40558a83011600c451486990c46009203bc171065901be0b886b2808b077c112400b80ee29cc005824d008a1964029814714f605a428b8de28017002c03b8a72801729fc0228c7d00a6002c53780ab150606fc215808b006228a405f833d077e36ec1958a891502145c2ff8a7503fe36340a081a2808b188c029800b01562a0c04580311452) (q (ReplayFast.packedGroup 6 0x274000808b1bb2172c118805d01d601bc040807d0376012c61280ad019202bc00280b51992367a05ac0ad177e02d40f0810503ca2fa454b84bc815f0d74017804900fe1bac04e8dd90b9605c402e80eb037606840e680b4800b309405780bf1b3e031c0728004819300bc1ae8021009201fc3758dd9013a000404585cb02e208c402e80eb1776367c05fc57b160d022e6ec802f009201fc37585cb06ba08c402e80eb0376038c073808b0a52091461283270169022e1ae802f009201fc3758dd90462172c07580e7000201bc057824d037614b42d28cef03421014063840f017e34a407680c9011503b6071813d0cba052c595408b809600bc0248d2909ae0d745f181bb025e145c19787310116034205fc35d1bb200bc024807f04621bac2e580eb00de02fc0738cef0b4a031c207804b005e012461281bb130e04bc69484d709961f1a075c04900fe166466b852c81cf3764017804900fe1bac2e581bb00ba01bc6af84e903c2035c082856b064e07c205fcd1b017d03261de83bf15be2acc5a181210daa347c0d240bf9bb200bc0248081053611ac03f86eb06ba01740dd80e3103602d62e58a99177e14b4136806f03c2167c12089af084607c42b58104811f1fb43fb84490fdd022e0d880e6800b15ec576857b160a2afc57b8a8b16020464002402785460a5c35e4001811e012c197802f00ba376402481bb049a0204045812f0002027401380b501ca02fc0d2898b191219a40af80ad0e6603ac21782bd16e902b62e589ad1432053405640bf81ca02c45948b4515422cec08f842f05061ccc0778b37135a101c6368b48816b0cbc0478001005e012c02e81bb013a009c058812f0092022c6ec85cb049a30941318bd717c601bc064859f080a102c29681a1016a2ca45a28b490286079a05ac13d034a3224334898b0e7602fc0b0402795e62c0c5498afb0276009c15e8b0f184a2c2204ecdd902aa3062000c1bb025e3764126804b02e200bc5658ad30002046c04e8ac302aa2b6204ec13b15c2038c05a842f01de1ccc57289ad0816363a047c04b065e023c04e8ac315c210bc6ec8ad3049a03b432b8d3d1b762b940d08ae882c700bc10e40eb961e10bc5ca409d813a012c0178dd90092268c1188c1900fe0984375806f018e367c5a640b39042086c41c409d813a10d40178dd9009201fc37580eb177d02766ec808f01d609340e7804b164218bc0dd8ab8811f05c40aa80b28043012c010809d011e2c7a059cc19048a06b45ff82151531023e0258155170d009e08c80b3011e009c62f409d813a03ae10a881a813b00bc0b8821700ba0834197809d004203ac5ff8163153209120b1cbff0a2e05c40d681f7185a0efc0aa8aff163a2c440b1861c841b05c401782df0342097c10681ad010e08e40f0837b073e0e740f8423985be08e212fc171005e085e10b821c84730c0c1bd40eb963205545c140219bb200840258b4b02e200bc075821d9baa06ba075c32f0a2e08e407586571a7a0872075c24d0042027456a80b1085e03aa11cc021168d06c62178c44804300840d88dd70dd6206c10b421d877e09a210bc5cb013a00bc5df82170a5a07842fd856b0b3e13bc15241b182e206b40fb8215043a2eba010c04b02e200840d6821517650086025809d15ce093402e81bb156e18bc0e78aa900410276025823904ce038c12f809d175610bc05c8b33017a00bc02481bb00fe2adc375811b135a034c399409d84be02e4057823904ce04f46ec824d065e039c6448669013a2cc426983c703762ad204ec0af027a093407386571a7a02740b883bf0362145c134425f84ce3764126823900960cbc0b8868d04be288450a801d077e360c28b82b284bf3764017825f00910ace13486a317e603b2134c42f0655097e0b8807f0566097a133cdd905ae099c5888c251615099e13380b704ca09a4502806e85af376414d82d7191e02dc1328269010211ac03742d784822c2a159c5cb0dd50abe05b8d0b01e908e64d3802f02e23764024807f0dd6172c12f8239017a367c5a8425f847e1aca10bcbbf02e200bc0f081ab00ba06ec100c1cd03e1079e21780ee82eb346c0f8415584be376204cc0990039053e23e84e70d8505262e986fb18a20e040e88562828b0eac48b413f8906314a072c0e5028604f40a48b2481cb039409d814515f1039637b8aea819b169c68b40a18a9a2efa04bc15111010256216842f15c62bd408f8a94812301f404283f6811b0e142b0402d805a28c2033c20116fd016e24584870fd101663ff8489090e1fda021c7690ee611243b5402196d62adc0ea8b768013091411a8021183200245bd803582aa03ca004c245046a092c60c800900422284596803505062d946e9891a806b091411a824b1832002401088a1165a2b640c8851d01e601f40248b390d5a292a010cad916122ce40048c19049609142d1859700422ab401a808d00ce010c59681190e49008609e80b113e6009c090808f019a317c05086490c6619a402c805b02c2073c148848301222f52004cad9022e30641258245167208d40108b0900122ab40728027011e02845bd400983760022010c0090376053c097400984962ce460c811715b2292c0108095012e2dec05080091611028609f80b1019a317c32282bd18c22dbc1ea8d0516bd025e12282350496039404b80a081cb) (ReplayFast.packedGroup 6 0xb642a4831887cb365c3188549037a204a000c5cb0a7200045df89f707ca35aa25ec74708921d2223ac84b09161f0a234c4870f810016002842c88cb15a43d744358a72103e288816b09d6103a216c53f0ea1081e03f8916835f06bc10381ee86c721b4240885c81f7152450f400586e614e42e584e9086a03ec1828511000a0dcc216843501f614e4182836281f70dcc2168435000203ea002c02f0092001426e852e800313a42e5853913ee06a400089cd073224d2000c0010a2109661bf8258886b14e41b98873086a13321c9c4e90b9614e428788f30be60c4417f8c69072510d61b984e90ba214e411883df11862ea42f985f50a1a10ac1c08da1061610d41bf8225003a361421841ab8b9606aa231c4e906220e4a0d5cbbf035627da216c42d06e50f361e68bbe885b172c29c8bbf13ee0f340d5c1ab0ae90cb626e832c83b30d740ec4381801e0c4421685391b4214342cf85990b260e021dec3bd0902120c42543bd877a216222ec4530e9910d63358dbf01ae2f4a216c5390a2a143c1888922885705bc6ce8514881f13b41ae440d89e6357a19fc33f0f5110263d084490f55095e149825687ab0064009819887a3122c46f43cf87fe110a1e3cacf079e0f0e2008491077f118c05c8474871b0e3413743bd8902121c42743b388fa1fe21cfc5a50bea108a1cac5e7080216921c9cbbb1af900060008362871b08c412d8c8101e90e2e2cf84ef06ba108a1c2c44f0e91096600e8259057d0d7606f835c87030f2421343738a861d3a1b8c2731b910d7e65a801501e202721aec0d700350cfe224879e867702dc137433788563602195c4091a2908363df848b1075016e106805b117901562d7849b0c160cac157821900aa0f5c26f432b85360532193cd330c090c7614c8db28637126426f42e787a2129c25588ca844703741118bc885cb018c250813285130a9c5e08cbf1826128c172828885af0b5c42442e581fa2b3a16bc05d13521d92162c10108fe26c215ec0dd093e088c21142b38c1a2f3a157c60b05a50a961c98372829b0534310428d85420a9c4464269837a09a20bfc17f03950a0e2d4899084d30dbc1fe8101051a11a2133c4850199099601e8bba84c70ffc68a42618b46257a12fc4270236101420181910316006a12ac49f01ba04f46668bc9007a274a126c1ef0e1607ca111c0dd044508e62cf85368403054410084db07522652111c5a3136d087600a8248842f2ec43f0829910f9083e14782930fc1083624484870fcd08064cb84da83fb15ac4b141f78ad6018c0f941f18c3e13ec2bf41e786de1b7a0f2c3d7094626920d8c291019906b62ad850e834b124417341a1858a1a5c674419f85f605f20bac0d91ad9058e05b80f482c314ec373415f8ace0aa20aac60b05a90536251837282970e14232411b823609220a1c0dd123a168c1b5413d81ba24742d18422825704ac124413b8b72266a097c5af09160332095c5a317910486248893e823f30242ca8bc88237168c213406980d204ba082c0630ad607d207fc0dd13760daa077c5c30bc103b624b84d481d711fc6da40e789c614ec27c40e58b52318a071c29105261f6205ac0b514ca0cdc5d540d18b42165c2ce85a30a66279454c40c9807a204205fc29105261f4a05dc20f08d902d65e1833b14c102be2a883050bba17dc2fc8954815b17742c98510811b02342be40a19abe10741e4408b96822cbc08c8adc80df168c124405d80ba150c5d1405d96aa2122010c87709961f52002c16f000300041208dd9005e012403f86eb0b9602a400081bb00ba001407181710116153c2a685230a4a02740f0823f04da00840378a091776040c69484d6813b173421f8a190b36168c04e400182e200040b14095892e10a2025cbbb084d00060178049015200041b0804b005e05c41af85270a9e153429181e10476376402e8049037601f4040806f004216945dd8095013b2cf43324095898a135c081404b848a08c46ec402d872a354a010c5e70b4a103c206801a800b00bc0b8805d1bb201240dd807f0dd6172c002815504ca00842a6852303c2091403782af063a00b2010cdd904ca0554017804900fe1bac2e58171048a02dc157801b01d60c72002cdd9005e012403f86eb1a1e00bc02480211bb2001412a8c25005e012403f86eb0b9602a4040807d0376017400081710a9a148c0f08241009601bc2d28bbb040217dc2fd84df012a10ec20384c0812b04bc261873101a2025407d87ac80df17cc0ba404b8b96012c00b80c7033d012e00d8c2312ba103420182e5021e0ec448980bb0716088c0258a90800b3764017804900fe1bac2e580a9010201f40dd805d000205c4002808b0a9a148c29281e10462091413680b919b2282400d8bbb03fa0ecc20682e502560f0c1b881f10bee2a3426284db00dd022e0178049004302a40008360800b00bc024807f0dd602a400080050a4a0d82002c0051bb200bc024807f0dd6172c05481bb000202840f08231183209b407f802112ba0ecc20182e5141604cc24d8a8d00df02ec1c5822300970e3458d40219bb200bc024807f0dd6172c0b8802d0a462c8a002c02f009202a402e80bf16410006017835d0096008402e8dd9009201fc37585cb046203ac037808b000202dc6af8529048202fc58440019bb208c4122835d004200bc024807f0dd6))) (q (ReplayFast.packedGroup 6 0x194e3db844b0f5919464ec816f0495190e2b387048c6709242d1842481ef09e43048c1705ba17845f280f70b2a16442cb85c30c6615bc321824513b2155c28486670c930fbc1a2433d949a2e1c19e8b8289df168427784f10c8b0d74122463d85de182c18f8c1704f203dc2f085970b8609142b789d90c7a190e5868b85085e1e0a31ec63d149d190642a836f10d1154e0018553171918f61a08b848c6f021c65e46358486091401c8be08c230c142a68165138223cc2fd82410c2109861308242869f2e1c525834f16f915de4fd81930aee092a319c2790c1217842e1859517ca125c4af82e30bf9082616a820905a118c62f38495140118be241847d0916200a2d9c5b3116611fc3f143af8da231442c383af1a8d18b623f847d0fe5130626087db08fa1f72310c879090221ea308c18f0095106e36886b709f2162c20d416d832615ac124816d0b4230d20b6c193049205b42d08978844723ac25882228b67122c23e87e489bb12445d2444f89ba23d423d89048867238408d83111ac1105e03f81cc836b06d40c98041127a23841888d6887cf06bc5e98604857b159c29a836c825f00142da812f057a1dc43b484550eca114c2e88043082e0de423d84870eda1d9c25883e709ad105e3b182950c421d5215ec5b5025e1da43b18005057a1ca414b8416857b16d409787690ec600142d784e512ee174c20b8bcb05d60bcc37d8295030a1d9c62885650ea904be2da8763000a1844219807b0ece0af43948297025d10ce30885b50ec600143b585b3089e1d9418286a90eda0af43948297086518462da8763000a1dc415e8729052e16bc4bb80cd05d611fc308462b892e2e921d9c62b15920eca315c7351b5e1cba15ec5d1057918a62b581f08c4b1cdc22687328c47064c18280408b6b1d042da80050ba61be45e08c708c43064c1c88d2e82d305a41224045808a1df230ec4e91751186e0c78d2e8af7064c1c8824281ff03fc17f857a8c270bfc6b440c98efa037406480fe88db11b40f7440d881a03821c8c5970a5103e62b4850f0b4233b46b8406981f20e446e6807d00d11846354876c8a37146c3f8404193aa077c03a85a1008107662b48da1129e145418881d88c1f1ce43d9877a8c1b174416b4605835e2492300cd6303d504f624f813c80e7154403945ff8bea36420d7c4eb035d163e2f981f583ea160669181f282af17140ab424f846232d2008c011049d15fe20487b88af727e4293456583ee1594449457780761bd207bcdcd1b5603da29bc28f05261caa11cc59504710f1e2e485a10a6d0ba62d085970b460ba46ac853686f70f0c1bd808512b60f1a2bacd0303e21c022b9c04119fd15c62e4856187fe353a29fc5a505c210746d642f785ee257a295c3ff13560e9406b8d14808b011407f4143828614ac48e44fd830a090465184fc828f051c221443388fe03320b4c5a3086605a227dc89d090222a20b4c23306ba05a46b444dd91ea23e2183c0cd0b6616d43b542f7860e0bdc1ae8bbb179112f6002837886c30d9436b836088c7126c48980b9026511764048299110d10d639c82990ebd0dae32d886a800b0dcc231800484bf11743a34223906a10ea063c305125e257c21a80d708062f4a002c53f000a14e425e80c70ea10836180825e83d703740a1836b032e083202fc49f01ba088c09e8bc9012a182c489859b072617f402f81ea818f23dc10a84dd192100660638bd300322ef2231c005060a10d40c78197177614e41828425124e13ac1ae434b89620d2c26b44418d522544200844109f60bdc1bd438987fa12ac1c44165832e0592216c463091610b2229c76f08a61da2047cbd9011e122c23f88da8a3711e43f943b388fe2132047cbd90766023a10ac8f70a360854669455f85260b12291c73909161e521e8c52307a10f962d883e487a30f443fe415185220a4c3eb4097812e05444ad82448a5f037407f82450a570c1c17b8d688a53168c51945278486092c06c8d6882eb05d4124452582ea35a4122413f827e213c24287c08a47122424387f48a3b090c122818719610876119821c88eb338c5de446988ea1224234451b8b9227da1c0c38118362162002c00501f5145e3e5848b10a50f962d985b511450e662588a22800b00042e885390a92001443982d6841b063c5dd4005800a0f942a480010ba20b5c05fc49f01ba238409e8423080a2f4a002c53907ca152400085d105ae00141068549017e0e642d3864b197e15240298812873315241cc44fb87862502279c56b0e090016274800489b70bfc119835c89a7284c50e8a59068e297a265ca4914960d0c5c044c388620b4a260c48b08fe2262231c80508fa1fd2216c47f11c910ae2d7860287cb0f942a4883c87cb11543a143cd8ace303a1ccc00110490e4e69c86c512250e0624484810f8d09a6117826886330a4c14887ba84b32af429741af85fa2b32051c1f303de028c0df41ab930a06ba0d4cd5f01c100161858acc80030dcc29c80050002125c0d480fb12a624bc18285f706ca137c1f68c8e83530dcc0028001092e06a42f982310cc6100c2028bd3072506a61b984e90b9614e44e08da10702143421585331ace0c2c0d4839504b2118a000c42d00020dcc00285f70bf614e42e581ab079a0e6426a400186e6001418c800109790c661b98539143613a4439842b07ca) (q (ReplayFast.packedGroup 6 0xb4c2fc892c8007002c00181470a160b2425f80ba828f002c01182411261012e2f884c28007012c005824104f209cc0118147000624c417583ef12820d4430688d711a2079c45f414780460ffc0058241047617240a340fb82b2065c0c7850101f5012e13c804b1185074e4df87528097002c0ac81970a1214040c78241047609e4011804b0bea2ea42ad415984f215720a3c425073e00f422d40fb8ab603a6355832b003502d642480fb050100de13c855a801b15641f781d28017008c100860b001600340af856709a20f342cd85910b32167410e851304920c3c07080b7028e007464b8638801b002c1008273004602d400689ab049208742ce85970b4200dc130850e801b008c100800b016a09cc111823d0c1609e41698d3f143207ec288850f0d36279c60189cb0be60ffc511852b08b20564074800d050103a613c80fb0c8203a443a400d801a0d045d3874506de1d2a05ac27904e6008c2ad85c9016a14a412440b5840209cc00580b504f2156c2748c030a262334130c5fb028902d60118261095d002e10082790aba01741c3860b016a2f1c15480230576126402e855d0c160b4c26c84df096e12d41f583a90c8e002c15e42bb855209e41398023065a12ba0e9c4d305ad02d613c805d0aba0804139802303a6092411a82d713560c4c30582d3189e28d40fd80b5096e29020e9c27904e6074c16b875308aa1d1a0e9c23d04f2157402e83870402182c139802305760e644ea8497074a12bc13181d305f6029400682d70682197a15ec7570ec1080613c8201078e134446141ad8ace0af417e830f1ad2006c12480b714321aac0d643cf8b3e16842c9822704910f1e13c8273076b0e1416b439380f210ca19bc597078e2f6c1e7420184f2230c0118201049208d42d184230bf20b4c2cb85a3189e10fa100c33704010e3621085fb0a250e163a984570e990cde11e827904e6008c2fb85f107de230c1ff89d501be34542ad82fb1246143a17dc55b0cb1080613c88c305a609cc1008c31037d080606f89d500460ffc1698d3f047a09e413984311a2a156c0ac81b91432103c23282ff06ba311c0c141b987de19620acc213037105560ac82008047008c0aa82790c1217841528597048a0374177415580460e141c6833705f6008c12081550c1625ac1c9438d804604f418f433785f6008c19b826585d20c4c36580dd027a09942114385854a055219bc0bf063d0bee0118cd1063d0ba624f84a10625074e0e9899709bd008e0118742850320ec40988490f7e122c14c837884c309e414042218efe0f6c3c34023804609e41bf421f89160c7209dcbbb0849008e328802281ef0f741ec8792804704ec125863d0046090c11084db01ee125c2ce866d01be08cc10f82fb0ad9088607b863d04c204ee31e8221007a04ec01182e90c7a03dc110803d092e283c4088199047e10740bb8bdd17fa01741c3866d065b0e8c32c42e9844218f46df80d705d20bfc5e942e9804603dc3058c171ba20e342b78552844318f407b84970872035c4af840317a6257c2ca860b0bc2125c2cd866d0442141c02e847505ad08864af85950806167c2cd8497087208fc06b80df066e05c400d41e98ade134c5db8b8c81ef03dc0aa413b831e04a617f821e804718f4094866b04861674011813b0c16125c500855708da0dfc16b413b85ba156c17440238c7a04a412180230ad219ac16e812d8aba034207bc0f70c7902ee3a68745045a1d2a011c2430466369c01181ef01760b32011c2430466092c06f85a10b3a19ac1108d191582008c578892b03fa1572094c63d065a04a40c981850aae2ff4001838712c207a4096829b02760dfe1c28752865b04a40c9855705d317940aac6530a3104a6094863d0316064410f82df02aa18f40c58191043e0b7c330421f9ad219120aac21f031606445dd81551b7e04841228a9d1a320ba41bf4155843e062c0c88bbb09de064c11f8d5917ba14b429885cb1a0904a61da812902aa062c0c9863d01de157419680ef06a21462332c2fb06b90cb61f7832d0ccd04a61da8cdf025110e64dd8426825318f409489610b36257a094c3b50322062c31e8439025119865dd8421068f17e416a4129832603bc2ae805d0322062c0c28bbb084204a414d8347027510e631e83ef093a37121dac18b032618f40f48cad0cc2271402e838712c2199421c83b51b7e034412243b583d2064c20f823f076a15cc2e5865888730fbc21c866785f62a6432246658c7a27143324653899a194a332c6a900ba12ec3d28b8a8cc3064c2ae80ef8c1203ba32fcb4716621b8c55a465d8e921d1c222874c8cb30d4416b465781de155a236c27915a2270a1fbc03b03510f2601c8bed0b4a0f2427581988123024416643ab891e13121bec3b906f9004e00b801301c100de03a8569006e19b20a2c60b09be13641a789970796290416940379b4e00dc1d5814515821c5403f846c812318dc0488c2f07ed19561f383ee871b08c42e5826b055a08c42e5838c827720fc09d884489a7134c05a450586ae2892092c60b024a0f2c26c428184e6125c305855d0616141433684bf195200746188637050111d61ab8a4c86ab167c2ca8474869f02ac3f5400d948a0034517434993b205bc6ce811a868f0d3c1a48355068e291a1a4ca4d06922dfa265c9010956242219ec4cb0679) (ReplayFast.packedGroup 6 0x2274243889a82530fe4674406f8bf601bc211412586d6150c18341218a860cfa08cc341175d04461f684de812f037c04b40e981d22e3c1a08a5081f70c4430940e9869a0ccc52940c9973e2e5c1a18a5681770a9c0ce40b5816a0ce41a98a62816b299c1a08bac81572b140f740a78542223a04cc4f70c1d025e5dd82f681232dc40ea8aae8117181c2f0406d890a238a02ec5a10b46136c1c6404b8f36122423d8734804716dc1904009886a349c0a8400380060024305865100a209cc03f807d014e266200bc16f13b20922006cc3105a5002600482730006014403e80a700fe266400182790bf20d2446140098ca2000e0018009054a003400480031b9209dc461400d8012000c15280030046005c2bd80030046003416b804b0aba0172033c52703160644292405d8006024419e404b802e002400188c3093e0374360877c802f005c3048023000618ea00bc0170012000c07f88c2802f005c0018023001a230a00bc00900060322004c003009616741218245007200240118c33002e063c03385910b362f8421f404b8012182c001802300ba19ac02585cd04622f1c0c9806d049e18d46e0406d8ae612ba025c0090c16000c02582cf004601742e6823102b636fc335806d04de05c40458d8309d22ea40d4408b80ba19ac01185cd000608c4004806d1ba209ba036c0230cd61734118815b0c6a0ffc25789dd17da140c0cc404b80ba0024305800300460b44156806d0b9a08c40ad8dbf0cd606a431a826f130213a45f3804b096a36c2036c497095e01b46a485fc80cf04a4257405d8012182c00182d50012182c0458bc70006008c619806d0aee000c2ae805d0626019a045c0030012182c104406d892e01b2004c003057e002201ac5f50bce17cc00e846b06f9005e2ae80e88013000c011800d006a008c0ad8dbf0006005c01a866b0116062c00480231b7e0ffc332817c8117008c01a815b1b7e19ac00185cd0462022c31a8a190351022e1ff80d70791012e118851c806f2034484855f115900d64618009000605a40018009006a156c06b83e7076900d60118035006e157406884ef175100de49b823f0c3900d612184d1025900260018023001a00240ad8dbf0006008c00b83ef0012008c01a855b06a208c44ee866b004617341188003006e025c0d28841107608b4421403784d626041664035804600240ad8dbf0006005c11884ef13b90026001802300120036304863a8013230c00180370012092c2ad8245046a022c01a82d68013000c00488950096091406882450496008c1ff855d0a12109c09085f9001a0b42025c0d70ae2008a01ac3ef0679002600488c2801b08d401a833680130fbc0018037049600340c982d701ee0022006c003048a08d4125804b0ab60034045cbd31b4217ec470404b80060914068824b00460ffc2ae8509068e109a01bc0370b2e008c06b8560806f000c121803703260ed201bc0030486035c06f802304c6156c1f7800d17a60bfc0f4401784620d7a001c02304e6000c02585f50bce16442f8859b09b2005c04c40038006008c01b804b055202ac30584a109be136405a84b7011502ae01b800300960aa43058023055e055430584a109be13641d4808b8962118c08a899480db137c26c80ab00cb0f2c1f94037800600dc025849b0c162804139849b0289012e00182790046304446140378006099413c855d00d9000e139802300060b1c01b859b0b22179c00e80179a9e005c5f54037800609e4045804b017603ec01b8c0b00c900de001808b009602ec01b827904e6196207dc39d073502ee1d183a08097022c01b80030596008c02583e7035e057c1e6836d159a102c656859314322fac1d8835b18d502d61d483a70e21022e01b8279004603ec04581110476065c0c78193017602d2088c08b022203ec01b8003059609e41398023023217ec2b484df024a0e4c4614125847a300c30e80b48117044407d8037000609cc011808b0bf604640c9834e82330f3c2874111806e044426987428223008c139803701f604440c9834f000504461e7851081f700dc13c8273004603ec120804b062626ac0dc40fb84e6008c07d810f8722092207dc037000609e4139804b0626107c32c808b824a0fba025c06d006f09e40118037047603ea01bc273006e09242cb8529004500de0ac8279004608f401b821d035a0564011827900060b2c11e80371806156c29a88cd0bf60d3c26f88c2806f18742ad400b8b92089a001c2790016090401b80030af20e1c0028111091a186408c87cc8007000c005824104f2008c025893700cb057c461404b84f20194169860b0006002c120804a80cb00dc001800b048209e41398023059201941548bc705ae061c02e84991356137c26c83a3075212dc258810f011501960058003048209e4025c023142e230a01bc00b04e605640cb8193006e17c4169804b186201920a3c35714561412074c05d070d01b613c827300ba141416b4037801605640c78197004608ec01b4003801603a40c9802304f208ec0cb806d0096063c05d8147016a000c30582d304e6265c15c86371471051e011800b047603a40cb818f032601b40258037817600da074c2790006182c169805d0536074a045cbcd01160d34501400384f2000c46140bb89d203a205ac35101690036507800c8007008c00582410006)))) (q (q (ReplayFast.packedGroup 6 0x14f43a84097812e214a051c09710b90276438809798820794657408f8ba20022025c0f102f500ce019804a80bb1e3c224879080870d6426a403f81760a341918166805300a401f860101f2016403a8043000619ac11083591a820172021c029007e016403a80f90c02174409782310e1e33b404780430a9a172c38a8315063e166c16f809680871744014803f025e023c118870f00b201d403b80f90c0215a4002855b139a0d6468186fb0df231445e0804307be362c04b80a3030602740db8cd50281028e4c281a7049902762e681830386135c21b82b504e1025e2e685a5087e096c00e408f846233b402c807500ee12840318105047e07dc2ff8133040a1c3411581e3004a01f4551404b84d202aa01fc029007e01d427685a10492174427485930b320104025866b0146057c02ec45312ca0502025c569035609240f480a3009609c405b80e100661604232403f805200fc0018623043a15a418483030156369c10381cc807f174401489b3007615a401f85990b42164c274892309da089c05b812f0356028c138804b8d9a325c37f829e807f174401489b30d36012c2a689d900ba134407d82ff083a0dec0978ca90cc6007401f86cd037e10c202ec9b313b207a410e8c030b96098c2c7894b003a325c01f829e809700a42e889b30076001411381e9043a038405b809d0b5e174c37c8bc1008717442048c830eed00a6014866b006f001439e88ff0e8100a602580290c021744002812f000612cc10985f7049200dc02e89a9008501762a6821506cd01662d084eb09da05d202bc29106f1012e00285af0ba61bec628808e8053012c27480570b9600a4118805d00b212ca02ec0570cd600a4025825709d208c400285d1063e0f7c02e404b80ae19ac12b8029000a04a42e68379070210f4025408f8e7a07fc3a8405d80960de2014c05704621344014805d0b9613a4479854d072a144c2f985f70bf6187403284cc80bb00a42e8805700ba19ac118824901be035c268800504ae023c4918512811f16bc33585f71a060de437c813f178211040aa860280bb08c412480df01ae248c04b402980ae0c146ce84d10cd608c42e880290b9613a41048ca900ba023a014c305000a340c37c8bc10df6314402b866b04ae13442e882250ab615bc1bc851709ce25ec2b18b5d00522de204bc55b0a21023e29f89b280bb0074114862680af1744002800909a204bc0018585047e16640af831907020de2004c00900ae0c6402e83790a86169c4168a370f91017623b84690a461c4c175817d0a7a145a02bc009025e015c088405982ca17cc0d4824880af000c1ff830513aa24cc0be838d00ba164c06340098ea6016402b800900b204bc00185a304660bdc0594059801204bc08885a1046a08cc00189cd0b460e32004c7530012044201bcd0b191e33f403f8998801327543a98037049200240708d2f0006059402bc469063204841bc40378492002401b8059024a038c0a28369012e023c405873b049e1dcc14486af0c9616a4486805711d9025e158827b044a025a092c009049200dc02c8d2f011e02ce18c813f0249023e30581ae80b3023c02c40978166225c5b6408f8a9a14e41bf828080b323cc17f837a806f016404780e3044600dc40688070fbe20043fb85a9054e1de201bc0370b52025c4528389114d025e16287b0806f00dc45689090996160c153810108cd023e004824900b234bc06f8abd0006056c18c85af011e1304216822f0a86174c37d86f90d0e1a0c1438251036e066c0c18097027d056e18c808f054e1302047c5af06e6033202cc0091a5e000c30882428013173c0048249011e0444071805903f504462d7800508d2074a047c5e702b50026088808f027e007c1278009060e0692088c2490b9e05a4063c0df1a5e248c00183050a2617cc2fb85a5035a2eec4f781c9188e0b4a047c0c702221d4c00f85af011d0446697860b018e092406f84970222125c2aa801f070e34da063c0c702d306740d240c79a5e000c14e824901be031c182809712463314289819b0366020c04384c5184e0f5c18c82a503aa088c0b484e70a421a84374857c854b169c2d780cd0ba61bec37e83b2853b0a7410e81ca853b34bc00181b7018e0c640d285af019a174c37d8c5119aa145a137c70d08de0092130c81d0902205a051c569002a098469180a284c30054232826104d3105c0df42638ace13a41fb851284c307bc0f6856900661032088c11113b108fe2b3823f0a1d093e0dc8760836306c43a9424b87b61d12122c29708e108fe625855a845b08cc30d42278326188c2ad81d88447088c403847d0fed088e245847f11cd08862a6887284271534068420989d203ec1ca420189ca139c43841fb83aa21d4417886510be139c11783fb0b561bba0f4c27b0aed05760ae829c83ab075445285bd115d07562df85c11205023e04781d3863203320dcc75d089a1d6a0d8c65b0e9906be2b684be835b30140d9821305a50446088804882d3038c0b441a581c6208443487cd08fe21a43e68865105e09a442a419d811e0f9400281b1139105f64ea857082e3343430b4169901e240c48588af11de09a4445415b86f623741e14159838a137a07bc0f70441019626c8d2900ca137a0aac2a10b6504a62e88777139215fc0948c8282a30f5c1d741458802124406e83be825b) (q (ReplayFast.packedGroup 6 0x1364032853f05c6128c23985ad01fa01041f887508083032c40987bf024e20ea00ac003048208f4009827b002a17dc30385db0bae143c17084ed06ba0bba00ac03b0482000c13d80151806159c4a480338bb213fc0d440159b3a0bfc185841f0bfa0b8c1a8837b1bc20b9c0554013806607ac009800304f60054020806900ea2a6c1f784ad122501060b7856f000601d411281eb04f60d1402080698c0e0bba020c16f032e045c03a8003153601a4158828d17362b6c5b98b9314ae2c4c04f80b1019d00ce00a816f0006056c2b78003002601d400a8197031e04ec13d821705620a3450382ef0222263c303807f08d10056009800302d601e41588015009a05542b782b1051a2b6c5c9841910790056001827b0492168428985fb0029004e001827b04822764056801301ba2a6c06980d900b2077c28985fb002a25340ad82250ade204c158828d16e62d6c0ee8ab0802b376c1774013800609ec12080ad13b2004c02083ef09a2159c00a85fd074e04cc0ad8032815b17dc2ed85148083004c12089d9000609ec1a2803300820bba019c0ad0a72000c0a740138482000c13d8607015a1764019807f002607142b4846503e6081438640138c0e000c0ac89d9044a004c0adc2b102ab208c07440138c0e01fc2b78013102501fe2b38bc4802700544b78013091e13641e583f300fe0adc0e3815482b3125c32186a900c900ce001827b0482181c05689d91bc200541a281590ad22f1c0194159800609ec303815b048217640ac415b863625ba0acc813000608942b78013091e376a009c013082205fc1588155851a267c5b4414f97f6053a0a9c73d07c61d020a6c1bb026d02ae3c587830f0a02ac3bf41018f0a1cb4080814c82a31c9c1f1872a80f301e42144075927a064c2d08074829f20c40d08812829b1d943c3877502ba1cb206ac78901aa1e2a025c001137d00e660c8039031e012c16c41458a96177a0a0c70d139d04fe39e821b0e81026e2e382311832026c0c7870e826715a40fa404b8b3e166427585cd1ace012c00d40619b860b3464282ab00c104be2f3849303f904b61ff89d68117171c04541298a8226f2092c4a10ace3492090c5a91b6d046e437848110bd03d611880f51832026c0c5870e8113022442c847b10cd022623c885680e30c940388c5a80c3018404441118b6e16e443141079066120441b40f58462043c0838247030e360461486eb04da020c07a410f84621c3c60c80d901a607846c04107802a026e04d8d830676360204dc26d04d6026c0b140fb8e9a1d24225874281d71d14179874681b70a8407540d58f061e1c04ec5a90139017602e80d5061a036c21440f98db20c5c21240eb8dca33a204ec5bd0952324a036c62f00d9023e392847f0e9501b604e808f00d9007645d801c815302a41dc40e18b3a2bf2063c4871171007645b847911710026002801d018e002200ec5d1015e03ac07c800301e2040c07c80630942000c4b58133106a00742f880e100ce0bd44498a0d087500762b584a112ae007207cc0630ad6000c3058bc70bfe041a078c4a101ba083200ecafd17a2336400e8153088503ae00180eb0c160f4a075cd030df602bc00183e90d0e17443ac805308a5038e301832102a21c6a061c67d0186356401240e18ad612843888241020902be0978005015e038468186290e01038668186fb015e0e0c2d480e100060cbc0758d030df616a407184851b69038e2d789771a061c0430f86fb18a21c7465b857d05b6027c1e086910d91038668186fb0d0e038402987bc81c326a43e740af800a02bc063c185187502be0638029015e148c0704033806607d2057c0af018f002429b40af8e8a02bc09f80e0815f031c07080af0002340c37d86d108fa122c11887c501c614f427c84e1072a172c28b40e385d63032063c0c7015d038605980ae818f11a4059c00106f102be004812e81570ff40a740a389c6147a04ec62f0a35025e1188390811f11e4316408d832603e2020c193008101ce0c981d880bb100c0cf405780e602ba010c2b1004101562d48a3a803f13c41c5400d817e0952004c0050006007c004814300aa340c37d86f9178231442d783bd00b9002600f8d030df6314436887010cd6002402b808d0b0e07c465b8bef05d617dc2fd8219036e046c0f6800d037d023668186f917821bec62885af0ff601761bc860304fa2fba02bc0570432340c380861f18c9015e3058d030df63144004805d092e04ac0ac805703d901763058d030e02187c37d8c510da219ac04781ef03da17ec04b84e50b0e023402e409782b2043a047cc5100af06dc5f740558c16366a00fc0290e9d00263358005003e00240018055028605f402b85a71a061bec04780971576189204bc84f043e1f1a047c17d0371015e2d780290b4e174c37d875f00ae2aec3e4405791d211741bc4055801201541de83790522023a02ac009077a00a402b881e801317440048097011e015468186fb08d20c74392408f902a023c40b40978052207c014809700ae04b4153814c812f00a41e8843506f1023e68186fb05e6121c20d8d570196043a00fc0290ba2007c0478029012e000c0a1813f1a060de4380861f0e7a0a643e487c70f821f2c4f081db098d025e04785d10013017c004408f8052174400f825f0052340c380861f011e0274051809705e6) (ReplayFast.packedGroup 6 0x16ec117803b01c601a429c853b036e0d8c0fb89cf0b860644682825880eb0e041de806700e7209c240882a80cf018c08585e70b8e0bb4118827503161acc0338377112501be45880c7116901b627285ed0e3e16240fc403b8076082c061403b820a05cc4e740358b8e09d431d80f48037018c02c896b05ca02e400d8afd0c6204946c98c6f0106021401a81cd0281006e036801b0be225ac17280b900c601bc01d82fd0662224c46e8c7912d901be4b582e5017201640828073020a0814172801b0be201641378cf2803725ac17280b900de18142ea801a80e7342408a406f80da25ac17280b900c600ec17e8331112631e408a406d92d60b9405c805900c607dc4e7803b1a120cc408a4059811a006c2a880028037018c2b4819302da01dc046846503ee016428980d906060bf4001855b003601cc11681791a9a17fc11c8d7c804b0f84012406b800a26fa034c2870cfe1c8c1c781f880cb170c65c402d8936179c40c84b1005a135202dc5c3028901360c98028808309d4008403f800a30e201ec005196d00ee0ca818d0035008621f843b080e2fda00fc24901a209242a78097002100662288746802f227c24088aa802b16a42678cfb0c7e0bac0c286710ac9004e22287488023000c00882b10b3a004c1588dcd13b2185422f8007085e02ea009c24902de208c22f4011800609ec00885c30026005c00a84e90a96008411d801f0b4a17e400c81308043152c02040158026000c13d80170022008409e803b0b86016c01e8015033207840bb85328077127c2ed85fd027a34846688403007a00ec18b4021800609ec00885c3004208ec4ba802100060ac40b780748043000c008803f0026005c001827b0bb6008417482650bfa00ee1d681368043000c0098017049201b43a1825302a9007e2e183550345005e009800304f600442e18017003e17742fc802106aa108a010c00304f600442e1803b003f005c11d800304f6004400985db009a007c4a080651282000c2a5816f0b8601a401e82e1062e03e427987051b7a101458b83ad0746044c25d87a50562208c010809116cd01a609c864880cb000c032404d800609ec2ed80110a96005c009801f179202542018497007a17f418b83a31bc1007e001827b0022152c00b816f0562007c1ea8c9f0e8603a405d8447014d007e001827b0022152c00b823b02de170c0c886ed0006056c3a140178026000c13d80110b86005c2ee85f90c0e09242d1842305dd005e0018017003e09ec2ed801304a60bbc001894100de1c1425d83ef10461e9407b8b98802f000c13d804d000609ec00f8013046a168c2ed80110a9614e412980690e8601ac2fd856d09be0f5c1cb83a9021a208c00b406b800604ac29c85fd16c21264062831310460d141eb806b002d01a6095854b000601a4189807582aa1d0a00fc0130491005e4c381508027004c06e800304f600442e180170075004e4ec8241047a000c13d80110b86005c2ee85f70bf2181c50d8075003e16941ca841d028e004a03ac011000600fe13d85c30075005e001827b002208f4120803f0b861d0c4ea80df157a169420e8016807f000c13d8011047a00fa039c0871a7500fe2a585c30e86080c00bc9d90006056a008c0030022167400b82b108be00fc0034065841e040202ec08f064d0136028804d00fa020426b83ab1bb5005611d803d03160ba4132805d15fa175c3764011802a00440398d9d0aae000c13d874300ea01e44b58065062501e62ab8d9d00ea0ba41a886c5026d01d6174823d01ba080c18985d712ae0e8c1a84073802a00442ab807302de051c00a801100e6000c0c28845104a20c442382a3186d01ce3a1806d0aae051a036c9d9037601440a6824900fa12546ae4065823e03ea00ac0110e86019400a40698c0e2f1a032c5571b3a06242b7811914d100ce39284890e8d004e15884bb05ce0a340098b59172202645ce401580220054019816f0aae051c3a1405b884a10a42ca85f90bb900ee03485dc806718cc001827b05de155c30385dd0b2e092200ac011000609ec00a803300d227642ab814705de0ca40018bc700b61efc4128831108e0a5c6594033802227641208557000609ec35480330c0e12ec0a382b1051a0b9c5c88b59173a260c52a40338d5200544ec82410aae000c13d85dd09e616544af84bb07de0d14173803a802b27641208557000609ec01986a9002a1654604814705ce12ec01dcbfb002500ce4ec8557028e0ca410b87bf107a20944188847091232ca00ac00313b2257c3548421093a01b41f78345042e0352009cb3f166a290c4c18b4e8023004400a80bf0026000c13d803b0082142c019404180b209242878597197500ee05f800304f60b8c019c94305dd004600a80bf0026000c13d8241007602346ce801103960194019403b807608f42ec85db15361c52019c2b1044a15bc146881316b62da40e88b72802b004c6ce80150082064c2b481b5043a07d405280330e85010600180131b3a1d0c0208065856215bc41180c88083004c29c80031b3a1d0c01983d71046054a019c56f01690056009800304f6090400a8569008200cc0348948806700ec019404180e6107c2ed8a00802b004c120823d000609ec00a80410c0e176c32a80d705dd01060208c030ace27f2020c3d700760bac18580d7083a107c1f789230bfa))) (q (q (ReplayFast.packedGroup 6 0x1d3c2a282a30b760044303874d07ba0c82008c0070e8618ec3a4844b0e9a195c5fe400f84ea1cfc000804100061d043928005000e1d3c2d482a30b7609143a684970c0e0e6402e400180220004007875304f209d439f80070e9e1d0439280050b5232cc0138751183a2fea007c011000a001c3a780b3015d000600880070e9e005c3a980af0002003a00bc0070e9e006c00b854f0b461d4460f80390e89005e00d8d01002d006e00280070e9e178c5fe8be30e921d3404e8750802f0014003874f0b52153c0b88750801f003c008c7250916023c4a88744801f16bc0668005800e1d3c00b800f0e8e00443a980051a061bec368801b028614bc66880dd0476011a008c017001e1d1c00e87250a5e09e4008401d803a1d140078747000e1d3c01582970e921d0402580490ea1007600b800f0e8e0c04668801b85261c92007c00f000e1d3c00d853b0ea1006e00780050ea6012c008400f882617b4003874f001e1d4c00d80eb08921d2468186fb0da2106c06580970775006e00d82910e79006e00787530ad6001c2ba874e801f004420980070e9e341c3048277009609e43a4873f0ea204441fd84e305220a4c117873d0e4a17ac02a818501d603841214007801e001c00bc00300230a3c3a0400f800e005c0078753009a1cf414a87410c1600146cd400f8aa2001c2f28741052e0a54392808d0e79001e008800f0e92001c3a9801708921d1c497830512be02f42018bd3005100460038753009a000c01b400780361d142b380170932312400e8743001e1d242dc8607002214e42a587510646001c00b8567178e0aa439e80db0e81004600b8c490c0e008c008805a80471d243a18751064615042b78bae8037005c303800f0e92006c3a385ab088e121c3a1864d0aa21c6c5fe85dd0b8e1cfc63a80308037005c2dc860700ae1d0c1ec801b07e21d442e1854b1811006e00b84971a65003e00b800f0c5601ec3a1874507b2006c3a98dcb0a72152c3a885b70046301c15384a3025a1cfa00dc017095e0bfc03d8745074a18ac0278743135600a42a485090a06340c1c387010142187c2e481290ea1003e007874700361d1424384bd0ea5006e0078753000a005c1bc803d00d600cc10c829b00360abc09f400f8e8e16ac00780170c0e1d1c243803308f61d14016874a801f005c6e5854b0ea2003c3a1804307ae0f643a28499078a128c2db8c928087005c6e58539132500ae14b802a80331cf414881bd0302163449040178e9a005c3a380130e9a010c0078743002e0062015cd070e81005e02180570e861d34225874900f61d1424180f707de005c0158d070e7e1c943a08bfb052e0a8c4d086bc80871d3402181b1070a1d0c5d284dd0bf61d2c4e08751094e014438d8c5480a3010c3a687530b4e013405f872515761cf2021c25f0ea500e602487490a760e0c27180430e9a092c0498c5b05d60dbc01c4043870613d430384971b9612bc0ab804305d612c40f3874a809314ec27180490c0e01443a586a905d613e404986cf07ae2f0414280ec80a311f41fe84ab04ba315438d86d10d26052c073404987061d3412580490e96129412e40498d520bac04940398d521d2a018c2790e8100be1b8805e802309d460e8dcb002100ae0f5860101fe142413a8241002224b42fc81c0803b00ac0288d9d0151005e00b8c17046209d400e854b0be200e412140258e361182007c551001d002e250856b001500860de806c803b09d4032809a802f171c67a400f838217142f88017001e102c6e080b701821694124850306c1005e6e585c5038217dc00b801d1432008408e850c803b178c0e085f7002e0074017804900fa09d4079401d8a2a143c1848922802f372c2e281c10bee17c400b836506120c0c1b383cb07ea00844e68923086e2fb4287401786ca0be40e085f718d62f4c287400b89ca018c56383d700e1002600580090bda041c10d82a1037a01a42c489fe80130ef401880250012172c04483810016073c1398231183208441ef810e8013005c0048031003a13ea018c0250b0a000a012c017004a25941b1402580e6005c000800b06c616c42e986fb18a207fa00ec00b054e005c215871b0d0e014a00bc11b077a09e413b800b037a000c1db84770112179c4b185670bda01cc100822f03f20a6c13f400b870200741de803b04c201642b5800b002e00c422780010ae9005e1c08261077a00ec00b8087010a12e41ba80251181005e1c0801d04c20ef400582730ad60b9403081091b61002e005801d07020ef41308059007600c4004844e80170074033800909ca00ec00b82a7045e16ec2f485ed001603f467586890cfe1a9439184151826132447d400b87020ef41308063007611dc09a8103080e2634005836913a221d2033c01d07020ef413080590e9d00ee01d8260809709e4077403b877a00740978088803b00ec0258075003a019c37c8bc100de220c2d782a10c05019e6818882803b00ec025856b0702019c01d804b00ee00742f3856b05660e0203bc03b009617b41c080751a060a8437d87030d0e1a3c17282c1043203f414589ce80eb0e0400288830ad6019e01885e70565012e01d806710fe0a842da804b0c41019e4428481111100ee130808907020ef400d803b00ce120442d4067803621aa01dc381077a11dc033882300ea018c085856b0bda) (ReplayFast.packedGroup 4 0x1d4200fc005000e1d3c2d486170d3a1d1c07586dd01ca1d0c60e875080071d14001874100360014003874f02421c6c00f827518ea1cfa00fc005000e1d3c2d487450906185c34e801b0002007c3a48c110e8e28fc29c85e2803f0014003874f0e8a0484012400380360004001801d04f2341c297865c8027004c000401b800e1d3c00080050b521d4c2a18d030df61bf436881210c9a36bc3a68477090e1d2c3a380dd0802011401784fd1365004e243847d0e8e003e6e3874a800300043a3800f00361d3400f8d070025008e693873c803f006c3a68725000a00043a381230d2a0b0c3a0401b801e006c00e8740801f001c3a78001006600140078752803b182c003874f04f2012c3a882dd030a058200dc0070e9e00040198747000a00443a986070036170c60e874305e2111c3a48c33182e005c2d4864f0ce62fc414181850b1626d400f401b800200cc0088753000e1d3c00285a90ea200d4659873e802f14e46044011800e1d3c002800f8a860de2000c725000a001c3a785a900021d0c0018741001e151c05782310b5e340c38086fd0cde0cd4133808f0e9a179c200834b0e92028c3a882370cee0d744a0400f80021c943a9800f0022022c3a684850e860014003874f0b5215141ee899280231d4c007800100061d0439f8743000e)) (q (ReplayFast.packedGroup 3 0x1d4c00782ed0e7e00240068003000e1d3c00285a90e82139400a85ef0e7a19fc51e400f80120034003874f000a061467d400b80220026005874d0002002423c800e801b001c3a785430ea614ec3a8804b0e8215143a1853900161d340018001000a16a400681cf01e200ec326871b08c231d43a48cf70e7d0036003874f0a861d4c29d875100961d042d4873d0542008400c400b800e1d3c006800b0a76005c2e187508017003400e87410006001c3a7800100160a8439e802103ad0036003874f09ca000c00087530a8616bc005803f02921cf2001c001000e1d3c3a2801b00061d34009801f01ba00e408f800d0a9e) (ReplayFast.packedGroup 1 0x3874f0002000c004800b0ea6003c00282790c12012c121875101c2008a002c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24690 : (runProg 6 (evenMask 217) (s24690,get4 s24690 0) p24690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h80 h84 h90 h93 h94 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24690 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5027,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1143 7),Z6584,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2115 121),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),Z5239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1458 29),Z6895,(R u29 Z1458 29),(R u29 Z1458 29)⟩,(R u62 Z2360 62),Z3550⟩,⟨⟨(R u29 Z609 29),Z5805,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1749,Z7242,Z1749,Z1749⟩,Z2590,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z6256 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7749 u28 28) u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5071 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1222,Z6684,Z1222,Z1222⟩,(R (R Z2183 u108 108) u122 122),Z3341⟩,⟨⟨(R u71 Z361 71),Z5473,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6941 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u126 Z2394 126),Z3645⟩,⟨⟨Z663,Z5976,Z663,Z663⟩,⟨Z1771,(R Z7286 u55 55),Z1771,Z1771⟩,(R Z2635 u55 55),Z3885⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6329 u80 80),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1961,(R Z7798 u99 99),Z1961,Z1961⟩,(R u121 Z2962 121),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5130 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u90 Z1328 90),Z6777,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2240 u99 99) u108 108),Z3388⟩,⟨⟨(R u65 Z427 65),Z5663,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7046 u99 99),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2451 u127 127),Z3735⟩,⟨⟨(R u7 Z714 7),Z6056,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1827 44),(R Z7466 u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2672 56),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6416,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u7 Z1986 7),(R u57 Z3034 57),(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,(R (R Z5157 u20 20) u84 84),Z289,Z289⟩,⟨Z1376,(R Z6867 u99 99),Z1376,Z1376⟩,Z2306,Z3449⟩,⟨⟨(R Z488 u76 76),Z5715,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1694 65),(R Z7153 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3806⟩,⟨⟨(R Z780 u12 12),Z6172,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z7622 u55 55),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z6492 u55 55),Z1105,Z1105⟩,Z2057,(R (R Z3120 u108 108) u122 122),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5036,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1163 71),(R Z6600 u55 55),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2123 121),(R u126 Z3303 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5296,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z6900 u55 55),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,(R u62 Z2367 62),Z3593⟩,⟨⟨Z629,Z5826,Z629,Z629⟩,⟨Z1754,(R Z7252 u28 28),Z1754,Z1754⟩,Z2602,Z3873⟩,⟨⟨(R Z887 u20 20),Z6272,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,(R (R Z7762 u28 28) u55 55),Z1928,Z1928⟩,(R u57 Z2941 57),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5094 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1232 u120 120),Z6713,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2188 u108 108) u122 122),Z3355⟩,⟨⟨(R u71 Z367 71),Z5488,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6983,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u63 Z2407 63),Z3661⟩,⟨⟨Z683,(R Z5992 u28 28),Z683,Z683⟩,⟨(R Z1789 u3 3),(R Z7302 u80 80),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2652,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z958,(R (R Z6348 u55 55) u80 80),Z958,Z958⟩,⟨Z1966,(R (R Z7822 u55 55) u99 99),Z1966,Z1966⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5136 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z6841 u28 28) u99 99),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u44 Z2245 44),Z3415⟩,⟨⟨Z436,Z5672,Z436,Z436⟩,⟨Z1639,(R Z7061 u99 99),Z1639,Z1639⟩,(R u44 Z2455 44),Z3754⟩,⟨⟨(R u7 Z722 7),(R Z6076 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R Z7474 u80 80),Z1831,Z1831⟩,(R u56 Z2683 56),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6432,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u71 Z2007 71),(R u121 Z3058 121),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5170 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1387,(R Z6883 u55 55),Z1387,Z1387⟩,(R Z2320 u61 61),Z3471⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5732,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1706 u99 99),(R Z7166 u55 55),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2535 121),Z3828⟩,⟨⟨Z811,Z6192,Z811,Z811⟩,⟨Z1871,(R Z7659 u55 55),Z1871,Z1871⟩,(R u126 Z2816 126),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z1115,Z6516,Z1115,Z1115⟩,Z2069,(R u62 Z3189 62),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5060 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),(R Z6636 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2131,Z3318⟩,⟨⟨(R u7 Z337 7),Z5434,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6911,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u126 Z2380 126),Z3613⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5874,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1758,Z7263,Z1758,Z1758⟩,(R Z2610 u122 122),Z3877⟩,⟨⟨(R u90 Z907 90),(R Z6292 u55 55),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1950 u54 54),Z7773,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u121 Z2954 121),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5115 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6731,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2200,Z3373⟩,⟨⟨(R u1 Z389 1),Z5598,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7008 u55 55),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2428,Z3675⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6012,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1819,(R Z7381 u99 99),Z1819,Z1819⟩,(R Z2662 u99 99),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6368,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1972,(R Z7842 u55 55),Z1972,Z1972⟩,(R u57 Z3020 57),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5142 u20 20) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1363 u28 28),Z6848,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u44 Z2253 44),Z3425⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5685,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7075 u80 80) u99 99),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u44 Z2467 44),Z3776⟩,⟨⟨(R u71 Z745 71),(R Z6112 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1835 44),(R (R Z7488 u55 55) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2706,(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1077,(R Z6456 u28 28),Z1077,Z1077⟩,(R u71 Z2019 71),Z3071,Z4924⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5178 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1393,Z6887,Z1393,Z1393⟩,Z2342,Z3498⟩,⟨⟨Z535,Z5754,Z535,Z535⟩,⟨Z1726,(R Z7181 u99 99),Z1726,Z1726⟩,(R u121 Z2548 121),Z3835⟩,⟨⟨(R u65 Z840 65),Z6216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z7702,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),(R Z6548 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2078,(R u126 Z3195 126),Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5064 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z6656,Z1182,Z1182⟩,(R u44 Z2151 44),Z3322⟩,⟨⟨(R u7 Z341 7),Z5456,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1520 62),(R Z6925 u99 99),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2388 126),Z3619⟩,⟨⟨Z653,Z5960,Z653,Z653⟩,⟨Z1762,(R Z7276 u99 99),Z1762,Z1762⟩,Z2623,Z3881⟩,⟨⟨(R Z913 u84 84),(R (R Z6312 u28 28) u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z7788,Z1954,Z1954⟩,(R u121 Z2958 121),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5125 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),Z6748,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2236 u99 99) u108 108),Z3382⟩,⟨⟨(R u65 Z418 65),Z5610,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7030 u55 55),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2438,Z3713⟩,⟨⟨Z705,Z6029,Z705,Z705⟩,⟨(R u44 Z1823 44),(R (R Z7448 u28 28) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2666,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1024,(R Z6400 u55 55),Z1024,Z1024⟩,Z1976,(R u63 (R u57 Z3030 57) 63),(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5150 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1372,(R Z6856 u99 99),Z1372,Z1372⟩,(R u44 (R Z2264 u12 12) 44),Z3441⟩,⟨⟨(R u90 Z483 90),Z5700,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),(R Z7132 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2503 u80 80) u108 108),Z3789⟩,⟨⟨(R u71 Z751 71),(R Z6144 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1856,Z7536,Z1856,Z1856⟩,(R Z2716 u84 84),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1082,Z6472,Z1082,Z1082⟩,(R u56 Z2042 56),Z3106,Z4935⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1433 90),(R Z6891 u28 28),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u62 Z2351 62),Z3506⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5768,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1741,(R Z7193 u80 80),Z1741,Z1741⟩,(R Z2581 u54 54),Z3858⟩,⟨⟨(R u65 Z849 65),Z6240,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),(R Z7732 u55 55),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6568 u28 28) u55 55),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2082 u120 120),(R u126 Z3202 126),Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5029,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),Z6592,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2117 121),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),Z5240,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u29 Z1461 29),Z6896,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u62 Z2362 62),Z3572⟩,⟨⟨(R u29 Z615 29),Z5809,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1750,Z7243,Z1750,Z1750⟩,Z2596,Z3864⟩,⟨⟨Z859,Z6260,Z859,Z859⟩,⟨Z1924,(R (R Z7752 u28 28) u99 99),Z1924,Z1924⟩,(R u57 Z2936 57),(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5089 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),(R Z6688 u55 55),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2185 u108 108) u122 122),Z3351⟩,⟨⟨(R u71 Z363 71),Z5476,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1560 63),Z6950,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2401,Z3647⟩,⟨⟨Z666,Z5980,Z666,Z666⟩,⟨Z1773,(R Z7292 u55 55),Z1773,Z1773⟩,Z2643,Z3886⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6332 u80 80),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1962,(R Z7801 u99 99),Z1962,Z1962⟩,(R u121 Z2963 121),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5131 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6790 u80 80),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R Z2241 u99 99),Z3390⟩,⟨⟨(R u65 Z428 65),Z5665,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7048,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2452 u127 127),Z3738⟩,⟨⟨(R u7 Z716 7),Z6060,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R (R Z7468 u80 80) u99 99),Z1828,Z1828⟩,(R u56 Z2677 56),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1050,Z6420,Z1050,Z1050⟩,(R u7 Z1990 7),(R u121 Z3046 121),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5160 u20 20) u84 84),Z293,Z293⟩,⟨Z1378,(R (R Z6868 u55 55) u99 99),Z1378,Z1378⟩,Z2310,Z3455⟩,⟨⟨Z493,Z5725,Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z7155 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨Z782,(R Z6176 u80 80),Z782,Z782⟩,⟨(R Z1867 u99 99),Z7641,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1108,Z6500,Z1108,Z1108⟩,Z2058,(R (R Z3121 u108 108) u122 122),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5040,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),Z6620,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2125 121),(R u126 Z3306 126)⟩,⟨⟨Z334,Z5305,Z334,Z334⟩,⟨(R (R u29 Z1471 29) u61 61),Z6906,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,(R u62 Z2368 62),Z3594⟩,⟨⟨Z632,Z5830,Z632,Z632⟩,⟨Z1755,(R Z7255 u28 28),Z1755,Z1755⟩,Z2605,Z3874⟩,⟨⟨(R u90 Z895 90),Z6276,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1931,(R Z7766 u28 28),Z1931,Z1931⟩,(R u57 Z2945 57),(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5095 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6715,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2189,Z3357⟩,⟨⟨(R u71 Z370 71),Z5492,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,Z6990,Z1584,Z1584⟩,(R u63 Z2413 63),Z3663⟩,⟨⟨Z685,Z5996,Z685,Z685⟩,⟨(R Z1790 u3 3),(R Z7304 u80 80),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2657,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z961,Z6352,Z961,Z961⟩,⟨Z1968,(R Z7825 u99 99),Z1968,Z1968⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5138 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6843 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u44 Z2247 44),Z3417⟩,⟨⟨Z440,Z5673,Z440,Z440⟩,⟨Z1650,Z7063,Z1650,Z1650⟩,(R u44 Z2459 44),Z3756⟩,⟨⟨(R u7 Z723 7),Z6084,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1832 44),(R Z7481 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2694,(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6440,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u71 Z2012 71),(R u121 Z3059 121),(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5172 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1389,Z6884,Z1389,Z1389⟩,Z2334,Z3472⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5736,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1712,(R Z7173 u80 80),Z1712,Z1712⟩,(R u121 Z2541 121),Z3829⟩,⟨⟨(R u1 Z814 1),Z6200,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,Z7680,Z1873,Z1873⟩,(R u126 Z2818 126),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z1121,Z6524,Z1121,Z1121⟩,Z2071,(R u62 Z3190 62),Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5061 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R Z6644 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2136,Z3319⟩,⟨⟨(R u7 Z338 7),Z5435,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6912,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u126 Z2382 126),Z3614⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5890,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1759,(R Z7264 u55 55),Z1759,Z1759⟩,(R Z2611 u122 122),Z3878⟩,⟨⟨(R u90 Z908 90),(R Z6296 u80 80),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1951,(R Z7775 u55 55),Z1951,Z1951⟩,(R u121 Z2955 121),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5117 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6732,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2206,Z3375⟩,⟨⟨(R u1 Z392 1),Z5600,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7016 u99 99),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2429,Z3689⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6020,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u44 Z1820 44),Z7390,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2663 u99 99),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6376 u99 99),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1973,(R Z7848 u55 55),Z1973,Z1973⟩,(R u57 Z3021 57),(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5143 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1368,(R Z6849 u99 99),Z1368,Z1368⟩,(R u44 Z2254 44),Z3427⟩,⟨⟨(R u90 Z472 90),Z5691,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z7077 u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u44 Z2472 44),Z3778⟩,⟨⟨(R u71 Z746 71),Z6120,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1836 44),Z7510,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2713 u120 120),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1078,Z6460,Z1078,Z1078⟩,(R u71 Z2023 71),(R (R Z3093 u28 28) u64 64),Z4925⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5181 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1421 90),Z6888,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2344,Z3501⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5759,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1729,Z7183,Z1729,Z1729⟩,(R Z2556 u117 117),Z3837⟩,⟨⟨(R u65 Z843 65),Z6224,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u5 5),(R Z7704 u55 55),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),(R Z6549 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2079 u120 120),(R u126 Z3197 126),Z5005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5065 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1197 56),Z6664,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2161,Z3326⟩,⟨⟨(R u7 Z342 7),Z5458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,Z6927,Z1553,Z1553⟩,(R u126 Z2390 126),Z3620⟩,⟨⟨Z654,Z5964,Z654,Z654⟩,⟨Z1763,Z7278,Z1763,Z1763⟩,Z2629,Z3882⟩,⟨⟨Z917,(R Z6316 u80 80),Z917,Z917⟩,⟨Z1955,(R Z7790 u55 55),Z1955,Z1955⟩,(R u121 Z2959 121),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5127 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1316 90),Z6762,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R Z2237 u99 99) u108 108),Z3384⟩,⟨⟨(R u65 Z421 65),Z5625,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z7037,Z1606,Z1606⟩,(R Z2448 u127 127),Z3727⟩,⟨⟨(R u7 Z707 7),Z6032,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R Z7456 u80 80),Z1824,Z1824⟩,(R u56 Z2667 56),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u53 Z1027 53),Z6404,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1977,(R u63 (R u57 Z3031 57) 63),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5151 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1373,Z6858,Z1373,Z1373⟩,(R u44 (R Z2265 u12 12) 44),Z3443⟩,⟨⟨Z484,Z5709,Z484,Z484⟩,⟨(R u1 Z1666 1),(R Z7144 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2504 u80 80),Z3801⟩,⟨⟨(R Z754 u80 80),Z6148,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1857,(R Z7538 u55 55),Z1857,Z1857⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1087,Z6476,Z1087,Z1087⟩,(R u56 Z2044 56),Z3115,Z4955⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5215,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6892,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u62 Z2354 62),Z3545⟩,⟨⟨(R Z545 u67 67),Z5772,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1743,(R Z7197 u80 80),Z1743,Z1743⟩,(R Z2582 u54 54),Z3859⟩,⟨⟨(R u65 Z851 65),Z6244,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7736 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u56 Z2897 56),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),Z6572,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2086 57),(R u126 Z3207 126),Z5014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1158 71),Z6596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z331 71),Z5275,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u29 Z1464 29),Z6898,(R u29 Z1464 29),(R u29 Z1464 29)⟩,(R u62 Z2364 62),Z3589⟩,⟨⟨(R u29 Z618 29),Z5817,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1752,Z7245,Z1752,Z1752⟩,Z2598,Z3866⟩,⟨⟨Z864,Z6264,Z864,Z864⟩,⟨Z1925,(R (R (R Z7753 u28 28) u55 55) u99 99),Z1925,Z1925⟩,(R u57 Z2939 57),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5090 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6708 u55 55),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2186 u108 108) u122 122),Z3352⟩,⟨⟨(R u71 Z364 71),Z5479,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u29 Z1564 29),Z6957,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2402,Z3649⟩,⟨⟨Z667,Z5984,Z667,Z667⟩,⟨(R Z1787 u3 3),(R Z7298 u80 80),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2646,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z943 u3 3),(R Z6340 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1963,Z7810,Z1963,Z1963⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5132 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6791 u80 80),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u44 Z2243 44),Z3412⟩,⟨⟨(R u65 Z430 65),Z5666,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7050,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2453 u127 127),Z3739⟩,⟨⟨(R u7 Z719 7),(R Z6064 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1829 44),(R (R Z7469 u80 80) u99 99),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 Z2678 56),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z6424 u99 99),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R u7 Z1992 7),(R u121 Z3047 121),(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5163 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1381,Z6876,Z1381,Z1381⟩,(R Z2316 u61 61),Z3469⟩,⟨⟨Z509,Z5726,Z509,Z509⟩,⟨(R u65 Z1703 65),Z7158,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3826⟩,⟨⟨(R Z783 u12 12),Z6184,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7647 u28 28),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z1109,(R Z6508 u99 99),Z1109,Z1109⟩,Z2061,(R (R Z3123 u108 108) u122 122),Z4983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5045,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1167 71),(R Z6628 u55 55),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2126 121),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),Z5431,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z6907 u28 28),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,Z2370,Z3595⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5841,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1756,(R (R Z7256 u28 28) u55 55),Z1756,Z1756⟩,(R Z2607 u122 122),Z3875⟩,⟨⟨Z897,Z6284,Z897,Z897⟩,⟨Z1937,(R (R Z7768 u28 28) u55 55),Z1937,Z1937⟩,(R u57 Z2946 57),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5096 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6716 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u44 Z2194 44),Z3359⟩,⟨⟨(R Z386 u80 80),Z5497,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1585,(R Z6996 u28 28),Z1585,Z1585⟩,(R u63 Z2417 63),Z3670⟩,⟨⟨Z696,(R Z6004 u99 99),Z696,Z696⟩,⟨(R Z1791 u3 3),(R Z7357 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R Z2660 u99 99),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6356,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1969,(R (R Z7826 u55 55) u99 99),Z1969,Z1969⟩,Z3018,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5140 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1341,(R Z6846 u28 28),Z1341,Z1341⟩,(R u44 Z2248 44),Z3422⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5678,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1653 u80 80) u94 94),Z7065,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u44 Z2461 44),Z3763⟩,⟨⟨(R u7 Z725 7),(R Z6100 u55 55),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1833 44),(R (R Z7482 u55 55) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2695,(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z6448 u55 55),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u71 Z2013 71),(R u121 Z3060 121),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5173 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1390,Z6885,Z1390,Z1390⟩,Z2336,Z3488⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5741,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1723,Z7177,Z1723,Z1723⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨(R u1 Z817 1),(R Z6208 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R Z7688 u28 28),Z1876,Z1876⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),(R Z6532 u55 55),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2074,(R u62 Z3193 62),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5062 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R Z6648 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 Z2137 44),Z3320⟩,⟨⟨(R u7 Z339 7),Z5438,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1515 62),Z6914,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2384 126),Z3615⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5918,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1760,Z7266,Z1760,Z1760⟩,(R Z2612 u122 122),Z3879⟩,⟨⟨Z909,(R Z6304 u80 80),Z909,Z909⟩,⟨Z1952,(R Z7777 u99 99),Z1952,Z1952⟩,(R u121 Z2956 121),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5119 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6733 u80 80),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2207,Z3376⟩,⟨⟨(R u1 Z398 1),Z5601,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7020 u99 99),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2432,Z3691⟩,⟨⟨(R Z703 u94 94),Z6024,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1821,(R Z7408 u80 80),Z1821,Z1821⟩,(R Z2664 u99 99),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),Z6380,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1974,(R u57 Z3022 57),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5146 u20 20) u84 84),Z247,Z247⟩,⟨Z1369,Z6853,Z1369,Z1369⟩,(R u44 Z2256 44),Z3428⟩,⟨⟨Z473,Z5693,Z473,Z473⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7080 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R Z2501 u108 108),Z3780⟩,⟨⟨(R u71 Z748 71),Z6124,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,Z7513,Z1837,Z1837⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z1079,Z6464,Z1079,Z1079⟩,(R Z2024 u99 99),Z3102,Z4930⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5185 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1424 90),Z6889,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2346,Z3503⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5762,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1739,Z7185,Z1739,Z1739⟩,Z2560,Z3839⟩,⟨⟨(R u65 Z845 65),(R Z6232 u55 55),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z7713 u99 99),Z1899,Z1899⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),(R Z6552 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2080 u120 120),(R u126 Z3198 126),Z5006⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5066 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1203 u20 20),(R Z6672 u55 55),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2171,Z3328⟩,⟨⟨(R u7 Z343 7),Z5467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u29 Z1554 29),(R Z6937 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u126 Z2391 126),Z3642⟩,⟨⟨Z656,Z5968,Z656,Z656⟩,⟨Z1764,Z7281,Z1764,Z1764⟩,Z2633,Z3883⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z6324 u80 80) u99 99),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1956,Z7794,Z1956,Z1956⟩,(R u121 Z2960 121),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5128 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1317 90),(R Z6764 u80 80),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2238 u108 108),Z3385⟩,⟨⟨(R u65 Z422 65),Z5653,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,(R Z7038 u80 80),Z1614,Z1614⟩,Z2449,Z3732⟩,⟨⟨(R u7 Z710 7),(R Z6044 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z7458 u80 80),Z1825,Z1825⟩,Z2668,(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6408,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R u7 Z1981 7),(R u57 Z3032 57),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5152 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1374,Z6861,Z1374,Z1374⟩,(R u44 (R Z2268 u12 12) 44),Z3445⟩,⟨⟨(R u90 Z485 90),Z5710,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1672 1),Z7150,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2505 u80 80) u108 108),Z3803⟩,⟨⟨Z774,Z6152,Z774,Z774⟩,⟨Z1860,(R Z7566 u55 55),Z1860,Z1860⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1088,Z6484,Z1088,Z1088⟩,(R u56 Z2047 56),(R (R Z3118 u108 108) u122 122),Z4958⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5235,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u29 Z1449 29),Z6893,(R u29 Z1449 29),(R u29 Z1449 29)⟩,(R u62 Z2356 62),Z3547⟩,⟨⟨Z599,Z5789,Z599,Z599⟩,⟨Z1744,(R Z7199 u80 80),Z1744,Z1744⟩,(R Z2586 u54 54),Z3860⟩,⟨⟨(R u65 Z853 65),Z6248,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7743 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z6576 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2095 57),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5034,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),(R Z6597 u55 55),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2121 121),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z332 71),Z5292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u29 Z1469 29) u61 61),Z6899,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,(R u62 Z2365 62),Z3591⟩,⟨⟨(R Z621 u5 5),Z5821,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1753,(R Z7247 u55 55),Z1753,Z1753⟩,Z2599,Z3868⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6268 u99 99),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1926,(R Z7761 u28 28),Z1926,Z1926⟩,(R u57 Z2940 57),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5092 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6712 u55 55),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2187 u122 122),Z3353⟩,⟨⟨(R u71 Z366 71),Z5486,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6980,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u63 Z2404 63),Z3651⟩,⟨⟨Z677,Z5988,Z677,Z677⟩,⟨(R Z1788 u3 3),(R (R Z7300 u80 80) u99 99),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2648,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z954,(R Z6344 u80 80),Z954,Z954⟩,⟨Z1965,(R Z7821 u99 99),Z1965,Z1965⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5133 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6840 u28 28),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u44 Z2244 44),Z3413⟩,⟨⟨(R u65 Z431 65),Z5670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,Z7059,Z1637,Z1637⟩,Z2454,Z3742⟩,⟨⟨(R u7 Z720 7),Z6068,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R (R Z7472 u80 80) u99 99),Z1830,Z1830⟩,Z2680,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6428,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u7 Z1995 7),(R u121 Z3048 121),(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5165 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1384,(R Z6877 u55 55),Z1384,Z1384⟩,(R Z2318 u61 61),Z3470⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5730,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u65 Z1704 65),Z7165,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3827⟩,⟨⟨(R Z784 u12 12),Z6188,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1869 u99 99) u108 108),Z7657,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u126 Z2815 126),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z1114,Z6512,Z1114,Z1114⟩,Z2067,(R u126 (R u121 Z3156 121) 126),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5049,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R Z6632 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2128 121),Z3317⟩,⟨⟨(R u7 Z336 7),Z5433,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6909,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u126 Z2377 126),Z3596⟩,⟨⟨(R Z647 u69 69),Z5855,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1757,Z7260,Z1757,Z1757⟩,(R Z2608 u122 122),Z3876⟩,⟨⟨(R u90 Z899 90),Z6288,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1948 u54 54),(R Z7769 u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5100 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6729,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u44 Z2198 44),Z3372⟩,⟨⟨Z387,Z5501,Z387,Z387⟩,⟨(R Z1600 u93 93),Z7006,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2423,Z3671⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6008,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1818,Z7375,Z1818,Z1818⟩,Z2661,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6360,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1971,(R (R Z7832 u55 55) u99 99),Z1971,Z1971⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5141 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1358,(R (R Z6847 u28 28) u55 55),Z1358,Z1358⟩,(R u44 Z2250 44),Z3424⟩,⟨⟨(R Z462 u12 12),Z5680,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1654 u94 94),(R Z7073 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2463,Z3775⟩,⟨⟨(R u71 Z742 71),Z6104,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,(R Z7486 u80 80),Z1834,Z1834⟩,Z2700,(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1076,Z6452,Z1076,Z1076⟩,(R u71 Z2018 71),(R Z3069 u127 127),Z4922⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5176 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,(R Z6886 u80 80),Z1391,Z1391⟩,Z2339,Z3489⟩,⟨⟨(R Z519 u3 3),Z5745,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1724,Z7179,Z1724,Z1724⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨(R u1 Z823 1),Z6212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1879 53),(R Z7692 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),(R (R Z6544 u28 28) u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2077 u120 120),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5063 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z6652 u55 55) u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 Z2147 44),Z3321⟩,⟨⟨(R u7 Z340 7),Z5441,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1516 62),Z6923,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2386 126),Z3617⟩,⟨⟨Z652,Z5956,Z652,Z652⟩,⟨Z1761,Z7267,Z1761,Z1761⟩,Z2613,Z3880⟩,⟨⟨(R u90 Z910 90),(R Z6308 u80 80),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1953,(R (R Z7781 u55 55) u99 99),Z1953,Z1953⟩,(R u121 Z2957 121),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5120 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),(R Z6741 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2228,Z3380⟩,⟨⟨(R u65 Z415 65),Z5609,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u127 127),Z7029,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2434,Z3708⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6028 u55 55),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,(R Z7429 u80 80),Z1822,Z1822⟩,(R Z2665 u99 99),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1023,Z6392,Z1023,Z1023⟩,Z1975,(R u63 (R u57 Z3029 57) 63),(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5149 u20 20) u84 84),Z267,Z267⟩,⟨Z1370,(R Z6855 u55 55),Z1370,Z1370⟩,(R u44 Z2259 44),Z3430⟩,⟨⟨(R u90 Z476 90),Z5696,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z7111 u99 99),Z1659,Z1659⟩,(R (R Z2502 u80 80) u108 108),Z3787⟩,⟨⟨(R u71 Z749 71),Z6136,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1838 44),Z7520,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1081,(R Z6468 u99 99),Z1081,Z1081⟩,Z2030,Z3104,Z4932⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5209,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,Z6890,Z1427,Z1427⟩,Z2348,Z3505⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5766,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1740,(R Z7191 u80 80),Z1740,Z1740⟩,Z2576,Z3854⟩,⟨⟨(R u65 Z847 65),(R Z6236 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z7725,Z1902,Z1902⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z1129,(R Z6560 u28 28),Z1129,Z1129⟩,(R Z2081 u120 120),(R u126 Z3201 126),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5067 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,Z6680,Z1210,Z1210⟩,Z2180,Z3335⟩,⟨⟨(R u7 Z344 7),Z5471,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1555 29),(R (R Z6939 u80 80) u99 99),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u126 Z2393 126),Z3644⟩,⟨⟨Z657,(R Z5972 u80 80),Z657,Z657⟩,⟨Z1770,Z7285,Z1770,Z1770⟩,(R Z2634 u55 55),Z3884⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6328 u80 80),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1957,(R Z7796 u55 55),Z1957,Z1957⟩,(R u121 Z2961 121),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5129 u20 20) u84 84),Z141,Z141⟩,⟨(R u90 Z1322 90),(R Z6772 u99 99),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R (R Z2239 u99 99) u108 108),Z3386⟩,⟨⟨(R u65 Z424 65),Z5661,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1620,Z7042,Z1620,Z1620⟩,(R Z2450 u127 127),Z3733⟩,⟨⟨(R u7 Z713 7),Z6052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1826 44),(R Z7465 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2671 56),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u29 Z1034 29),(R Z6412 u28 28),(R u29 Z1034 29),(R u29 Z1034 29)⟩,(R u7 Z1984 7),(R u57 Z3033 57),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5155 u20 20) u84 84),Z287,Z287⟩,⟨Z1375,(R Z6864 u99 99),Z1375,Z1375⟩,Z2297,Z3446⟩,⟨⟨(R u90 Z486 90),Z5711,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),(R Z7152 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2506 u80 80) u108 108),Z3805⟩,⟨⟨(R Z779 u12 12),(R Z6168 u55 55),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1863,(R Z7592 u28 28),Z1863,Z1863⟩,(R u53 Z2738 53),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z1103,Z6488,Z1103,Z1103⟩,Z2052,(R Z3119 u122 122),Z4964⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5237,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1455 29),(R Z6894 u99 99),(R u29 Z1455 29),(R u29 Z1455 29)⟩,(R u62 Z2358 62),Z3548⟩,⟨⟨(R u29 Z605 29),Z5800,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1746,(R Z7200 u80 80),Z1746,Z1746⟩,Z2589,Z3861⟩,⟨⟨(R u65 Z854 65),Z6252,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7746 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6580,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2112 121),(R u63 Z3230 63),Z5019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24690 ok24690)
