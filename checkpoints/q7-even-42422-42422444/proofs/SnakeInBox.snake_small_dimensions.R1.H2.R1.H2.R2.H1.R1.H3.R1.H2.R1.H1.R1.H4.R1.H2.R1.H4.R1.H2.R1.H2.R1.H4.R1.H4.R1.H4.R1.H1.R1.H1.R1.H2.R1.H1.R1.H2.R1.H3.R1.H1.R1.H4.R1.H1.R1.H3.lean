import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963856091493089308) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1026930672914726952) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 666609715362562060) (lf 119311039013001) (lf 119311039013001)) (node (lf 13651122103079349665842) (lf 972888577166475338) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 79791760605864921497911300) (lf 116557292929082) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 900819987072614454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 941365585509941392) (lf 720657311219318804) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 11879456909) (lf 109955994943512) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9150621000632472748108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 738675008263716890) (lf 136903762043093) (lf 136903762043093)) (lf 3309887)) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 828750301493461000) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369781444) (lf 909828290939273254) (lf 15369781444) (lf 15369781444)) (lf 3424627))) (node (node (node (lf 1597573) (lf 112159246352424) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1035945568885194792) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7010456379322219577356) (lf 44535388921869) (lf 44535388921869)) (lf 974951)) (node (node (lf 1400971) (lf 109960223211592) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1035927976699183158) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 936830093333495828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277077)) (node (node (lf 14161191059) (lf 900819985864507416) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 9150621006130030886998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745053) (lf 6493992592248802672672) (lf 1745053) (lf 1745053)) (lf 3244363)) (node (node (lf 33537050976269) (lf 900805692213379100) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111747322053) (lf 7674593206973476683784) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 972868785957175334) (lf 130857387704486) (lf 130857387704486)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 94567328596012) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 918828887084318764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 792710507210866700) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264583256)) (node (node (lf 385055) (lf 117653784674315) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 1026937269984591930) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 8191102048734865047574) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 14295408773) (lf 963880277192015896) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 5534689829625983565832) (lf 4094009373) (lf 4094009373)) (node (lf 14966964382) (lf 882793494874718240) (lf 14966964382) (lf 14966964382)) (lf 3490135)) (node (node (lf 2214846491) (lf 963856088204754972) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 101164197412872) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878283) (lf 107764488405060) (lf 16040878283) (lf 16040878283)) (lf 94567328481304))) (node (node (node (lf 7231862348606289805445) (lf 954863182198259723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 7969669061156398088212) (lf 14966989007) (lf 14966989007)) (lf 3162371)) (node (node (lf 1695903) (lf 1035953265466703883) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 9150548940839411433544) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 936831192845123606) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 963870385950048390) (lf 1117010363385823256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12752191648) (lf 6493929528659879837704) (lf 12752191648) (lf 12752191648)) (node (lf 15369789603) (lf 882806693040783396) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 14966579355) (lf 100059450884136) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 8191291192222633558024) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958063) (lf 972881980096708670) (lf 1958063) (lf 1958063)) (lf 9328869400)))) (node (node (node (node (lf 548871) (lf 1035913685262712860) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 963882476215304232) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 8191020978444014092300) (lf 118760746287240) (lf 118760746287240)) (node (lf 1859795) (lf 1071978764487688286) (lf 1859795) (lf 1859795))) (node (node (lf 900799099506311300) (lf 6040272907) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 918834385582129206) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 792714905257377812) (lf 5704933395) (lf 5704933395)) (lf 3244301)) (node (node (lf 14026940553) (lf 6040125464) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 9150548947436481200212) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647496) (lf 765696606027989018) (lf 119311374647496) (lf 119311374647496)) (lf 3195205)) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 8191075019440519381000) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369535652) (lf 101166210678822) (lf 15369535652) (lf 15369535652)) (lf 3424633))) (node (node (node (lf 1204363) (lf 9060433960) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 136347495645224) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 6125039685380314759180) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 80999653353768227677749252) (lf 1026932874555457612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9150620988537844842550) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 828747003898052630) (lf 14295916741) (lf 14295916741)) (lf 3227927)) (node (node (lf 12013756563) (lf 100061598367768) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 9150621013826612281444) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 747685503771656224) (lf 6376087639) (lf 6376087639)) (lf 3490125)) (node (node (lf 10478020867438799912972) (lf 1026906483658801180) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125907571875973) (lf 828759097586614280) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 855785096081817648) (lf 66527500755045) (lf 66527500755045)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 963864887586111532) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 1026915279751823404) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 101164465848332) (lf 1695823) (lf 1695823)) (lf 16712122552)) (node (node (lf 1187979) (lf 1117010363385823239) (lf 1187979) (lf 1187979)) (node (lf 1369121227708629008) (lf 1117010363385823290) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881943) (lf 101165136658454) (lf 122610110881943) (lf 122610110881943)) (lf 3178785)) (node (node (lf 47832447000599) (lf 954875276826345496) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 6493920521460625080328) (lf 4228309039) (lf 4228309039)) (node (lf 6376071201) (lf 972865487422292000) (lf 6376071201) (lf 6376071201)) (lf 3391835)) (node (node (lf 2080595991) (lf 1035913683048022044) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 7674728314962298044424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15973761226) (lf 12348883014) (lf 15973761226) (lf 15973761226)) (lf 9060171800))) (node (node (node (lf 319495) (lf 100064618561590) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 9150548925446248644652) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 6272586620770541846548) (lf 16040845519) (lf 16040845519)) (lf 3252619)) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 12416491669) (lf 9150611991234194735176) (lf 12416491669) (lf 12416491669)) (node (lf 8120901719) (lf 6125039693076896153626) (lf 8120901719) (lf 8120901719)) (lf 3506477)) (node (node (lf 13745439023113) (lf 1035953265466703896) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 7674521149379438624776) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 936838887815823396) (lf 1859779) (lf 1859779)) (lf 3506533)) (node (node (lf 1318945) (lf 1035927976698888232) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 999873891047030792) (lf 44535120437257) (lf 44535120437257)) (node (lf 1949904) (lf 7969930296323065118788) (lf 1949904) (lf 1949904)) (lf 136348502523928)))) (node (node (node (node (lf 286739) (lf 100064618266664) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1117004865827602472) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 5903633720499123699724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991349)) (node (node (lf 109960827576452) (lf 126450682773515) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119165653132) (lf 954863182601158710) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 882786895523250196) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 94561892663320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 8486529211176512684116) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006204616) (lf 101165405372442) (lf 136354006204616) (lf 136354006204616)) (lf 3211591)) (node (node (lf 85772310036618) (lf 8486276978811053899804) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 828752500516749320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 936839987327451174) (lf 57731273252903) (lf 57731273252903)) (lf 3539321))) (node (node (node (lf 1597587) (lf 125351036780555) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 819749694074175532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 720652910891106316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16712130743)) (node (node (lf 6346382602072256233604) (lf 963886877818667092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1026930672914726970) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 7969714098252183502870) (lf 119311307415701) (lf 119311307415701)) (lf 3424537)) (node (node (lf 46731190542357) (lf 112155286781976) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 5460866824533992112136) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054863) (lf 792721500045443104) (lf 6376054863) (lf 6376054863)) (lf 3342673)) (node (node (lf 86322065875085) (lf 900805693421453340) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 792708308187611144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500754985) (lf 96764003139632) (lf 66527500754985) (lf 66527500754985)) (lf 9059893259))) (node (node (node (lf 11074084997) (lf 1116987273641295883) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 900814489514475564) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 76972793839628) (lf 7449747535) (lf 7449747535)) (lf 958573)) (node (node (lf 1695889) (lf 125351037190155) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 1035953265466703930) (lf 1450157) (lf 1450157)) (node (lf 1108007568621101266) (lf 101165136936982) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162407)) (node (node (lf 84023517546408279848181766) (lf 1117004865827602456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292319) (lf 7674512142180183867400) (lf 12819292319) (lf 12819292319)) (node (lf 193520355442720) (lf 7969741127546529169444) (lf 193520355442720) (lf 193520355442720)) (lf 3539291)) (node (node (lf 6375596055) (lf 9150620974244193681436) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 909801896486158344) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 999913478834339920) (lf 7315693645) (lf 7315693645)) (lf 112159514787864))) (node (node (node (lf 1368199) (lf 1026920779927552054) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448785) (lf 7969687075554907602964) (lf 5436448785) (lf 5436448785)) (lf 3449251)) (node (node (lf 2214731785) (lf 85765799510040) (lf 2214731785) (lf 2214731785)) (node (lf 11946721428) (lf 8486457149184428113996) (lf 11946721428) (lf 11946721428)) (node (lf 8120901717) (lf 7010483408616565243930) (lf 8120901717) (lf 8120901717)) (lf 3359031)) (node (node (lf 48929945346057) (lf 85765799608348) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644359235) (lf 5903651732698609958920) (lf 6644359235) (lf 6644359235)) (node (lf 57731139018789) (lf 828755801064947750) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)) (node (node (lf 10805813393) (lf 116553870164008) (lf 10805813393) (lf 10805813393)) (node (lf 57730333810761) (lf 5903624713299868942348) (lf 57730333810761) (lf 57730333810761)) (node (lf 1704112) (lf 1071964470836527172) (lf 1704112) (lf 1704112)) (lf 85771235426332)))) (node (node (node (node (lf 1106053) (lf 3892641803) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1035944469373550632) (lf 11611185285) (lf 11611185285)) (node (lf 927853687049044106) (lf 6051225687487578062860) (lf 927853687049044106) (lf 927853687049044106)) (lf 991351)) (node (node (lf 352267) (lf 136347495383051) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 963870381855916086) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 972858889278636052) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 1812127763) (lf 94564040146968) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 1035945568885227606) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 84669375234074) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342663)) (node (node (lf 18143888236557) (lf 819740900128636956) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 6494001586253917896712) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214755541699262988326) (lf 7969930279830390702118) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391869))) (node (node (node (lf 872488965) (lf 136348502523944) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 819749696221659180) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 747674508655378444) (lf 13758980293) (lf 13758980293)) (lf 1117028512710705334)) (node (node (lf 7527046286980775231620) (lf 1117009264881107028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 1026932871938015290) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 7969732112650693017622) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 10537312403) (lf 125351036928024) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 6493884492663606050824) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 999900283084193824) (lf 6376087639) (lf 6376087639)) (lf 3490133)) (node (node (lf 10805813389) (lf 9150503880653881835548) (lf 10805813389) (lf 10805813389)) (node (lf 8412670172895966150788) (lf 909828288926007304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 104465953521726) (lf 57731139051561) (lf 57731139051561)) (lf 85770966892568))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 8412634126500250615852) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 5682272796012252938260) (lf 6375989319) (lf 6375989319)) (lf 210014640652382)) (node (node (lf 1302663) (lf 136347495645191) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 7896161336625625464904) (lf 1499315) (lf 1499315)) (node (lf 1108007568621101206) (lf 972859988790263830) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3309863)) (node (node (lf 118209782145171) (lf 1117009263874179096) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243169) (lf 5682272789415183171592) (lf 12819243169) (lf 12819243169)) (node (lf 6913040483) (lf 828759099465662500) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 12819112095) (lf 94564040146984) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 74773770584072) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927759) (lf 122058139566174) (lf 7449927759) (lf 7449927759)) (lf 117653515730955))) (node (node (node (lf 40134926016521) (lf 1116992772206690358) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350157) (lf 100061598400566) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448521) (lf 7231844334202947633172) (lf 14027448521) (lf 14027448521)) (lf 3178761)) (node (node (lf 5436088337) (lf 1116978477548142616) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 1035940071327088716) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 8191075029336124031002) (lf 5973286937) (lf 5973286937)) (lf 3359035)) (node (node (lf 48930482233353) (lf 85767947091996) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 693629116385280008) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 792724800862027814) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342703)) (node (node (lf 2885984291) (lf 136347495383080) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485861384) (lf 6493920523659648335884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974899) (lf 999917870841004102) (lf 974899) (lf 974899)) (lf 85771235573788))))) (node (node (node (node (node (lf 155653) (lf 85770967400476) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1035937872303685672) (lf 15235063971) (lf 15235063971)) (node (lf 118761216090308) (lf 7453151215494289850380) (lf 118761216090308) (lf 118761216090308)) (node (lf 2023651) (lf 972891875701358672) (lf 2023651) (lf 2023651))) (node (node (lf 79791760605869319544422404) (lf 116557561364538) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 8412616117599299239990) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 6494001592850987663380) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 14026940557) (lf 112155286634520) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 963886874530332756) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 6272640667264605274138) (lf 136903762043081) (lf 136903762043081)) (lf 3350935)) (node (node (lf 50031738724379) (lf 774704901707366428) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 7231844327605877866504) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369781412) (lf 936849888703545382) (lf 15369781412) (lf 15369781412)) (lf 3252619))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 1117010363385823272) (lf 25841275035683) (lf 25841275035683)) (node (lf 59928551710789) (lf 7231817308207136849932) (lf 59928551710789) (lf 59928551710789)) (lf 974935)) (node (node (lf 1663115) (lf 1035937874518523976) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1116992771199811638) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 972858890352525332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326229)) (node (node (lf 10403111059) (lf 918834384642424856) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1035953265466703962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1679517) (lf 7969732118148251156512) (lf 1679517) (lf 1679517)) (lf 3342667)) (node (node (lf 10478020867438799962132) (lf 918820090991296540) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125907840344261) (lf 7969741112153366380552) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255434215590) (lf 999890383721447462) (lf 135255434215590) (lf 135255434215590)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 918828891043889196) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 954857684640153644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027432077) (lf 101164465569804) (lf 14027432077) (lf 14027432077)) (lf 1693419988130267224)) (node (node (lf 647199) (lf 117657073041494) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 1035944469373550650) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 7969786155846221561878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 109957203165208) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 5682263782215928414216) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 936836688792567840) (lf 122609909481630) (lf 122609909481630)) (lf 3539287)) (node (node (lf 2214846487) (lf 8412679153700431380508) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 855758700689211400) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040878251) (lf 114361557975110) (lf 16040878251) (lf 16040878251)) (lf 100064618266648))) (node (node (node (lf 1105927) (lf 954863185889493046) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 8486457131592242069548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040730831) (lf 8191029990041315360788) (lf 16040730831) (lf 16040730831)) (lf 3187075)) (node (node (lf 1695919) (lf 1035953267949748324) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 1026930672914874440) (lf 12416606373) (lf 12416606373)) (node (lf 66526426882133) (lf 8191327228716233981974) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 963870386419851398) (lf 125351037190168) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12752126112) (lf 828744803935240200) (lf 12752126112) (lf 12752126112)) (node (lf 1892579) (lf 972878685588357156) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 12819095703) (lf 963870381587218472) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 936823496263729160) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 936856480001867844) (lf 16040911023) (lf 16040911023)) (lf 125353386082328)))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 112156226453544) (lf 12013887651) (lf 12013887651)) (node (lf 118761216090248) (lf 666609717644263436) (lf 118761216090248) (lf 118761216090248)) (lf 1859763)) (node (node (lf 900799099506311300) (lf 9328869434) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 8412634131997808754742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 101165002440724) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 11879587985) (lf 125351036780568) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 1026937269984641108) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221012) (lf 882806692369694746) (lf 136354006221012) (lf 136354006221012)) (lf 3227973)) (node (node (lf 85232590957989897410068490) (lf 7895981168451274506268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 720650714149552136) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1071957877524906022) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 1335435) (lf 6040125451) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 1035953265466703912) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928551661581) (lf 6272613637970259607564) (lf 59928551661581) (lf 59928551661581)) (lf 7986667575)) (node (node (lf 81000833945388945089052676) (lf 1035940071326973963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 918844280247222330) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 828750302432985110) (lf 14295916693) (lf 14295916693)) (lf 3277079)) (node (node (lf 14161240211) (lf 1026920777309929496) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 101164465954828) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 7969741125347505913888) (lf 6376087631) (lf 6376087631)) (lf 3178833)) (node (node (lf 88521223397525) (lf 1035913683047759900) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 7231916385199915925512) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 101166881767472) (lf 57731273498697) (lf 57731273498697)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 94567328858156) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1035922479140782124) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 7453340366678639755276) (lf 5436465227) (lf 5436465227)) (lf 136905708208312)) (node (node (lf 1187975) (lf 1117010364392734806) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 125351037190202) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 936849887629803542) (lf 135804250415255) (lf 135804250415255)) (lf 3244321)) (node (node (lf 84022336846697872777953286) (lf 112156226453528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309023) (lf 828743704423596040) (lf 4228309023) (lf 4228309023)) (node (lf 6376005665) (lf 6272640672762163413028) (lf 6376005665) (lf 6376005665)) (lf 3440987)) (node (node (lf 4228112411) (lf 1116978477548650524) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 7969876220142187741192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973761194) (lf 130854232637510) (lf 15973761194) (lf 15973761194)) (lf 9328607256))) (node (node (node (lf 581639) (lf 100061598367755) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1026915279752085548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 7010456383720266088468) (lf 1712209) (lf 1712209)) (lf 3260675)) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 12349489316) (lf 9150620998433449492552) (lf 12349489316) (lf 12349489316)) (node (lf 5973401625) (lf 6272613645666841002010) (lf 5973401625) (lf 5973401625)) (lf 3178801)) (node (node (lf 48929945346069) (lf 1117018059967332376) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 7969669054559328321544) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 7969930278730879074340) (lf 1859747) (lf 1859747)) (lf 3424615)) (node (node (lf 2214830105) (lf 1116992771199516712) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745221) (lf 1071931485487693832) (lf 57730333745221) (lf 57730333745221)) (node (lf 1949872) (lf 936856481612562500) (lf 1949872) (lf 1949872)) (lf 136347495104523)))) (node (node (node (node (lf 548883) (lf 100059182333963) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 963886874261880872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175202411205714526218) (lf 6124994649384040972300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958565)) (node (node (lf 1138699) (lf 126453166161978) (lf 1138699) (lf 1138699)) (node (lf 96768634421388) (lf 8412670160794827784246) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 7969876226739257507860) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 1204243) (lf 918828887084204056) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9150611997831264501844) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 8191210137324945391642) (lf 52232909905947) (lf 52232909905947)) (lf 3227975)) (node (node (lf 86871821664394) (lf 9150359765465805717532) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 738665110377365512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 972868784883286054) (lf 61029808136231) (lf 61029808136231)) (lf 3187075))) (node (node (node (lf 1597603) (lf 125353654517800) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 7379517379178834346028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 7969714092754625363980) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975)) (node (node (lf 7526974222789667537028) (lf 1026937272601968724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1117002666804314170) (lf 11745452199) (lf 11745452199)) (node (lf 14295802005) (lf 8191075027137100775446) (lf 14295802005) (lf 14295802005)) (lf 3490073)) (node (node (lf 10182728842672787832836) (lf 116553870163992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834534455804051498) (lf 5682227753418909384712) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 778327) (lf 792721502327144480) (lf 778327) (lf 778327)) (lf 3375445)) (node (node (lf 10537361549) (lf 8412616103305648078876) (lf 10537361549) (lf 10537361549)) (node (lf 7822338331541218279556) (lf 855785093397463048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 972874283515314224) (lf 57731273269289) (lf 57731273269289)) (lf 85770966892555))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 7822338316140471222316) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 936825695286984716) (lf 5302214727) (lf 5302214727)) (lf 892989)) (node (node (lf 1302667) (lf 125353654517850) (lf 1302667) (lf 1302667)) (node (lf 1450129) (lf 1117018059967332410) (lf 1450129) (lf 1450129)) (node (lf 999917878962176150) (lf 882787995034877974) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 963886874261880856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 7969660047360073564168) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520355377184) (lf 747687705076613156) (lf 193520355377184) (lf 193520355377184)) (lf 3318163)) (node (node (lf 6375858207) (lf 94561892663336) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 936823494653034504) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 114361558171728) (lf 7315693613) (lf 7315693613)) (lf 116557292929048))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 6125039689778361270292) (lf 5436416017) (lf 5436416017)) (lf 3514795)) (node (node (lf 3288473609) (lf 900805692213133336) (lf 3288473609) (lf 3288473609)) (node (lf 12349374612) (lf 9150539935839179931724) (lf 12349374612) (lf 12349374612)) (node (lf 5973385241) (lf 7231844337501482516506) (lf 5973385241) (lf 5973385241)) (lf 3408183)) (node (node (lf 18143619751945) (lf 900805692213231644) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 6051225685288554807304) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 7010528451209908797478) (lf 59930162274341) (lf 59930162274341)) (lf 3162479)) (node (node (lf 88521290514576) (lf 6040272936) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852041) (lf 6051198665889813790732) (lf 48933703852041) (lf 48933703852041)) (node (lf 974965) (lf 972891874627551302) (lf 974965) (lf 974965)) (lf 774704907143184412)))) (node (node (node (node (lf 1138821) (lf 9328607272) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1117009263874179112) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (lf 8121147495)) (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8412679167994082541622) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 81370840350740) (lf 46734814781461) (lf 46734814781461)) (lf 3178773)) (node (node (lf 10134659219) (lf 1026915279751708696) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117010363385856086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 8191327230915257237530) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457353)) (node (node (lf 33537319477275) (lf 8412535038512355262492) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907571876035) (lf 828753600028393480) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 8191291208715307974694) (lf 131407143526567) (lf 131407143526567)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 136348770959400) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 8412535047308448284716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7453232280287582666764) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 253969) (lf 1117009263874179083) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1035940071326974010) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 828753600967917590) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 14295408787) (lf 126450682773528) (lf 14295408787) (lf 14295408787)) (node (lf 11584834533905444192282) (lf 630578719320277000) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967029966) (lf 101165808025632) (lf 14967029966) (lf 14967029966)) (lf 3359063)) (node (node (lf 10537312397) (lf 954848888949997596) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167501956) (lf 936849886690279432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500509225) (lf 107764488126532) (lf 66527500509225) (lf 66527500509225)) (lf 85771235328024))) (node (node (node (lf 11074183301) (lf 918834384642424843) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 8486421102795223040044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 5903633724897170210836) (lf 7449731143) (lf 7449731143)) (lf 210014640652350)) (node (node (lf 1433735) (lf 136348502523994) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 954873078205808712) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 999881586957139990) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326247)) (node (node (lf 118209782210711) (lf 117653784674328) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416589985) (lf 5903633718300100444168) (lf 12416589985) (lf 12416589985)) (node (lf 15504023779) (lf 7969786163542802956324) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 14966595743) (lf 1026915279751708712) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 7969903241739952013320) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493358686254) (lf 130854232637544) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 117657073008664))) (node (node (node (lf 40134926082057) (lf 1116992771199516683) (lf 40134926082057) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 1026920777309962294) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432137) (lf 720657308937617428) (lf 14027432137) (lf 14027432137)) (lf 3211529)) (node (node (lf 5436219409) (lf 94560953106456) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 1117004865827717196) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 6125057707475405668378) (lf 8120901657) (lf 8120901657)) (lf 3391803)) (node (node (lf 10330573015638421454868) (lf 1026906483658653724) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235375299) (lf 6051252706886319079432) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 855785095410728998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3482023)) (node (node (lf 2886000675) (lf 918844280247222312) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013061) (lf 828743704692031500) (lf 119311039013061) (lf 119311039013061)) (node (lf 811091) (lf 118754235842630) (lf 811091) (lf 811091)) (lf 900805696441352220))))) (node (node (node (node (node (lf 286725) (lf 85771235835932) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1117002666804314152) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211803272) (lf 7674512144379207122956) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023635) (lf 999913473465630800) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869320014209030) (lf 117657073008698) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 9150485880549023481910) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 828753600833699860) (lf 5839167571) (lf 5839167571)) (lf 3178765)) (node (node (lf 10805715081) (lf 116553870016536) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 8412679184486756958292) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 828753601236353050) (lf 136903762026697) (lf 136903762026697)) (lf 3547567)) (node (node (lf 50031738740763) (lf 7379472334386467536924) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021443) (lf 720650711867850760) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909249589412) (lf 972878685722574886) (lf 125909249589412) (lf 125909249589412)) (lf 3375481))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 125351037190184) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 693631313126834188) (lf 42336231399437) (lf 42336231399437)) (lf 974903)) (node (node (lf 1155085) (lf 1035937872303685643) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8486529194683838267446) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 5903651740395191353366) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162391)) (node (node (lf 12013723795) (lf 954863182198259736) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1117018059967332442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14228750492) (lf 6494001599448057430048) (lf 14228750492) (lf 14228750492)) (lf 3391821)) (node (node (lf 10478020867438799962124) (lf 954848888547131420) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125908377215173) (lf 747672311913824264) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255904018598) (lf 7010555475006696325162) (lf 135255904018598) (lf 135255904018598)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 918828891312324652) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 963864884029112364) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 909828289194442764) (lf 13758931085) (lf 13758931085)) (lf 136905775325369)) (node (node (lf 647215) (lf 1035945571099918422) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 1117009263874179130) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441748119) (lf 8191147084731138834454) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 1237015) (lf 1035937872303685656) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 5903624711100845686792) (lf 34638576148527) (lf 34638576148527)) (node (lf 122609909481630) (lf 972865486348402720) (lf 122609909481630) (lf 122609909481630)) (lf 3178841)) (node (node (lf 4228128799) (lf 9150548916650155622428) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 7969849198544423469064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 118759604551750) (lf 16040681643) (lf 16040681643)) (lf 100059182202891))) (node (node (node (lf 73735) (lf 963870384875814966) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 9150539918246993887276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 675621314945531924) (lf 14966972619) (lf 14966972619)) (lf 3195139)) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 1117002666804461640) (lf 12416606357) (lf 12416606357)) (node (lf 48934106603545) (lf 972859989864153110) (lf 48934106603545) (lf 48934106603545)) (lf 3391789)) (node (node (lf 7896026205551422750854) (lf 126450683035672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349472928) (lf 7231799291609604079624) (lf 12349472928) (lf 12349472928)) (node (lf 15504007363) (lf 101166076461092) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 14966579351) (lf 100061598367784) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 8191327221019652587528) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 972885277557702724) (lf 16040911055) (lf 16040911055)) (lf 126452897726488)))) (node (node (node (node (lf 286731) (lf 1116978477548142603) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1026932871938015272) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211803272) (lf 8781316788803793485836) (lf 972891882211803272) (lf 972891882211803272)) (lf 1728691)) (node (node (lf 109960357789828) (lf 125351036928011) (lf 109960357789828) (lf 109960357789828)) (node (lf 96768634470564) (lf 8486421108292781178934) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839151123) (lf 972878684514615316) (lf 5839151123) (lf 5839151123)) (lf 3326221)) (node (node (lf 14027071633) (lf 126450682626072) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 1035944469373599828) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117012018962530504) (lf 101165405093914) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342661)) (node (node (lf 711654513434574986) (lf 774704903854850076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 6125057697579801018376) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 882796791127900198) (lf 61029942616135) (lf 61029942616135)) (lf 3473785))) (node (node (node (lf 1597579) (lf 9328869416) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1117018059967332392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12248998395249496195084) (lf 7010483400919983849484) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130791)) (node (node (lf 81000834017446539126980612) (lf 1117004867103031372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 954873077803057210) (lf 11879702695) (lf 11879702695)) (node (lf 14564368581) (lf 720658408449245206) (lf 14564368581) (lf 14564368581)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 1116992771199516696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 999883787524096026) (lf 2039993) (lf 2039993)) (node (lf 778331) (lf 747685506053357600) (lf 778331) (lf 778331)) (lf 3211601)) (node (node (lf 88521223397517) (lf 1116978477548388380) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 792708305905909768) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 882802290967740464) (lf 57731273498665) (lf 57731273498665)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 1116987273641410604) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 855760901994168332) (lf 5436465223) (lf 5436465223)) (lf 136905708208312)) (node (node (lf 1302673) (lf 1117010363385823243) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 126450683035706) (lf 1450159) (lf 1450159)) (node (lf 122609976631447) (lf 972878684648833046) (lf 122609976631447) (lf 122609976631447)) (lf 3277089)) (node (node (lf 84023517438318590189256710) (lf 1026932871938015256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 7231790284410349322248) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5973352481) (lf 6494001601647080685604) (lf 5973352481) (lf 5973352481)) (lf 3473755)) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 882780300735184904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973564586) (lf 111063023288394) (lf 15973564586) (lf 15973564586)) (lf 109960223064088))) (node (node (node (lf 1122439) (lf 100064886997046) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1035922479141044268) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 7231817312605183361044) (lf 5436465225) (lf 5436465225)) (lf 3318163)) (node (node (lf 3288473613) (lf 85764591550488) (lf 3288473613) (lf 3288473613)) (node (lf 12349489300) (lf 954875277229064268) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882073) (lf 6493974574551758274586) (lf 66526426882073) (lf 66526426882073)) (lf 3244337)) (node (node (lf 18143619768329) (lf 1117019159478976536) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 8191029983444245594120) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 8191327236412815376420) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 10625473221738958618640) (lf 109955995090984) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933166948361) (lf 5534689831825006821388) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973613744) (lf 8191327254005001420868) (lf 15973613744) (lf 15973613744)) (lf 136348770959384)))) (node (node (node (node (lf 548899) (lf 100064886702120) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 116554273030184) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 675616914617319436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 958549)) (node (node (lf 106507) (lf 136347495383047) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8486457137089800208438) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 882786897804951572) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 1543675923) (lf 954857684640038936) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 9150621005030519259220) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 882790194058133530) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 1286173) (lf 819740897981153308) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 7969732104954111623176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 999890383050162214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 126452897726504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432139) (lf 6494001588452941152268) (lf 14027432139) (lf 14027432139)) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 1035944471588290644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 963882476215304250) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 720658410730946582) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522841)) (node (node (lf 83418980732527781374738436) (lf 117653516009496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834534455804051482) (lf 5903588682303826657288) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 778319) (lf 101165807747104) (lf 778319) (lf 778319)) (lf 3391829)) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 882806691161735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 104465953243198) (lf 66527500738633) (lf 66527500738633)) (lf 9060024331))) (node (node (node (lf 10000375941) (lf 100059450884107) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 7896125292435443646508) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 8191327223218675843084) (lf 6375989323) (lf 6375989323)) (lf 208914994790460)) (node (node (lf 1433739) (lf 126452897726554) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 1117019159478976570) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 882787997316579350) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 100615985488019) (lf 1026937269984591896) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819308721) (lf 8191020976244990836744) (lf 12819308721) (lf 12819308721)) (node (lf 193519952724000) (lf 7010528450110397169700) (lf 193519952724000) (lf 193519952724000)) (lf 3375457)) (node (node (lf 10805829787) (lf 918828887084204072) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 972852292208869384) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 999917876880851032) (lf 7315497005) (lf 7315497005)) (lf 116557561364504))) (node (node (node (lf 40133852209157) (lf 1035927976698888203) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538124898317) (lf 9150620983040286703660) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396576851988690042896) (lf 6272613642368306118676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3547567)) (node (node (lf 5435957257) (lf 85767946993688) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 8412679180088710447180) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 720660607472500762) (lf 66526426865689) (lf 66526426865689)) (lf 3424567)) (node (node (lf 48930482233365) (lf 918820090991149084) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 828747002958528520) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 828759099599880230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3285391)) (node (node (lf 1335331) (lf 125351036928040) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 6124985642184786214924) (lf 57729796874249) (lf 57729796874249)) (node (lf 958547) (lf 999913472794427462) (lf 958547) (lf 958547)) (lf 819740903148535836)))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 117653784674344) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 6272586616372495335436) (lf 44535388921925) (lf 44535388921925)) (lf 8121147479)) (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 9150548930943806783542) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7674755343157132083220) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 10403094675) (lf 1116987273641295896) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8486529212276024311894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 972862188887408666) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 7231871349203642138632) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 936839988938145830) (lf 135805726941351) (lf 135805726941351)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 819749693805658123) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 9150404810258172526636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 747674510937079820) (lf 13758980237) (lf 13758980237)) (lf 13872496543863466164312)) (node (node (lf 385041) (lf 1117009265149542484) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1117004865827602490) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 747680006213517334) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 10537312389) (lf 136347495383064) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 7969624018563054534664) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 855771894828744736) (lf 122609909481630) (lf 122609909481630)) (lf 3408215)) (node (node (lf 720662262378037388) (lf 8412670146501176623132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 972878683709308936) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 909834889216999492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 9060024344))) (node (node (node (lf 13221666949) (lf 918834388870463542) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 6493929535256949604372) (lf 7449862223) (lf 7449862223)) (lf 210014640521278)) (node (node (lf 1695879) (lf 136347495645195) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 9150539933640156676168) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 82470351978518) (lf 1777753) (lf 1777753)) (lf 3457321)) (node (node (lf 819742003734659206) (lf 1026938369496236056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465954111648) (lf 6051207670890045292552) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876195) (lf 792723701350400036) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 909801898499457032) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 936853181466984510) (lf 1958119) (lf 1958119)) (lf 9060433944))) (node (node (node (lf 79790579942186610048679940) (lf 1116992772475125814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651620) (lf 1116992771199549494) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432081) (lf 7969714097152671875092) (lf 14027432081) (lf 14027432081)) (lf 3227913)) (node (node (lf 9731940489) (lf 100059182333976) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 8486529206778466173004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048106303450790821912) (lf 6272631660065350516762) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3506491)) (node (node (lf 10330573015638421454856) (lf 1035913683047612444) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1017928978064244931) (lf 6125039683181291503624) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076773038304034852) (lf 882806693175001126) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359091)) (node (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 7010429357724455305228) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 122052770775110) (lf 811059) (lf 811059)) (lf 954848891969896476))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 954875276826345512) (lf 12013854883) (lf 12013854883)) (node (lf 114362699776136) (lf 7969660049559096819724) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023603) (lf 999917871512141912) (lf 2023603) (lf 2023603))) (node (node (lf 79174032212100) (lf 9060433978) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 7822338321638029361206) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 747678908983590932) (lf 6107603027) (lf 6107603027)) (lf 3195149)) (node (node (lf 11879456905) (lf 117653515862040) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 8486466160781729382484) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117012018962530504) (lf 7010528444612839030810) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178821)) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 7969714090555602108424) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 999900283486847014) (lf 125909249589412) (lf 125909249589412)) (lf 3408249))) (node (node (node (lf 1597575) (lf 117653515862027) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 126450683035688) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 7969687071156861091852) (lf 59928820162629) (lf 59928820162629)) (lf 7986798679)) (node (node (lf 42334217805837) (lf 1117002667811340360) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 6051225692985136201750) (lf 119311307530437) (lf 119311307530437)) (lf 3211543)) (node (node (lf 14161207443) (lf 963870381587218456) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 1117019159478976602) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 828753601639006240) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 10478020865789331144716) (lf 85767947239452) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853765) (lf 765686708141637640) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 101166479114282) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 954857688331354156) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 94564040261676) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 936849886958714892) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712122584)) (node (node (lf 81605370723245044590002182) (lf 1035945568885194763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842846736) (lf 1026938369496236090) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804653084887) (lf 882806692101259286) (lf 135804653084887) (lf 135804653084887)) (lf 3522845)) (node (node (lf 47830836387863) (lf 1117002666804314136) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 6124985639985762959368) (lf 4228341815) (lf 4228341815)) (node (lf 6376071249) (lf 8191327234213792120864) (lf 6376071249) (lf 6376071249)) (lf 3359067)) (node (node (lf 6375612447) (lf 1026906483659063324) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 882780298453483528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 122058139484230) (lf 15235375275) (lf 15235375275)) (lf 100064886702104))) (node (node (node (lf 188423) (lf 963870381587218443) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 8412679162496524402732) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 6125012668180596998164) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 8486529204579442917448) (lf 12013838485) (lf 12013838485)) (node (lf 5973401673) (lf 999881587628425238) (lf 5973401673) (lf 5973401673)) (lf 3457325)) (node (node (lf 18143619768341) (lf 136347495645208) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 675614715594063880) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 855774096133701668) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 14966841503) (lf 1026920777309929512) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 972852293282758664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040730801) (lf 107759119417412) (lf 16040730801) (lf 16040730801)) (lf 126450682494987)))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1035940071326973992) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 5682272791614206427148) (lf 1663051) (lf 1663051)) (lf 135255098540210)) (node (node (lf 109960827576454) (lf 125353654517818) (lf 109960827576454) (lf 109960827576454)) (node (lf 96768634470540) (lf 9150503894947532996662) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 999900282278887444) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 14027202705) (lf 136347495235608) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1117009263874228308) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006221000) (lf 999900282681540634) (lf 136354006221000) (lf 136354006221000)) (lf 3162439)) (node (node (lf 86871888846986) (lf 8412490002516081475612) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042021381) (lf 6493992579054663139336) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 882796793409601574) (lf 61029942616103) (lf 61029942616103)) (lf 3506553))) (node (node (node (lf 1335443) (lf 125353386082344) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 7231844329804901122060) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130775)) (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 109957203165242) (lf 12819243183) (lf 12819243183)) (node (lf 14564368533) (lf 7453205264187376533526) (lf 14564368533) (lf 14564368533)) (lf 3326231)) (node (node (lf 1220629) (lf 109955995090968) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 101166210785318) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087583) (lf 7010528447911373914144) (lf 6376087583) (lf 6376087583)) (lf 3244369)) (node (node (lf 10805813403) (lf 7527172387765978988572) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182341) (lf 7969786148149640167432) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 936845484885590064) (lf 66527500755017) (lf 66527500755017)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 7527172396562072010796) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 882782497476739084) (lf 6376005711) (lf 6376005711)) (lf 16711876792)) (node (node (lf 1433745) (lf 1117010364661170262) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 136347495645242) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 999900282413105174) (lf 135804653068439) (lf 135804653068439)) (lf 3227941)) (node (node (lf 84023517546404981246148614) (lf 1035940071326973976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292335) (lf 666607516339306504) (lf 12819292335) (lf 12819292335)) (node (lf 193520355442768) (lf 828753601907441700) (lf 193520355442768) (lf 193520355442768)) (lf 3490139)) (node (node (lf 4228112407) (lf 9150611967044938924060) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 8781532959386884407304) (lf 1646665) (lf 1646665)) (node (lf 15168258218) (lf 972891881070067792) (lf 15168258218) (lf 15168258218)) (lf 112159246352408))) (node (node (node (lf 1237127) (lf 1026920777309929483) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1116987273641672748) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 693635711173345300) (lf 5436448841) (lf 5436448841)) (lf 3350935)) (node (node (lf 5435957261) (lf 774704900767711256) (lf 5435957261) (lf 5435957261)) (node (lf 101167016476820) (lf 8412670172889455689804) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973385289) (lf 828750302701420570) (lf 5973385289) (lf 5973385289)) (lf 3309873)) (node (node (lf 48930482233367) (lf 774704900767809564) (lf 48930482233367) (lf 48930482233367)) (node (lf 5570617411) (lf 675614717875765256) (lf 5570617411) (lf 5570617411)) (node (lf 59930162520133) (lf 972867686445547556) (lf 59930162520133) (lf 59930162520133)) (lf 3309929)) (node (node (lf 10805829789) (lf 112155286781992) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 5682263784414951669772) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973613744) (lf 972885278631592004) (lf 15973613744) (lf 15973613744)) (lf 85770966990876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060171816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1026937269984591912) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 7453160222693544607756) (lf 13758980291) (lf 13758980291)) (lf 2023543)) (node (node (lf 221195) (lf 136348502523962) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9150539923744552026166) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 936830091722801172) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 1812111379) (lf 963864884028997656) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 1026938369496268886) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 936833390257684506) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293511)) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 738665112659066888) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 91266445000742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485))) (node (node (node (lf 1089541) (lf 126453166161960) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 7822239236948668891180) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 828753600296828940) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871)) (node (node (lf 7527046286980976582794) (lf 1035944469373550603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 112156226453562) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 6272631657866327261206) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 10182981044251920580612) (lf 6040272920) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584834534455803985946) (lf 6124949611188743929864) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 778271) (lf 972878685319921696) (lf 778271) (lf 778271)) (lf 3424597)) (node (node (lf 10805813397) (lf 8486421093999130017820) (lf 10805813397) (lf 10805813397)) (node (lf 8412670170696942895236) (lf 101164197134344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 999903583229689918) (lf 66527500738601) (lf 66527500738601)) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 100064886734902) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 918828888023990316) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 972854492306014220) (lf 7449731147) (lf 7449731147)) (lf 7449862207)) (node (node (lf 1695883) (lf 126450683035659) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 918844281186779208) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068054) (lf 936831191234428950) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260711)) (node (node (lf 118208171532435) (lf 1035944469373550616) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819308705) (lf 666607518621007880) (lf 12819308705) (lf 12819308705)) (node (lf 1859683) (lf 765702103586127908) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 10805829783) (lf 954857684640038952) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 999873890375745544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 118759604682840) (lf 1957999) (lf 1957999)) (lf 117656804573208))) (node (node (node (lf 22541666230281) (lf 1116992771199516679) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 900819985864540214) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 7010483405318030360596) (lf 14027448525) (lf 14027448525)) (lf 3383707)) (node (node (lf 3288604689) (lf 1026906483658555416) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1026932871938129996) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 7969714100451206758426) (lf 8120901705) (lf 8120901705)) (lf 3522871)) (node (node (lf 48929945329673) (lf 954848888546983964) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 693629114103578632) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 7969786164642314584102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309935)) (node (node (lf 2617548835) (lf 126450682773544) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 6272559594774731063308) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 114356189265990) (lf 974931) (lf 974931)) (lf 819740903416971292)))) (node (node (node (node (lf 1335429) (lf 109955994943499) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 1026938369496236072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 828747003226963980) (lf 59928820162635) (lf 59928820162635)) (lf 8121147447)) (node (node (lf 1269899) (lf 963880280480464968) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1026920777310224438) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 7969930269934786052116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227925)) (node (node (lf 12013707411) (lf 100059450884120) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9150611998930776129622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745101) (lf 6125057710773940551712) (lf 1745101) (lf 1745101)) (lf 3195211)) (node (node (lf 18143888187405) (lf 9150404801462079504412) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 747672309632122888) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018658) (lf 8191327237512327004198) (lf 135255904018658) (lf 135255904018658)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 819749699509993516) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 900814488306401324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432133) (lf 7010528436916257636364) (lf 14027432133) (lf 14027432133)) (lf 1693419988264583272)) (node (node (lf 647185) (lf 117656804606038) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 963886874261880890) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 7969741119849947774998) (lf 52232641470535) (lf 52232641470535)) (lf 3375389)) (node (node (lf 14295474325) (lf 954873077803057176) (lf 14295474325) (lf 14295474325)) (node (lf 4094124061) (lf 630578721601978376) (lf 4094124061) (lf 4094124061)) (node (lf 14967029918) (lf 882793492593016864) (lf 14967029918) (lf 14967029918)) (lf 3424599)) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 999900281473581064) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 999906881764573252) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 9328459800))) (node (node (node (lf 13221798021) (lf 954863185621057590) (lf 13221798021) (lf 13221798021)) (node (lf 32438613270563) (lf 954857685043019820) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448523) (lf 828744804740546580) (lf 14027448523) (lf 14027448523)) (lf 210014103650366)) (node (node (lf 1433759) (lf 136348770959450) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 963880277460566088) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 7969930271034297679894) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 963857191810515078) (lf 1035945568885194776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12752191664) (lf 6124994647185017716744) (lf 12752191664) (lf 12752191664)) (node (lf 15369789635) (lf 855785095276511268) (lf 15369789635) (lf 15369789635)) (lf 3539297)) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 7969930263337716285448) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958095) (lf 104460584534078) (lf 1958095) (lf 1958095)) (lf 6039994379))) (node (node (node (lf 79791760533807327459983364) (lf 112159514787898) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 7822320307239519846454) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399313) (lf 8191075026037589147668) (lf 14027399313) (lf 14027399313)) (lf 3260681)) (node (node (lf 10805715085) (lf 3892641816) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 9150611993433217990732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441764553) (lf 7010501423015074758682) (lf 119311441764553) (lf 119311441764553)) (lf 3522875)) (node (node (lf 10330573015638421438472) (lf 1116978477548240924) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 6493974564656153624584) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 101166210400294) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 11476967587) (lf 963880277192015912) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 7231790286609372577804) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 1071978764487606342) (lf 679987) (lf 679987)) (lf 954848892238331932))))))
set_option maxRecDepth 524288 in
private def p30525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b6032809b0cda3d4a7b7c4b70a893db620d84809ed7184437b4ecd9d9a031a751c29f1d453da60878f649ecf1c4438fc7950e3d3d9605082ab01c93d8e08581f29d9f031c767814c8e27031c34786930f261e0c33c871300fe001c1e24f6180e20ab40724f5b8396025c7ad4f5f8f5219627aec4610a891b6617c86d89eb7046417c8ef49eb3106c23a4f57807202b27a2c0f308a63d127a9c44b00ca0db47a94f5580ca3d4e1ee83c69ea303cc22c85911e893d3e7a780c68e571e4c39584749e9f1a4c77d80808d331a640634f4d896214427a5c06502da05327a4c2f504753d1e77d872e9e8b095c1f1866980ca19a27a1c66d07953c860b68f209e831a3c0634ea79d4e08ba3bfc79b0efe180279fc1e91e7b0b441b14f3b9df61bb279cc44109013cde0b680f104960a6436c4eb580ca00fc1f7807e8db3019476d87530db208b400880051d693b6e03286810d5a3b6a766cecd04653cd676886ba9e67046c1764f3180de0794264815e8e171e0c38547198e061c62763cec7018d1a4634880c68d730cc406386b9030d3cbe01d806501e2065c03f869d02653b060fe8ec09e5b019407480a900fe3cae77d86889e5304640a5426186620982793c48b0a52146274bc0711d2d3c9678782590dba1e32787c6111e1d3c8e3d486fb8f361bea790c06501e2070c0f6814b1da21b2a78fc52d0cb93a3e036804f1d1d3c7639887030d193bae04e810105123baa78dc20f05e13c66156823a9e2f18fc78ac6550f0e1e6c3cc46dd8ef61b72789c52d0a311906308848709ea1902339c6730e713a5e1568e969e2339742a84f0f8c3218fa786c7a90e931e6c3a447898f161e2234bc697018d1d063a0875d0f591cd63cd87349e17188c299865c9e13077c1a94f078b52387a0c9c1dd03253c1616b834706693a7607f8e9c8d3b1a743ca867a9e07118c0724f0188d2150275cc30906a519be07e866e9d5301bc0f18ea88dc3031c75c86e08dbf1e4c36f4eff8dd60b1a36ac7830da93bf63658efb8f0619f2778c06904963bc277cc0fd010d3bde0b681ec9deb019c0638ecf02a51be63d386f89de703841a94089809e0222778c03b00f91a1e3ca86869c47180432a8e230ef93bbe3d2865c9ddb184474187a58caa388c3d24ead8c023ab43b04eeb80ae02c2774c7950dc13b3676686d49dbf01a476f4ec78d1e1e4c34246d184ee0b0a337c09d009a02c2336c719018e19bc34c46638da21b64331866d0cf21c5c7634ee78d26031a334c0c70d1e1a4c33186690cf21c4c763cec701013b963c187129dc71b643a987169dc311942a24edf83f608ba76ec36d09820f3276dc07d0006052a76cc04f010d3b5e0518ed588be0392769cecf018d3b2e76580c69da31e0c3544ecf8d523b363c186929d971a54727814a9d93031c34b82c50ddf19b43774ec7800e0f1a74ec09d036a3a72352c7930d493b16033803d01e205b4761c07d1d3f031c74f86789d830ae4038830704751af63ba86bc9d633ac43684ebf8392052a75ec7930da13aee23285408e1f1e4c38746b98d723ae63ca8690831f027c0c74eb783be386236bc11b02b91aae35587750dad3ad60a5807d1d671a94758c7930cf13abe3ca869c9d5b1e9c3be4eab8cda1b62754c30902b93a9e36c80c70cda1a5a752c3ff0119064e04f81929d4707ec11641938246064a750c2c1018e1bac74fc7930d1d3a7602a80b09d37033c1a94e9980e20ae474bc1fd04750236036808c9d2b0cb43244e9380e20ae40fe823c9d23186432d8e150c7938ae0298e2a9d1f04140434e19813e064a37bc6191c3119d633a86f69d1b14043254209840e08243074e8b8a0a191a320c4a10e721904339c6730f1d3a260f585509d0f186c2d7863c9d0b060c0d146778f0a19dc3d28e838c321972740c6311cff0cac3244e7d83d20d92735c2d905d9154e32a85531cd61e6273dc6310656192a73cce49006939de2a88615090a1d6439b84a09ceb19dc3d28e709ce707fc02b821e9ce3189432e46f18f4e1bc2737c0e30a8539b639a8e6b8f361d5a734c6110c811e063c086008e6f1e2c39b47478e8e1e9c35f46b38ce61aca37ec74f0eba1bf2733c7a70e8d19c633886f505fd3996399873b8f4e1cea731c2d3059a0392315c62b09d605242614e61856a09aa72fc54f1cbb1e243c587589cb7007401883b29cb301b408380869caf07cc0ec835e9cab39545ef83db17a939561f88be307be2f4a723c0cd01a21502326ce470c99394e06880e103e50fc61f883d917b1022603681050111394638a8e4f8eea1aaa726c1db0a81392e32a87650f161e72724c2010406183a723c62f0a753916036810d08020222721c46901c93906301860909a938fe2308e3d83b614f271dc52d0aa538e60828e3783ae07ca71ac1051c6701b40434e31820a01b41ff80889c5f046c0a144d980da041c04544d389b218142694e2983b607ca29fc0a306e638a229dc53f01c214ea716c4610a8138ae036810907fa0222714c43308be1062713c21d042e00d2712c61f09f61902711c7a70f2d3886102826a9c3f184431f85771c3b1e1c3b1c79b0ec5386e32a86e70ef61e7a70cc63f1c2f196c70ac7851c271e9c3d24e118c1218142d1859f057608ea707c6110c3e1902249c491092600d2706c2050566090a705c5290916145a31ec6110c79) (ReplayFast.packedGroup 6 0x3a243f350438e721e3c7345041812e026c8138487207f1d2c81ec737094140ee30c8e68a0731c2439650378f1212842fb8e68a06b15842af8034a0670b442f850319e4e40be815874aa05b07a41b0502b8f1239a2814c2d7068e0cea813c4870a39409615a8f08a04701a438b8ee51d564086773800d045d407e04d84570eb9407604e80ff01c9406e02c80b2a0331a1c388501786da0f8c80ac3c70e560202809c1db021a1aa23cdc06709821e6c7288152a0231a94342500f807e03cc12b83ef010140362b185c8a01700fc1eb83c720131cac03f5007809a02ca802c1231f19400e0ee81230319400602f821f006604fc1dc4fff8b1a176a7fec12903193fee0ee815c9ff3073c17c814a9fef04740ea81ab03193fd610f82db05d93fce0778045085202b27f8c401011d3fbe0f385429f2715ac7c94fb980aa3ee27f6c09905421b8434c80151fd71c641e246b981320a8435c46e181320a8419886e09e530be479486ab04593fa619888fe9fcf3d141d94fe58eea1d2c28b4eb19d6208b27f1c2d905d53f8603781e301c93f7e01c83e9085201fc7eecf2b01553f6e0f2815c9fb33aa47ebc01d1c653f562ae85809fa711443474f7980de3de27e8c2a31dcd3d2615781e71e913f3e0f38e429f9b050c08f82ea9f970da41e24fc98bbe03927e3c4b702bd3e6e0f1806f1f353f1618b830f0c1d390e15e8e429f8715742e74fc18d3e1a223b8c7710265138677d869f1da2138403f4fbf822e04ca7dec42901553eee0848e32802f053472780169f73040c0dd844301653ede02481329f6b1be43cb4fb385ea0d4a7d7c75d0d3219e438c8fae9f63392410f4faf8102001c1e247718d4a1a6a2dfc22f0da61b6c38487190ee20e541e484e30b7d3eb626081529f57127409a4fa9829a3cd40c44fa78992058a797c0f307e63cba7abcf5702b93e960288e329f4716447d0c369078d3e7e0f186d69f0311ec2f84f5b9c9615ea7abc12505d93d563528ebe8d17070434586cd03d93d4608184410169138609a84e102993d2e08681f29e8b0ddc1ba860e9e8307343ae4f3780fa3acc75f4f2f88a211d2796c04f1c653b8e3ce875b0a9d3b7608684809db31bbc1634ecd82da3afa191c63706390c6e18d860706453b1677183c68d2701c43494ea780d23a9a72bc0691d991e9e04d8f448f470a647a8466d88a619b2331c06b0cc51e860e18ec484c30264130479f854a3d6a3cdc4551db91e6608b8f2e8f2b025479647938a42395a3c5c1c31f011e0e0e18f4a8f03070c79b477b889a3d523bcc0951ead0fc61f983f081030194040407d80ca01f2041c065010501fe032807e810b019404245798c2615e22bdc6130af5061e04b8186845b01a411640ad812a02b2131c09904c5062604b81888317025c0c543c980d60f221e3c06b078d02a604a80a88827026c20943c580d60f121e6c06b07990f2e03583ca846301a4118423580d208d2117c069045d08ce034823282a7019c0a9414d80ce05320a7c067029d054603381508297019c0a5441181361042055c0950155129630a84a48947185425144a18c2a1282132c09904c9105604d84148c7f184431f46438c22190a24fc615093d15f6309857c8aeb184c2ba45778c2615da3bbc06f1db11dd63c587808ed71e2c3b5473f8f161cfa37ac78b0de91ac63c586b08ecb1e2c3b247738f361e62392c79b0e491b963cd86e48d831e6c36046678f06199a367c7830d9d1a7e3c1869e8ebb1e4c7a046618f26198238ec7930ee51c163c9871c8dff1c1437f46c78e0a1b1a35ac7050d691d6e3ae875a8e9f1d743a747398eba1ce2394c75d0e511b163ae86c48edb1dec3b647278ef61c9a38dc77b0e351d9e3bd87668c031e9c30047038e061de23b8c7030ee11cc638187308e1b1c0c38647538ea61dda3b7c7530edd1b363ba86cc8ccb1e5433247098f2a1c2232ac7a30ca91e763d086548f331e6432a47978f2e19523bec79f0ca919ae3ce86548c031df430040178cd6005a333c667002d199633280168cc3198400b434d8662072c150834c9d4701a47514ebf8232019c75f4f9583823e5278cc0711e313a363178e8c9cc3028473044198146106205cc09d017102d604e80b4847701c411d424380e2090a11fc071047d08f6038823c848301c4120426b814209aa710c0a11c410576037815c82c701bc0b1416580de0592047c06d011d02ce04e80b28163027405840b7813a02da0b0c06f02c1057e037815e811701b4045418d813e06320c8c09f03213e76316864689b3014426c4e3180a638c2706c0711c193e6e15e8f029f331b2c0f64f9783ae1b5e03786d69f2b025c08b8197030d3e4e2b480348dcf1dec373467d8cfa1e0c7c8c6ed058d3e3e14d82c69de303cc7784f8d80de075c0ae4f8b8a063e2631786469f0f03dc1604f29839601a417c8f288e031d4c38047238e061c8a7c2c6850d6f1e4c35b4f83812a03b413b804301513e0608a816702953dfe01883b89efb027c0f08f489ef701c40eb830b02b93de60eb80e49eef07f410f46e18dc2099234ac06d00a2022a063c695018d3be6026806d1df13dd60288e349ee7014472c4f49821e1aa623080e4810f009400f80868123014c04846a18eea1a82349c065018e019434987830d523d240a54f7181323bd2395c70f0cf11a3e063872b0d1d)) (q (ReplayFast.packedGroup 6 0x6c10f80d50476034c1a98c21187e16dc1a38814987f0d1c4384c21813a028404f8d551ae6341c61f8277049236943f8835b033234ba471d0a9065a0a44015826d0146027400d80a118ea0d547e185cd043e17746108331189a20de47188330b5220da471c5b10b6e238a626cc4d04e6359a610c26d0056006c10f80d50476027404f8c0f102a21c42db82111a01303e607827319d633fa607cc0f18360be46104c59813a027c62c8c6a98eb0cb414887d101aa034c63a8c2aa05740ac3354c7581a603240f94c2b86a60d8a60ec0a1183a30ac0cc819d18e930ae60e809d01422fdc0cb8c2a8fa3419c29187d0a0cf0cf430885d50a421f5427890378cd6352e3c4903a99fb028c00d80a10056429267dc61109e21e743358739206d1f5630887d510c63c5471247d1867a18443e8885d1c4a1e243358ced814602842e990b2996f355465b82f91a95329e2798c19890e12825b9c48509ca1282148d0a911362dcc148880f0306237a3f6c0290036050a148c291013a028404f8c1910a60a3c1ad82e903790a4614888530a42148c45e88ad11be18542438ca719da04bc3f684f305e2127c305837f071a161c4724ced890e128427987ec994f175419e906696e721f406a802b04762dcc85a885285230274050829096e720ec67d8c19013e33ac5b94c1984da028c00d80a1005630625b9c26d0146006c050802b16e630667e1821e96e720ec064809d0036028404f87ed1c6633ec60c8cff194e33f45b9827106aa0d5c0b68cec99f7028c05082111f862392675ccfb05f2329a5acc2f916b2091c6534c5999d60be462c8ca5033e303a85fc03900f933ae04e809f19d2319c0cf8c1a98d31df43b38574983b0274050809f183a33ac0cf8c68a02f114c80b50bd84360a4285dc2ff0f2218fa85cc0a3014242d43f9833d1f86173440385d70ba642de3d2865aa16b027405082d1051d42ce7e188a8a14b3f0c2e7821f0c160bc2635c09d013e30b66168c6a98ef187c8594c2da14a31dc0ce8c2c99e31bec37946718ce21eaa635cc6b19e142ce17f8e690f2319d43c850af814602842e990aea16300e403f8f2b0ef142be7e18870a15b13c443146738ce61282855c62f0c9542a601480d302b91dd63ba87aaa07b40f433550a7a0ce127a635cc6b033e3082852c19703322ff2619c19d1865428e1598205047942861f782550ae2280284fceb5213b3acc0a5509b855a425284cc05901690e2650b8a07071227f2105c20b041a183a84bc7490eae154284ac1fd0479115e22b836d0b260f32849c5930795424612b8d88a11f0a940e98ee697c315242a68be0989710742148c4aa11b040414280b4a117077c0c650898c42196a843c10b210b07640725083821642060ed80e4a0ff0aac141907d83fe09aa83dc06f09a5402680483c4a0f33c3428c469d82661a7403f5077821a03fc60250758072108405550738a2a10427a3cf4708e941c63ad879c9f5701247d5506981420ad407250618a7e300a826c3ed093a413403f505f822a04645f7504d8d3a04d2767c0671d9d3cd60e481871e6a0532822c05f006940b62b290278c6a183a769c45b0b1a0f1a73bc1c31da60542474c101016923860db836091af0d1c7078e150cb9231e1578352916f384c32c48a58a661b1445288ab868640b2452c4df1ced22460f48550901715642bb47e7890a137c25046c5890a1b12393c5510dd31d6c3d646c589be3c2c25087370f55146e3188648885b04740c6432b85a20d920d3c727034e1b143f341a78dd222dc30a81a70e4e1e720d3c6e9116e194c0d387e70d8e1d7c216832b1016146c4748f8b118e14cc26f90448fcf0cac82f880a834f194c195880b012e02543f39069034d21d61a18f0a8fcf0cac405904d0d8e1d7c36187370d621374195880b0a3623a42a885550a66231c28187e7114a04c425283e902fd1ba6195880b0a3623a404b80950dd2194c43a84dd0a02231c3f3853303d63a240d286c10ead21d6374842d0a3e22ac2e888e1109f157482546e98e4e1e743748727012a026430988e10aba160c107821b04fe213a393c89106570cac46b80970136411c3a587370a4222dc243872711c2146c474842d1f16191c463860309be16043a6c37f093d1c9e46b809b012e411c3a687270a4222dc04a852311561744830432b91ae146c47480970136137429690470e961d3c3a4873f0f5a1d5c2a881e9204e22dc28088c70fce122c785862b068621d41958360a04f14b426e809b012e411c3a487570aa21d2c39f851b11d2121c8209027118e41be3178e94a04f137431184c302ce1f9a1ddd06709490ec61d88021077510b6452842d204e22da836c373076541ae3058586a0cf1ce43ce5027812e026c8339026a0d304c43f3506791ae1d2c39b84ef0a3623a4243849f06fe0e2c47085810c06191a216c0970136025446b851f115611bc823874d0e4e10bc21685d106fe3f5447050658a5a1542831c7350ec615d42fd849ea0c30e34218505f812e025482681a4a04f409c46b505d8c6e136a82dc637063d41661d29057891e12d282ac6090b06160402f83750765414e1d585869123202c19f8890a0a315742e4504f8d8a1e72826c1eb0fcd146e28d84fb0fcd412e1d285808a37146c46b50498ac200d228dc619012e026c296902f0a35411e296851aa08b) (ReplayFast.packedGroup 6 0x2db425e8bd681b7036c6ab806f09a601c46ea8dc7199e361c25e86470c5a18c44628865045220926abc0dd01b215026aac0dd01b201bc6aa8d6102e2355c6674d6181ba03646ea8d57a156150a6aac0dd01b201b48558d338a862efa263cbbd02de2d8a06dc4c701b534be037806d02ce2d8a681c2350d56054a404c5231011131e06e80d90a86131c74a4ccb82d2332a06dc32d1a06036c06e80cb1ba2147c2404d2d82da34e2681c0db20de1422680c06d177d2e26037806d16da34045c440db865a036a680c16716a9323e1278ce681b7036c06c80dd0a06150c683851b10ba34b46808d030bce0d9403680d9019601bc0f981b7177e333c0b48c8e9a5b036406e854300de21cc40388c49a0f01c41968d869a07340c6fe858f1bfd340e2c885931c1134060388e051bea16446cd4cff916e1d5206dc0dd01b60364196851b0f861924317854306a636dc1a387c8976309145d84c1f983e18aa67ec2290fc933ee2908523076533be03883e3049e3642676cc3b0fc533ae5be824d16fd32de12782571a4932266448b49049e320a63ac4c31cca127a635c7e50f9a0f043eb4c598f7a20940a488109897092c1238d58988b086c83582ea987f01c403782d9064130ee0388c218ab6168a60fc73b0ea93076719801f0475305e33f871507ba0f14003807e981f17142e3859e96b30a6475346638cc608ba0c4c0ef039a067428a8fbd1f0a0622471c36907a60f1246fc2a7045d212602688489187014c75248b38e161c82458cd33049634b2456c3730831062608b819d031122a614e80ed1dcd226e104823a9127072408c8152911f0a7c11a486d80ba0ed41dc84b10815215e0d8842c90a7073c0a9484d839204640cb81671f51212607e808a8dc7098c37188418e06176a419c7870ec615d2416c48f103718dc3074815809e02322bdc1d920d1126e2fd849b0af5203e2ad85809003160c2c0805f20d91fe631b84d08fef0b7409d82f08fe714b428b47f187360ea401a47c1803a3dfa37bcb9b1afa09d61eb8d7e81af42d4016c291005a035c44d861110ae210440a90a90146028440d882d0f0e1dcc13a85b70fe109d604e80a11b4e09d462440d785221f02016c6f701ae0a44016851f11be214c3f98521101d1fce456809d013e029c0c18c1e805b1bdc06b802d10a61fdc85480d501a6028c04e801b014200ac04f852311be203c0c18fc311ca087c1a9823b107608446078cb6805b0a4437b80d7014602847e1883b115a22f4429802d003600ac47283b9043e0e341088d6081af0a443ff80d68fb708442be40d7909a21b406b8521109222c419e87f30fb61fe424388c28fb713cc3ed47f98c2a027404f87c70f3a07a439c81bd025e128206bc86d109a0a443fc8e8d01ae20023fcc84d05221fe440087ff8c5e19223fcc7f90fee42a406a80d3019200a400d81f302860d4c41940d781ae034c04f88c30a7a1ffa436c291109a21b4324487d8ab2184c711486d8c5e14b446148638a0642aa42ec62d0c91213625b87f70522035c06a80d30a7a0d4c29983471b6d201e0a48cce8fff060c68747f981aa00ac11d47f78dee0a443e0887c8fc3183417647d583e60d823e3d0710aa11f0632487bb8146028430185ce8def1f0414886f70f8e1f5419e86110146028429087bb1c4a1e1c3b985d31f86201a3eac2910f8e1f8419e87d509e21fda3eac0a301421f542e98fc311651fde19e86111c1e1e1c3b987f38baa148c67647e185221f1c3ff84f10ff21d6c39c861f0c221ffc051809d100a1494243849f06fe111c235855503d20d841a190b88f8f0cf430890af0fee148485688630f3a1ce43ad87c7013a027c3f981e90fc206f23f9c0a3013a1554291885d10da121c3f9849e8fc304bc653886c8def0a443f0886d0306065406980c9013e1bdc3e347e185221f044268611067a223c2e987730f0e389432a86ff05ae0d1c19a81830fc1223e051809d0142027c7e188b311a6147c0c188a9014e307a426c7c1067a184405180a109e21f44426861f1cd21e1c3c287731c26174c2e68c3f110b175c32d484da15e33ec09887c6909717742f548478ee620fe3c386428ff30cf4308878f0f3a383c85747f38852107462246f783e607ac6774291865a0a4437b87f9216a1f0641f88850fe60cfc30f86110f82211c28f884b108a060c42688838caa1bfc782484d8146028442647c18fe6220c27a87c09107410c3e081311105221641f861f0a42211c2788e690f0e1cd444281b719f9221604e809f037a04bc441cc19109521362e88fc3109921c604e80a1217920ce60e8c6b066231623fcc6f7216a210237bc32d052242a406a802b0dee215c11d881b0ff220b4290878711061cd440d861f0146027404f882d09e21e3c3ad87cb1116121c320849f025e06f40f483570a46155443f841d0852312c60b82f918751fe640a881b0c221fe41a08f15105b187c707863f09ba13a427885b1110a220c449848f0c66135a40ac0a30142174c3f8cfc3111d1bde37b87d1814602847e146f78dee028405185cc8def238c854832d05221f4430885d718421fc437b826d0056006c10f80d504760324050809f102a084440388711c66234c0c18b591a0520560508d568fe30cf43f8881510660b5c2e98c750672060c4164c758c223ed2626c611068e1bda610c26d0056))) (q (q (ReplayFast.packedGroup 6 0x374065802700320dbc64983b309622d441ee83e3090232825a8c06d079e009c00c83b3096203740658ce709022d42649c5a51b82324c1b78cdf07c610fc6504cdf80da10fc5a84c9386de01b41ee83db16ad0dbe0368c9319be0dbc64b4cdf8b4a0f3c0138019096237041d94c9980de182430184da85f705b407882fa99270f3c5b8c0dd01962dc25f0c60d0c0e136a457c61d1cd116962d284730a4e41ec1e780dd0196120421f88af1b3601b45a98c9907ae324a457c3cf1c0a169217dc11905f51696239852720f637142d28dff19be2f844578e871be522be1e7806f1ba20fb41f98de319ae12cc25d88ae99bf149c6ff907b079e01b466f8dd107c20f6425c83d3115e12cc5e44cdf8a4e41ec038806f1efe0f746cc8cdf05d213046b5824710493a1e2a58d449b9f03cc12582990eba3b3c33c800300f90bde17b8e90993f0f7c1f58bc68b4b169464f8c9907e6325a64fc3e107ba327a2d2c06d0b4a2d3a6e2ce871b8a0f841ee8dce9b8b37141f98dc296ab01b478a8e551e9a0f645f143f796aa37941fb8de696ab0fb45aa4f8587ae0f8c1f08dee9e2b0f8478a4f7f80da2e1c2a58bde97c3149c0368b8517c22f527a6c06d1caa2f9a78ac3dd07c6380a76fc1fb1d4d3a9614f8ede8db3073c36c4e8d8cee3c3a743c06d176e2ef41ec8bba9ccb164c3f24e2397b20f4c5e64dc7848a2d626e0c4b11bf12ed65e083d5176922de31e88b70f0933d65e583d517cd2d561f78dfa8c030be46ee437186e20fcc1fa8dfa86e337cc1fb8df686df371c5a742fb833233d217bc593054e3b9c77283cd00260dc41b78ef505f60bdc31e86010f0916965a983d916a111ce03685a508e6355c5aa4d558e2a3b947278ee700160532239c47301b616941e7806d1b8235545ea447381b611ca473c5d700e216342d088e70b7620d25f5c3d517912f3e5f583d5179d33b63f48e691d0e190c30b87e50b6a33b26e0c5a51b8138262ad85829b830f3c6e08e0581ba032c240851f1bf12ec6304860309ad2e965d88ba49bf3008c00c8523028537061d5806d1b8239545f14dc180da0eac1e780db1e9a2f241ea8be29b7715642ba4d73854a1b62645c6331ae516962d283ab079e03740658c8b1b760fdc1f78dc11bca2dc46f94dc181b635526ddc3cf01b611cc06d8dfb1aab12bc2884c8b87560f3c06d80dd01960f5c1f183e1191637bc6f584811a0f147c2884c8b87c2036c1e785a51e9a0f8c06e80cb07562dc470145a587560f3c06e80cb0b4a0f5c1f18ca1192a2dc621f84808b4b0eac1e780dd0196325c64d848107de10fc64845a18b4a180c2d0464b83862fb2236c46d07de0f5c6e4446d9b760f8c6e043ab879e036c0368b7108da2edc1f9864b1b8a0eac7a68c8a99fb12dc28343ab96e201b42368bb700de33240b483f31b8a0f3c06d83ab0a1d33d604a803901561a243428efb1da21d7403e8227029530c60cf8d06984b309467a819d186130960cf819718493366352814a88db336423683f3079e036c06e80d90a1e150c67e4cd988da0fa41f98b71079e036c0378d551bf237fc66c8f4d19a605b469f4dff81b2032c6fec1b703e537e66aa846d07ea2dc40378df902d233726fccb7108da371e1fa8c9a9ac301bc656816918f5355623683ab87d20fd41f98b7108de0f3c06d87e90f9e190c3c3878d0f0a1d8c3b68e131aaa1f8c6fd8de7075614426aacd610fca35546cac5d71acf186432c4d618c3615642cc8579048e1ef26aac0710c66348e2b185a688db036c236847389ee13e43f4446d96e201b45ea8071173e01bc5b3846d08e60f3c06d80d90196143c25b8d23170a07cc1ab8bc3039e0be4152879f16ee06b40d58b3b169e025408a8ef49a470f3c06d8b7100da2f54288806f16ce11bc5ec83e7178e3d345a781670fd21f3c2da83ab0fc52dc61ee83db07b20f3c06d806d17ce144403683db07b20f745f383d1095a2f32208c36d08212d0e06c80230a4606323dbc06305f20a943db8e76966b2ccc5a28b3103322d0a599cb33166a06745b84b33833e065c5994d0781563f0409a4d0180da2edc1ed8bc099cf01b45ab83db169d336e00a8005202931d6037806d16de0f6c5b348a380da2e2c1ed8b8481b70cb406d86490c5a359c3f28dc700e231d46c3487387261c2433d47db8ba61f6a325c3dd07d236ea281d0190155036e32580db08d601b474088a30a061414203837f065a192c26e86490c2e18b46b38dc71a0e21cc63ac5911bb121ce43988b5118a12140a48c749147228c06d832d0c92359c68083dd1b8d228e038806f10b2348c19686490c5a359c4518cc119b616446734d23829241bc44f4865848e092c691835b1ab5192e6aa80db08d601b44328d571b2a192c0388d611b3d3656325806d1aae2f926aac64b01b6355c67ec06d17ca0f746fc4cd980de0f7466c816d1a89323e242849e90cb102c40e464b80e237f4196864b215635546ab862d0fae33f44328c8f097a36526fec631065230fa6fac3692015374626f84ef113d36de1228247175d369679d82c29a4701bc0368cb9172a05b46914d2b80e201bc0368ba3197e05b46954d9b9b3613ac27c889e9b371f3427387d69ae701bc24784d69acf037406c862f0a85036e19680da9ac3093c7034c8f80e201bc6608c8f0f7933f63de8cfd0f852196037806d17ca) (ReplayFast.packedGroup 6 0xf8c1ee807100c6190c3c7875b1f0a368429f82231c02315c229836d04561552332cb5507010efe1b783bf070205ac25e806f0fae134c29380db09ee1fa2236c12f00da2ccc0de87b8877f0dbc08a838100da11b43328b8703861e2c22683bf077a114c5ef87e50fae05345ed8c8b0d4e14fc3e9868717960e1c02487cf16ca10dc59e478b88da01b41b78665170e01c45d18381079e037406580630f162f9c1ea8bcb0a7e088c5ed8b3d06da3db4115478b80da2e1c1d58bde8ccb0e045aa83cf0a0d11b6036838119ea01b41b78167170e0f3c06c80cb004e006467d81f280f30dbc03c806d07020f3c037846d16c60f5c1ee8cc716e2332a236c36f00f205a466f806d00f20dbc0b483cf16e22eec03c836f02d2340203cc06d00f211b46808bba88db0e04036846d00f22ed2236c06d00de01e45b1838108da106c2198bb908a60db436c86a70cca07446ab8bbe8db31c7c209466580f201b41b7806f16c60e0408a80dd01b2053425b84c11a6508ae0208095022a070c5b280eb0d121a1476886670eba08ac0a5446d879e03740658480844703740658f3880f3088c03c87bc844f009c00c84450ff9088e1c083e307ba374c23683cf07020f8c06e80cb04463734219848084470e041f186d906de01c46c48ef11b5601bc6688115007601f4031809b08a60db411186a71ff236e41ac8d3b0f16070c5a782271dcd088e0378cd100e236240318665044a088c76581c3039e34ec1ac8db88db30e041f183dd079e037406586790e0a11b46e98481083610cc6e6845306da104a345c4c10fad14c60e88473898205321c0c473070211b4239836f00de0e04664816900e235fc01d83cf01ba036406580231b920fd41278dc30902106c2208c4301d201f433d8687015606540ce818d1a190e061e7836f08e60e04283835b0a6205a41ab853100e21a2c6cb8df71b62377c14c80f504961b62345c07107ea33bc6c88daf1bba0a6407986d88a6301bc3d9450781ba03640658b7703e50fbe64883e907de37da1c0c47306de0e0469a85071a6204bc6b0806f195a01c4694832706aa1f0c17c8d3c8a0f0dbc2398381025e01c4694824b1ac21ef21c0c3810d1614c428347b399ae0fd466e450788e60dbc0b983cf00e201bc1d58d9119ae36bc08a8ef104960a6433c86a50f06139c6f987b50a0d180624c81348a630eac345838108e60dbc038806f1b86364466b811506aa18047904507838604540b980f10076018c33c867b0d4a1d747578783026a12dc24c853101b6141a345c38106de03640118195032e1a2c0c68d168d170dbc0ca847307ea1ecc34547fd895a0eca3d9c02301b20632345c1971a31138634380a887030e040e1847306de01bc0388cbd02e603c401d83cf01ba032c240841b19ba0fbc1278cd300fa110433d8c150d0e2d921c0c47306de05cc078803b079e037406c80cb0046120420d84e11676147c291843f031a30943d987fd0d160fbc1c08b850d122d946284b8582e603c401d806f00c63bec03e8cdd169f3b4408a878b044a199a345cc4f1a2a1a2c5b24b3b81ba032c1e784430901138606e80cb079e1204239836f00e2138461c84411b1a0fbc6cb44e180de01c465e811501ba032c240841b02e603c401d819f16ca30c434484991da213843c18d93096e141c06d85290a46200a239c06d00de2d9c1b78bb708e62d3c5c281c3022a059c0a686ad0dde1a9c1e78b3b17a60eae2a583aa967701b45c280dd019612045ce8b930082012459d8441178d2e4e20d868700da01bc5b3811500e22e7c0318b65167611045e3843717262f445d3836b17552e4e0658019016209b4038806d173e2f0c1428b93175a091414c8f8696cb067c5b24bc38196006414380b0973b106c757868700da01bc5b38b8502ce04540ca8b9d167611047db8bc6975702640fd8664973b01045b2c0eb01552d3e036806f16ce04541e780dd01962d3c5b28bd316ef148c2404b6580da01bc5b383571786073c0388b9f06b62eb414c82f9169e03ec5b28ef50f3e02545bb81ad16752d9603680dd01b2113c2a08bd6969f036406581f2969b41ec3eb48e78082067409a4189809206223dbc4250155169602080eb186111ce0368bb7096e01b41e78d9b17aa0cb4287436f879e0374065806d08e616941b787b719ce12044738c97169d239e1e780dd01961204038806f00da11646a18b4d173a2d945e68dff03a213042c88b831ad22eac2f38df90b422f3c462850111cd35a62c8824d053203dc81183cd001e00545ac4d43879e0374065848100da0f5464b8b5699bf01b466f4ce786de1edc0368d3f19ce2f1a69fcbeb179a0f445f14ce797a60f9c5ec4cdf976a2eda64dc071192b18cc2d14beb87b62faa5a8cb6507aa2dba3dbc0710f6e2d441f78d97192a0f3c5a883ef0f6e169464d80dd0196120464bc4af1bf132565a883e90f6e370c64b82e91ad2091c64a4ca185f21e0264ac06f19ae1ef40b68dff1a85324e31984da815b09dc0564c919bc60fd46f34b5186de1edc64880711b1a01bc6698de7049e1ef40b68dff1a7d1ede3db83e307ae0dbc0378c9516a205b466a4b519bfe35023dbc47306de0f5c1ee83e30f6e13040e884591bd61ec403880631b1e373c6d685e70b4239946f847b780de335217bc06301e205b43d887e90f6e0bda1b7c5a5079e)) (q (ReplayFast.packedGroup 6 0x251c2d88e909b632c242738adc9b5f057c18d4dad8c2240aa4a0c4fb09d213dc4a04d9d81a214f21fcc53309d20fe26cdc5331d1136663a5873f0c5533262478cc89b2f1cfc3a54d9380aa02c243ace1310e936460f581a29b1f175c2f54ccb8a5a332a664c5011991363615685ea9ad718d42b3860e9ac33c447344d578c2240da6a1c6330c1d35062e987729a7f121458d4a2b945618f269ec7530e2d340632c8d010a9d34ee2e8838d1a2934d62438d149a670e348314d31898230225dac1071769339e3b787168ed3339c3b44d2f8a661962694c5590c363c1a68cc5890b060eb48244d178c6a0c8268ac615214d343623d85e89a0311ac67ec5d70bd133ee23585d70bd933de02b80b8910b22142f447299c3609fa218c0a70f3a1ca42184cf580ae02ca677c103016533b670e864299cf1ce42524c5788be315a670c4df163d337e319859e99bb14cc3e34cdb8806014c2054cd79c9615da515c7870e92382a2d7c5bb0b5e28aa66ac6330b4d26ce0c189b299a7188c29c8eee999714cc58b48a780c6229a5f5c61d17d5332631784d0998f0dec1b98580997b1864278902f192d310e62187aa996f182430184d0960714b42998b02982f13cc60b4cad89d213dc56c4c97890e1fca1f8c4970c1d0dc61b883f0992314b47464c7581f61a3a635ce670ea9315e23385ec98a713c42524c51859e0a4a627ce5d0c8519de33b8e6898871e247874c3b83aa039261cc2d10bd930ce3b987871e1d30c60338e76984f1e1c31e47fb80c61fea44ec0631139307627784f109be2b8260bc4ef09be250260ac4e912a52fae274902a91af189446b46b983961ae2370c1cb0dc104de0248136844716a41114bdb81ea305a458ccb7116122a604a88a897af03ec1634bd180d2423a3cdc1d10f352f3e22d8ffe97870a94794466d81ea19b23f1c46b0fc51c6e04e871a97770cfc74248e7822e239a056c04301592ed61568c1c975b0f8c5f543f79f0a0fda5d5c45b21252e9e0778fbc97430abc8434b9f82323cd25cec0ef1fbd09861508260972703dc7c7479982e61e623cac0390f292e160f08eba96cb01045b24b8382e634ba5bbc1d702bd2dc60918ffa8ef303a43bc4b698c2238925aac2b31c412d462c98662969f11a415b80e4893f137c24f4b4d83fa08ea5a1c5ad0422174c4054b3d855a090209bc49d026d1c4e3898001001e402259dc1fd047d27ee79580808463336c11848df8aba160a45bc16d1ae522d60798662911f1834190483386d20f2205bc103016d198e66d8662901311a40f385408ffb07ec447422b845630cc67b47e387ba0fba3d9c6350ab6167a1b8c3711ca90fc61b88be307e22f9a1b8cf1506e11ec61c6838b13f51c6e03680fd1c851b3e20088488a0f03f480344a783fe087a236c56700690fe630c88b68097012c1f3857107250ef60918ea8863316842cf83190c6605921d5c2ad04790e061f28429008a11341b484eb11c61c4438484f307210dbe2e885748447186c2ac88330c7d084e2c988de80c701bc036806307020f3c111836f16b6141c109436f879e0f8c03783bd0a0e32d2111c0630702088c1eb83dd07c60dbc03783ab087e33521dec3e307ba0eae0378ce086df0f3c1f183dd00de0374065848119c1088e03183cf01ba032c037806d044612041d58b688447018c037806d07020eac5b4843f16a1084e63a8b6880f31a24367821280c70e041fc83d707ba0f8c03c8deb079e141c1b783f902d21ec41c083e307ae01e41118115079e0374065807100c611b424084b70a3e144406d8d411b1e074422c80f1077a3b3c6d682a70bce37c21fcc36f070201e4253816707f11a2e0d680b287f30f3c0368d3f08d6141c1fc83d51705129e03c822307020dbc1e7846d0d16144406d84a70a4e3262345c0d9019601b401180190a42147c0f987b9031a02cc59944a780da140464d87d30fca16043f1838b0b562f32236c46d0a1d0bde0a686a71d5e04da113c487093d01e63fe822300f20e041b7822705ee05a41e784ad004e00641db83b3094e156c61d8c9b0c8a1432253c07100da0fe425385911742141c5be44a7916a04c440443f980da2f8c2838b8a85ef088c1c082f707f21404236c68b01b50fe603c822305ee191411387fd079e0dfc26e838100de009c00c83b70fa630ec63580db0a4e136c241849f0e6a1d5c2aa42f7844e1ff411184dd19da1e3c3ad8554844f088c1e782270a22147c1b78167044613741138ced0f1e1d6c3c6871b0fd218441e78511094e143c25b81c30ffa0dfc1c080dd019601c403784810a9e149c22c8c9909b6326c31b87e50b5e0fe417b8d9c844f0dbc0b381e9079e088c1c080270032036c26087d70a020ecc5a1843f044e1ecc23648a38cb2385473447fd87561ff2426c1f71b8d1ff61c08223095a0f741e7802700320ecc06c80cb0a4607cc45147b5838603dc76743bd838603c408a8ef104960a6433c8efb0d4a3af43c183c1077a40823d9c38107c60f74111836f022a0f3c3d984ad044e1ed4298878301b633f23dac02700320ecc20d803b0d4e1a1c5b28c528f670e041f183dd0f170f5c6f546658e6a127a1dfc515109908ae0cf8197184d088e1b783bf02d20e04111852709822d32111c223077e0dbc0b480db0fd1088e1e780dd01961994240841b07020efc1f0836f02d2) (ReplayFast.packedGroup 6 0x244c27a8b690f0e1cd41138a5699fb275473f8a3514b616c42d985ad14ba293c52c832d1f162954324864f0c061374282858114a6244c29983fb090a052467e8f8e9cff39fc7408a5c9cff27542d885b714b62964704863513aa44cc52a8e7f14ba16dc2dd8a59149e203c1bf83a521da294a899c9d505b2210c4228e8114ba16dc52c855b1cbd19ce24284e30ce544c609f8e6a8eeb1dd432e512f88ca106226ac60d0c0e1352896c4fb09e22452895ca6509e62472894cc570bbe1722893c5d71871449615a8352a2470c9c7355121867e1dca88fc611067e30ca88ec3271fc5446e02f90ac8dfb1bf428c50ed89c643b481d51198b26163c6e448b5853222d2338c6250ce239c276ac1d5013e043476a511781f611d27a7c0651e9d012e20e804aa22b074425d90a8a227116447146a9821201b40f386a8a223028415980e4a21f114c1b683c4a21b09ac10685c8a09b00ec8264fad83a23eb2885c36907a612741c851098206117c21b80b3220f008420c4c5d82e605b462e51058aba172a65cc16d197135160798080996301bc65884c11a89318e3858392971301bc5c4910518fe05b4631510582d205cc65951038c4619c4785448d822a12342614d2d999e34b45df5101881e172287fc3430ced3c9e0c18f26a1fb0b5c17e4efd81e207b477e807e917f14cc29688bea1f714cc3eb50f98a66227a725ce4b06dd35862788d60a1ef35fc2608d86a1eb05a40b38b8aa1e701c4037860b0c060c82878c0f501f205f2877c2d10bd543b63c390eb8e6a323a192c07100de18d46e8860b064930fe31a8c3ea1d30c9c18d50e788d6101a872c3a5101d2f6e2268bda97af0a745eb50e182ce438238dc1e70e3502b607680aca1c7046c5bb4fed83963fb217dc06705f53b2e0338eca9aab019c6aa4ec58b263b1410950e1838642a286fc3e9007e01fa804c16d17b60f7472787830026000c8044d418c263502374c54f0dd2197286ec04f0115436e0868f02a1b30ac48414c8d991a2ef40b48ccc98a314b473840af815e31427c3c3f717963e1c5f350d79ea2412286ac6050c0e04b2869c0fd016943462af839f0b01433e0b9816716c13ea630c8fa8a19b167430750cb88be12026d8c52d1b6143260ec81bc9c4318dc71050c79ade2f9c1238da0a0cf0874833502d85b240b2862c5dd0b950fc631983f0a15b028c85650c385560ac42e550c18aba38242ee907f0b9542f676e85f0a173014c0464e65819a3992859c1dd02bd42be29090ae974f01145d350af91be086c29188019002237a3fcc5410ff120062ae880120e142b61b9803498c3182c2c14b53a11e31f45a9816d18c142a608a814ca14f0b4414950a5857a0d4a849c4f11265423e5c38b6b02e632c25c3c16702d22e1a844c321063a078c0af4e5f9036412472f4c178cba39c460b508782663abc3964d9d819a3672289c6fb0efe144c19a4fa98c463ea283cc2b90479211e3088846a0e3157482885cf03fe410a40dc2d910353e1e1ea8bd49a7f3e1c69f8b0e94ff29fc2788a84a05717c481585eaa0cf389c8139066a0db18d47a8860ea0cf04e41764c4b8baa0a025d4cba91722312c6a750498c6e0fc2821c5cf206f178413550318b06182c2af856105e240be09c8034a04f0b6c16e80349ea30b7c813405980b23d42803c4cb098a183a5d4d007175140ae2318480a04f0b8401a502188c2120240ec0631039405615d823c9d0b13c427d893e9c2f186470b48a38c32228a6e7c0691b9d36c62998b1a89df36c474284eea0171fdc17882db0069401e128824517353ffe09f82f29ff72f046d5824b1b11197e32f90890a5a2c9a60bc6211551254e60b89529ff314cc2968a1c975335d46258ba88e2701ac3894fdf8dea1eaa7e0c6311f81048608f81210c1d2b5e30c8ad69f830b8418e4fb59f6a35d41278ba89f7b148c20c4fb7824a135a370c1fb0dc13ed612682571735310e6218d6689a3135c7ed84d099b7102c66d8e329f53188459048858c321ea44424e159c2a1e5a7c7c6230e82196256bc6230c4a2a721c5c38d07162b5a7c3c48709162c227c2c4e909f625725f5c61117d53dfe319860f08db15942364d6b9ad600d27b6c05f076a3d7e019821e8e831d042614f4d8bfe146279cc7351a0119de30c867699db33b42bb4d4b9e16352c3d54e7789d239da79ac05f1f6139d673a87329e531c1434246738ce6190a6cbc48b1b2e1462790c623091614e483c865c9e2b059c26147278e4e1972789c5590efd3c1e27590971c153bc62fb851899ff33fc2a8495b8a5a14cc4ad4ebb8452165a6cbcd970985366624585291b323c9a743c5f11ee6101a56cc2bb1135254e4a98ad909d624fa70bce171cd11ce639c878f20753a1627c8adc9cef18748184e6581c2120272fc4951c4d3976234853c983f307c2a74e559b2e382a721c1670aa138961148cc09a031d5c3d48d009c4312543074e1d9d5e1c4270ace670a31254e27384f912a5381609e821d05e137fe324864f0c5e1422680c6230a6634026fcc48b0a5218aa6f8c7f10b0137ae0fe85a29bcf1dcc7af4ddf8ab6337a6eec2bb0475374e2ad85849ba318d42d14dc79cbe39a21d9c01f00660eca6e2c55b204d370e2438f129b6313cc2774cad8c3e186c54a44ef928e13bc4ac47cd80c61f3260ecc1d195a36c26e0c901128a)))) (q (q (q (ReplayFast.packedGroup 6 0x16f4601476f84a646c22dec7170ede46ac8d991af08ce2fe48d385bca36b03d404051a78b1a30342c88bf5057601c438c86831dca20dc226806b01f6403c8d38b31020a03940df81d91dce0a6c5fe4ce799ce0f1a8d9cc0d0e0646c65fc91af86b62fea8d6c10508d613748d68403011d46b60298e34a3570f741ec83d1166246a66038e3117fd469e04d8c0301322fdc38185c5181946961858bfaa34716345ff917d07aa3b4c673cce70b791b8e15186e2a34344fc8cfc30717f53b7e04c8ede9f2304247c883cf0d293e467c880f71eea2fc27c8c2a7233a466c7c8519d849a302a8cdc59308b63b9436a83c7002a084a8ccc0fb054e092c1ee8b50a32f076c6045195906e302a8c9c453089a300c60280a30d5121062c7824d0532464c006822f10821b6a8c9c29900d23a9c75081f503f609b47308bf6877b0ef45fd4bd7a3222fea5e7c70318151c768518bf68e070a7407d844d00d60f6c38e8bd704ae09341298b3117f62fd45f98f751d822fc45fe81c523263b4c00786990e062f3a8c9c29d0e2e1d4c5e7471d853a1bac38e8bcea32346445f88f8d02462fbc0e5835717f946460e08b7117dd3a166058de984923dcc5f94bdf8cae30225e5c59306d2116c1e644f789ee2f2c1ee8de889ef0f441eb8bde89df13bc27b8e84a31f0bac735912d80b6050a32fc65b0c32197a895c91b129b17544a649138ba2244a886c48f09b534de12b82511add32ae70b88f8970334dc5c081711955316e0b8817702f2316a77bc0f11ded42c6896912a993b42c464e8425180942c6214841d180540fe19882649ff70da47694f1d838612f40a84d6580be0ee26a6c0e921611cb623a86d90e59211620e88449a47077c0964ceb9e3a11d2644c2a10d1d321e3168c418bba348a61ececf1aaa30d600983c497232cfc6b28d89048e2f0259fcb3f049e09245c84b3f9a9e09545cd4b39967a44fc7784b37967e30d459c824d166d30d6127825718692cfe6208c3d167d320e7da8ffa973307840c748b1916233ac5c54b97a21a17321becedd1855018630582e505c60b6c16e837d00c200d25c7c487207e145a5a3cc89168e2d5c1258c86968f320c1268b46971b2e5c5cc8d4d171a2e5c5cc8d4d171d437608490dc927f12741e9893ea31b05dc5994b99972e094c12a824917312e361268b8ca187430c8c5c5e10bd54626196864e979b0f741e88bcca30f041c04751858a5a22826a1c48f1a8531c624284e3094120de3e880a11de220da41dc6d90e2108ae1158c70906f20dc41d4c83849e095c6415183865a21728bfc6070c16167a1f7c3e307dd20ee41d8e8101ad3536127825704aa353241dd17f107546062458518a2ff02843e888e50b5a3bc44754c6f833a30a2612cc2518dd45f65f9857117fd45ee05180a10b9d45e677283c6a2ef0c9c06b51758c0e0baa8b9c3410ee519be142866ea2e33dcc1b2414f822a053a3a2c70f0e8945be69e83ca8e571cac8874ead9d5a15d28b6c68716c945ae3958082a2d31c3c38351678882406a281c0ef221e10842815165839e42a28b1c0f521bd458627d8956a1b711fc2f845e38bc6436a885c0492215457e3128347067e42da75dc6291d7545766c48cd105f236e27dbcfb709a1456e15c8e990476081c175489b8572226a831d063184d43f602a80b8a1b33c6474b90d785b60baa6bcc10503e5357686b80349aa711a486c4791868e187c2d88ba50f223c3a5d2c22921f92e5e6a98ba5172d354e6a9824b048e35726a9cd5304a235e26d2ccbf04a236926b3c52d1acd1d0631187410cb9456624286231e1614cc26f874091670dac20988b30725434e02690d2a18b0d1c16b83329de3158c8624ec58bba403260dc19f032e306a6dacdb50b2235ea6d5cb2112da139458a4d098132025c6844b5188b62d426acc4bd21c121ce01f836b084a21cc679c0e9010131f663e8d651b5609146c44c7d98fa094c1248d7498fb35641268d4e98e714b47098e671de21962617c1e50a89308e611819d032e30ba611cc23033e33ca637cc6f1801319e6338bf498e3301c638819918f931be63d819918dd319e633819918e501e65ff8bf51802116c0fb836907a63b12021c04304ee01e40564c3d849630f28a6c2e906c932fe01e914c9973095c0424baf849632fa263c4c702f205b46664b6196c205e40b68cc296c32ebc5b04b5d96ba05e465c4baf82de2eba5aecb9502de2d728abc0390151455608c814c8417082c135515388ca22b28a8c1c302da3bf28a7c29705894536128807ca297093c2c88662a2930db422983c6a28f00e403f43b5803a0ed2867c2d7066931760f28162969331748678b48876b00c41da514582ce2fea8a1c26f1d411a36386868c9fe304247f849b18a5a26c28a0c1e51c5944fe10282b3047542ce09190b2a27b058c0b080cd003a022a89dcb1109e22ca289ccf77226f0b64193805b05d944d681183c72267003c00a8ea69a7b34f42ed50ed88ba11442a74e7f823605826a5c2bb048133f60f1816294b303cc6d28080949f14a42a84845889611d2421c4e91a951ce609884a48b77210c42289d519fa39fc8768a5d0b6e16ec52c8a4f1c12203c10e837f07360e948138a5305da04bc48984f50e721292876ce7f10ba33f273fccfd13aa39fc51a832d14ba16dc2dd8a59149e203c1d2837f14a6) (ReplayFast.packedGroup 6 0x2fbc5fe833105423fa42f38c0b180a0fd407a844f1e9d3fa65fb8bf317f20a2c13789d284c31a9c3578ee90e323fa40fa81fd040a2fcc5fb826104de0d6c5fc4fe9847a162c6008c0b08b20f8c8304edb9db205445f881d917fa07545f78ed9040a3fa45fb402596623b64078816d207e30340a881fd17e600f403e86790d4a3b6c0df81df004a417c0a6503f966205b407881bf23e240fc8f98001000600f47658bf3053a0a8c5fc907f17ed47ce0b68ed9207e03c40df91f300fa002c84e51f3a13e019476c81bf01e240fc79b8ec317de0aa40ef8bfc9db33b645f680cd01be47cc5988e33003e469411d51f39db22fb406f8bfb23ee0c2c5a64ed981be47ec17a91f316623b640b6807b17e247dc0ea81db212a417c604858b18023eb426084590d5e1c641e551fb819a037c11d801f03fa38cc8fb8b30a3e747cc0668237028a302c01b8bf904a63e945f951f3819a037c043823c9db3302c59880df04aa095c5f98bfb17f22d34185830717da3b6425dc35b17e1054606f823d1816300411d82f50b1606fc06684bb23e62cc41f191fb181211648d28bed098241847288150a3f707940f381db17da3b645f851f3981638cc46180511ba645f448544bb9802037c11e8c0b180e0f7c11d82f50b16033425d91f3181207940ed8bed17e23b6425e8f1d1c661abc029871910662ffa8f9cc0101be08ec22c84b923e6241c0ad8bec8977301c0f181e717da134c60484bb120d47e622c8c00a3ef2fcc12a8c0aa3e712ec0df80df047a08ec2c582f51802302c0a883df0d5e1c64830509fa13e05b45f681e317fa07945ef51f188b6300284fcbf103b22ff40ed8bdea0c313041e5503f85ea081e06f8207047530c60df82a908b630c42608c0903c22fbc82f80971d9530c66aa8c310132003c5fb83cd0b16428a76dcc0b1db32cc40788bfd037e037c76c8edb04aa2fcc5a6909b05ea162c60083e323e630240f08bef20be3b3484f86af1c9e2ffc38c867f00fe001c3bd83c7180a114c8304edb9db22cc40788bfd037e037c0328edb05ea3a5c5f9803d047644fc03e81f517ee19e477d8c010542471436f84591812078481f8bee9db72cc40788bfd18020f8c8f98085181219e40f086a51d9a2fba76cd1f1181a2cc40788bfd037e037c5fc829b04ae369417a8ed91db53696598825717fa0a6c0788b4d17e600f46d2826f17ee3834600858b0b8a405c60151f1966203c45fe91f117de07845ef47a18f4247d689f809917ed47ce07881bf07c6130422c871320120aa414d8c05181a179c5fc51f1a3e206fc59880971802163422d83e30cd247cc12a81fd17e547ce08c8097037e037c34951f181c2033406f80d9166202f415182a9053a2fdc5fe8bf9040a15ec0f181df17e22fb45f7816d20fe2fcc01e82551e6e477e17a823aa37703d47a751ad9c662cc2012c4b70056009460084c1181211a47e781e723be38f48e18110a3470a5c8ef8bf8a34320dc64e8bfd1ef646845fb4c9d85360aa464e4f7b852e0a8c64ecbf9181a043c2318f6084630f8c127859104612ed689f8bf6806f041c156823d1c6618d45f6804b17e2479c605803700a2014c8be8bfb060e2ff45da8bff181630141f3804b17e203e40338107180211341b491bb0e223b9438491c507262fdc6078c9c9c6b152c6044bb580a62ffc2c5804b17e2302c17a8ff1180e0fac0b78c01097a3c7472888328edf46d412a8bf317f60c2c74b423988960dac209404b8ede30042df8c0b106e01b40258c07235a30147158bff06d22fec7ba8e3522fa007c00e8f7b17da12f45da8239202a468c60642398472374c80984d3143d2ed671a801f18161dbc0258c07235a30147158f7522fa16fc89f8bb5047e374c81c476f98163dd43b78bf2a3df195c60651a985f23a8c36d8719097a20ca2dfcbf5235e2fe46008c0b049a012c60391ad180a38ac5ff836907be164414c81051c663dd401b8bf322fa07dc2df404b98163fc47ba8c0517e6300402591ad2351478615d8c0d01c6037c32b91e0a3db073c03382f91a063b9c77a86d5002208d2681c00b001a340a7a1c4b70b160f3c600806b1e8547ae14a82ad055e2fd45fe81fb05f247a611a86ab1125479e0e181c523cb2fb41898bfca3bf043c60291df1802042c5f881071662043c60280e701a2033480484c123c712dc8f0c5431811477e2268c00a3bb2fec8edc35517f947660b6815d17d9059625b84c102c940160e881cd038e2fb45f7900517e1475e15c802f0252475c30790490c66090a8ebc02f0572166c8cf8242a3ab1c3c8cf8e0d1802162c8e9c3cb23a30f8c60551cf86aa2fea8e6cbfb1d822fca8e5c06d020e03928e4c1950319471e0e2829b0eb9471604c82a11dcd3da614c829f17f23da45fb51c388c6150a8e0cbfb06162fd2822cf45208946fe5fd91bd86162fb28ddc3c71da6162c2c88c0d17ea021c80a40fb81f60f443978844a3733cc460351b783ca057a8d9c3d117fe014c1e7808ca34f16446055193820a41dc59891ab04a200f48da416582ca2fb2103c1fd040e0bc281ccbf717e62fe4145826f04a6276a698c54d17e116f622c91931811012e1b491ab089a20dc8d991af0ae22fe407d8ce70b222fd415d85bd078a34c42338c03108a40e40254d31820a01b47bc80e517da076c69845bd8ae20da438887090096)) (q (ReplayFast.packedGroup 6 0x1b4c36a8ee90e3e3b9c132818522850c5e01286e1062e2ff28e8c5c1062e183a7d9cfb31cad46ce014872317ae46be5fa91919ef6302a18bc31706a53f668e78bf88e471c8c06886e117fa2f5c5fa812317be3f645f78151180a117c60184611812145460685a117ea30042c98a269fb3081c5988fd917f51c8e3708bfd0e462fec18491908e47048c5f78097017e11245eb8bf500d21a643918bab181a112404b80bf00d21a5c3a98c010b26176a5d5c44908d2119c6008c09235e300a370cbd717ea01a40918bef012e02fc0e58bab17be1b84224846908ce1a646008c0918061c8c8d7c51506da10528bcc6d320933ba41324f7b804a09341278bf923962cc2370cbab20922f7c0918bef17ae2fd409281271db601a40128f7b0c1e170c370504997562f7c0918bef012e02fc0e58bd717ea01a409281271db61a643918c092092300c28a9143882a0db4600504997de01a42e286e18dc22fda76dcedb004a30048248453180541262e0860f1ef7133c2a14bdf804600a401280e702a203942318c049757008c0148025181a2eac073815101ca30142308bde975730340918bef03962f5c5fa8069012e02fc8f88ee71dca3dec25b8c0117962eac5ff83cf217247445984f7b97be47c46008c5d17ae2fd42c9806902462fbc04b80bf03961a5c75582f50ffa08d472b8bf703ee46745f9907f17f12f5e8d291428a8b0a7c606845b0b16025c60583e317ae19a205fc295005e02fc2a2823a8b37301483b810f02122fc45fc8b3102da0f8c65c4545a2f2303460080bf018a044c014802505ea0b848d7858b0b36179414f8c0b2092049c5f6854518123eb43cd86af18061c642e2906117ee0f6c7bd8c04a35f02fc14a9197805e08f28bcc0bf052a00bc11d82a917fa467c05f5143805e08ea873c1531ca2443a866c3dd23662cc27b4c79b17d90b3e11e829f8b36433205fcbf505322fe40128029052a02fc1528bfd0046039414f8bf7005e0b3c73040bf80462fd47b48c0505322fe41528bfd054e30342348c0906b202fa7b4c2a7181a00942318f689ef73dec14f8bf49d730a540128eb8a13f0d5c5f843bd83a207340e98bed17de0ef45fe505f804a057a81fc2f923b93e8e15384c10b2647a23bdc1cf1df6019c0a891c517ee19e438781450016004c3ae82a505362fd45fc877b16623e8c851477b840a00dc89f471d839e019c0a8816d1fd240fc33c8efb0e1e1a940a58013180211343bd91c50b161c7281fc151046601fa7f4c1cf000e000c01e814b17e61abc84d87191f47162c3bd8c009e3b11441548ee69a8b092c6a24f0397fe30041b4844d00d6028c1e78151004a11947818c0d235e2fc4873806d020e472c7b08f65055e2fd45fb8bfd0b2607148bc91c49e07119423580250562472c2034ed985623c0a6f4c0f102f201fa131c2a304c5355604c9142916f35541e248338212023a239ceab0ff908ce1fa8c0a840f093c605415181ea03e42394025804a300205fc54b17e1021e1e88fca804b021c602802517da075c5f881e51c6900960438c05089a00945fa8069037e0544603820717e203e411984c11812079c0f08bfd17de417c15282f9012e3b9c7658ee502da2cc405f85bf879e0ffc6058fa317fd08ce0438c05040e2fc41198bfd03ce38d2119c087180a081c5f8844d01f200945fa82a5234e47b2103c087180a11340128bf50b7e07540ed81d916622fbc6048bfd01ea13043cf4151810e3014226802517ea12f40a88bf10b7e07540ec8b3117de2ff407a879e82a3021c2a68c04810f00945fa80871662302c1198bf91bd2021c598804b17e222dc60381510d5e20cc5f68c0102de00945fa8f1d040e3b62419c23317f2021c5988833181600945fa81e31ee62ff45f982a503ee2f0c11748b784662fe40438b310802461a419c6db02a31c6445b8c0b010e2cc40128bf5079e10041fe8c0718022ffc2c88833097212f40a88c088467302c0438b3100962fc40128bf5037e093414c80f7116e0f3c20083fd180e30045ff859106d244d411984590db6302438c81e5079212f45f64bc38b22300245bc087017e2cc20a8c1e517d902fe066808e810f302c0128bf5049e02fc0788bf103ae07540ec8bed17de2ff417c88b7010e2f0c72780050cfe054245bc0bf01e62fe484f85e7181902fe05f802517ea093c0df8c010b220f8c89a82a517fa22dc1038eb3010922de0ec81e317e205b45f640bf804a2fd412780bf116e3b6e8fc8c08916f00945fa81bf03ca079c0ed8bed116e2ff2119c0c5004a2fd42c88459046630240f281e717da3b6617c8bfc99cf171460148b7916e2fc2618c0f701e611ce5f8804b1661081e0df81e303be079c5f6905f08e630220a8c08307c63002043c1d703aa2fb475f8bee804b00948d28206804b00940a88c0d1db203346058c010b1a339c10382f500962fc40a88c0d17da021c01b8bf901ee30c4130d19f17f9021e0668086804b05446068bed1662427c0128eda82a32fb476c80cd01be3fa411e823b02a2162c17a8c0119ce2cc40b68bf117f607540ed81d917de417c6048bfd04c23eb2673cc0b17da012c719808f17e2014402983cf02de2ffc8be8c071fe20da4602844d19cd3fa6066801f1c662cc481f8bf11fd2465a81fc02517d93fa60fe8bf3007a08145fb80991db206fc5f881d503b2) (ReplayFast.packedGroup 6 0xa40128c05202611845f880e503860424598816d1ede30040348bed017e044c767871301360f5c1a6cc030a7e2ffa18bc02300520094073815101ca11846024315805e0d345fa83ab0572477c1a68bf507560ae40348bed03a23004260807b17de04ac09480bf022600bc7d686af0e320c5c77a80990136003c5fb8c03079a162c12185c7062a183a18bc02f062d0eae1a68bf5005e2ff41d5854518622fe41568317862e1c8e2c5823c8a8b2ff4600811300d22fb41d581d1098202fc77a870123dd0eae1a68bf505ea01a4293807b17de04ac017823f0476324c8f0434d80d22fb41a682f90e462ff21a6c34d17f230041d58c0d0b2615140348bed03a2130405f8113062e340c77a4723869a3f622a2cc0100d22fb408982ab055e2fdc5fe82f90a8a3eb21d5c34d17f201a45f681d11802130405f811305622f7c3808ef507560be45f885bd86b22ff21d5c34d17f20ac45ef806917da074460084c1017e044c7678ef5075645121a6c06917da074460084c100ce02fc089801d18620d34598804b17e216f460687011d9e1a640b787190b7f301c2df808c8e03026404d8ce717ed16f6618806917da074460084c1017e164c8ce8184869b30c40348bed03a2300426080bf0496084e8d38185a04644cc1e6407b842601ec606818517ea01a45f681c9012e300405f8113004600a401282b117be0d3407291cb0216043c5988bf1180a05b42268bfb07563b2a1a6c07b181a01a45f681c9012e300403380bf0892119c23484630d32300c6048c050e320db426090cd0789084e0348bed030a2fd41a682f917fa0bd45fc8213004a0d4a1a6cbf9042606145fa8c0100d22fb40118029004a0d345fe8701089211342de80e520ee2cc43c08bf08e032fe4618807b181a01a45f681c9012e300405f8113004a3bd425b84c11cba30221a6c213186201ec606818517ea01a45f681c9012e300403380bf004600a4012834d0d221e7c38f84b7098230245d584d99b3a03921a6cc0100d22fb40118029004a112422680e5180a042483b8b3119422fc2109cc3100f630340c28bf500d22fb46008025057a0adc5fe8bf705f20d3422c8f01181101ee0c28bf500d22fb40e48097180202fc2c9845b042613645fc8c310e4601ec59882f917ae2ff226cc21301c630040c28bf50b2601a45f6802505560abc5fb8bfd03f647ac17c8fa323c5084e600818517ea164c0348bed042630c418b903f17f1084e600845b030a2fd42c9806917da072404b8067017e1a5c34c8eab0e3201ec26c8bf9233a1c8c1098b31002a00141e681491d8513660348bed030a2fd481f807a87570be48ed407b9802116c0348bed039202fc04b80670d321c6434b8eab030a2fd42c981131d96395c11a919d002a07dc5fc83c717e60f3c03d84d916610c5e600806917da044c0118029004a039c0a880e5180a118422f8c090f36300a0c2c02f062e061461883ab17f106160c083170e0200bc69882b305722fdc5fe8185069934c618b91968e0330040348023005200bc012844908b611646068c090576090c07282e1025a125c6ce4317805e0c5c15c859ba33e08ea18bc31718150d360348bed012e072405f80670d2e1c041a64317830230040348bed004600a40128d3105762f7c18b8449089a039460290770b36043c0848bf10cf22fe459886a51d9a05b417a8da4862f01a40c08d3105762f7c5f681c9012e300403380bf022600940638e4f062e3eb44498c09096e3972698d0d522fe167c304812c985f0d545fc4bd7855e0ad45fc8bf71862092c76f4b5180d22fb40118029004a3d240878bfd1ec20be45fa484d809634c23fec16d17e101de03b8bfe8da71b4c04046e184963514369c0050459151635587fc862f00bc8ef42659dea061617a823e824f2cc403bd00f181501a6600818500d2303415d8bf500ee0adc5fb81fb017e007406782b117f2049c8d3822e824f092c8d64077830a01a460682bb17ea048c5f782bd17fa0adc5fb833103f602fc8bc4069830a049c5fc82ab055a2fdc5fa83170da601a42c58ea51d0a081c5984069862e1b4c0c2812717f20ab45fa806902462fbc1578bfd05562fdc19881fb04ca025c05f91f10d2230042c982131d0a2cc403b893a862f048c5f78185024e2fe41578bfd05562fdc19882ad17ea07ec05f9048824f300418b8bf518621b84598884117f6048c5f78125024e02fc017830b0a8a08fa420c25718151b860c280cf1fad0c5e8ce8c31062e302422e86e08e4730c42c9884d17e62f3c7c88c048dc30994034812317de025c05f8ee71dca1a5c75580251802164c1098e57002a0bd41e684b702c50c5e8f88069186209940918bef012e02fc34b86ef062e2ff43708b3100962e4c5f846e184ca01a40918bef012e02fc77380251802164c8cd8e5707c20bd47d38c06862f30c44208c0a84cb061407180cf02462fbc05f8023005202ec0e681c1039630245f88bfd1f9e012c5d082b9181a2cc45fc8bf5049630045a883e1180e132461741859802061460691b30052008c012872301ca039c3708bfd17ae2fd40918bef012e02fc2c9845b04ca2fc40e08fb284cb039c025907723562d445984185a36600a401180250e46039407386e117fa2f5c5fa806902462fbc04b8127024a02fc8e88c03062e3b6c30785c306a62fdc17a81fb1d46))) (q (q (ReplayFast.packedGroup 6 0x2fc40368025046a09945fc423597ea01e46068c0b106e01b4012824d05160394231823518090a2e605824d1802164403c8c0d00962fc415b82bd17ee2ff41458ea48acb01e46068c0b106e012c5f8806d004a099603d82b1180a0994072431980a638ca137c079181a012c5f882bb1a96428c80a909523ce2fdc00f8bf31c660264600806b1816039c083810917f2301414b826f04a61134750428b8daa1bb45c94079981601e42c68c0080f3302c2c98c051c563fc4603828b17ea0c645f9824900f10c662c98c051802116c6058e2b17fe0f541b483c70e2e3aac2cd828b17ea042403680251f222fe418c8bf71d0a3a9218cc4791ec90a2e18c81a70b36300422d8c0b0b2630147158bff07aa0da41e38719021201ac41b804b17e200948518bf705460a2c8f38699186216f45fc428ba1462fdc6058b3d16762fe41458bf304a609bc4ee43199802116c6058593180a38ac5ff83d506d20f1c772806b0bae20dc0258bf100da00dc01285a10b7e01440fe80350aca167c18c863517da3a5c89f8e9903862fe45fb8bfd186247122dfc5d70b42166c2c98c051c56042403680251ba616fc23c91108b7f302c2c98c051c5645f42cd8109106e009481c85bd88f23d822cdc593106630122c9cc0118161c0c5fc9187109a301c6008c0b0e062fe41ed815100962fc41ff8bff08e6152c7728c090e5e3c0c4228c028a8b00dc82f44d980962fc401b854b0a9a46e46044473889a0f447d0445780962fc4132c4691c6908d66008bf5053205442248bcf181a119c2348c031812433411a91a7226908d601b8025038e07445f88bed009608d4598910f0e2e1c64755868304ca1b4a1d5c1c717e10d366068469181201ac0a8844903fa08145f98bf7052e3554802831783a2074c8f24315804a0c1c7b0430b82da46fa183cb3d02162fc40878c05059f2fec17a830b060e2fb438e8bfc855b00f40738de901022fc4128810b17f1099617a815c84c315742c34235806e00947e341f787f612020c2cb31028f03c45f88c31236102fe1f18ed280f7043c76c4069889200942a04037980201ec5f7803708b2114c6048b85180500de03d8bef00d22fb405f8113004600a401283151812051c0fb8185181a1c0423480e5006e301483b8f7d02122fc45fc8b3102da1ed201bc037046a2fc201bcc01006e2fd48d580290046061460683151812354c5fc826100962cc48d388b484c30614606803717ea0c546048023005208d45f8804b1aa62cc41258bf8846b07dc0c28c0d0e020c546048317028e00dc5fa8c0100d22fb403380bf022600740e190091d9e3b9c598816f1dca16fa0c2c315181207dc18b814700f62fbc600806917da0074011818517f23df4602823517e2402472c8b30846b07dc18a8c09030a2fe40a3806917da00dc5fa8317017e30042c991ed0b790616600803717ea164c18a8c0903ee0c5c0a3806917da02fc0118029233a06140e18bf10096404c5989199180907de0a3803717ea30040348bed017e08d40fb8c0d0b2647b45fe82af056a2fe45fb919d179e3a9460286db0e32115c5e5834c846b038c0a3803717ea0c546048c0100d22fb408980bb02a230c46028bf916a20ac41558153181a2fdc356859308e507de0a3803717ea01a45f680bf02260af415b8bfd17ee073c17c8f70828f0c546048025096e051c7378316828f30040348bed096e00dc5fa83151812008c01481470386073c5f88bfd00961e045988c0d03ee404c602919906b22fe20fbc0e31c79051e01b8bf51802051c5fe81f7055e0ad415e8bf917ee303404c81fb0b2646745ac41f7896e098401b8bf517f6051c5fe8c01234e07dc8ce8c2e83ef00dc5fa806917da019c05f802f1dbe3a9c5fb81f71cc22fcc83f826d1d422fe20a3cc0100d22fb425b803717ea0c5460482f9028e08d4606870108d2469c05f803717ea00a48c88e56846b051c01b8bf5062a302403d8bef180201a45f68067017e008c2c982611dce395c77286d5233a08d45fc801503ee3df41e38bf3180a0f747b98b3084c30c5460480230052009404d8c0308ca13620a3c315181200947374037862a3024012803701c63dbc1308bf100962cc40a3858b00d22fb40338037055a2fe461880bf05662fdc04c82b917fa073c7738ee523a63002130c037028e0c5460482b317ee026405f82ad17f230c40348bed00ce0ae45fe81cf1dce3b440718113003a00947b7878323c22cc47a1808c828f0c54604803705662fdc04c80bf055a2fe4618806917da0ae45fe81cf01c6044c01780251ede099201bc315181201ec5f7812b025201a45f680bf022600bc0128317028e00dc606829f0e0211a412182f51dea073c5fe91d70a8500de0a383ab180201a45f68113005e00dc59883dd232e162c1e587151c9e08ec17a885304c1051e1d58315181230040348bed017e00bc25b8545028e0b3c6068037166205b45f885c718061c8c33642cf80f62fbc0958129005e0b3a2a2c3ab062a302418b807b17de04ac094806917da02fc089802f0a8a2cc40258bf1038600dc606829f0e02090c17a8eca806f3004034802f0476302c01b870317f115160348bed096e0c546048317017e044c01785450d26073c5fe802f0b351e062348e3c8b8f119471e4545862a3024012809b1dc2300a1d5c31518120c5c0348bed0046) (ReplayFast.packedGroup 6 0x39c11980808297052c7598cbe824f01dc005800105ea001c5f681cf00f2039c0258b31024e2fe4087810b180a2fc41f4816d213a01fa093c07701322fdc03c80e700962cc409386810dde302c12b82c304da2d52093c04b024d01de17a800717da073c03c80e700962cc4032875d1dce19e43648ed104260544104807717f1084e0038bed039e01e40258b31006e009483b8bf11d9a2fbc8e48ef68413001c5f681cf00962cc403c80e70196032401b815117f22fec181830d04122fcc01e825104663d3a104c1fd2089054603c804b1662042c0a84165800e2fb45fe81cf00f2039c0258b3102ca081e1038d7282cb0bd40038bed17fa073c03c80e700962cc40b68bf120ee042c5fc824b18020f741188001001a3ac46a24007800e09bc5fa4007980205943878079000e043c6028545096e012c59883dd089a469c1e5416580f2001c2a2804b166205945fa83070c66084c60384c504123c640b291c08427151403c804b1662001c0b28bf5060e18cc33c810b17e2043c60280e70196032401b83f302f20ab486f8bf317fe3a5c0fe83112089059633c804b1662081c03c800702162fc40878c050a8a12dc073804b1662059460384c91802302422681c704260a945fd8eb917f905961f981790109001e6008bf904de2fd414c804b1662092c2a284b7000e19e43878ebd02ca469c117801507910596003867917f209bc5fa82990a8a12dc0258b3107c2301c8d384c904aa3022003c037004a05740258b3117f209bc5fa824b0a8a12dc03c80e70196032401b82f50c6e001c60484cd0992301c1f082ad01022fcc01f81651c9241145ff40078532012c598824b00f2116410981c717e241dc8d581470dc2001c7f586da842701e4073821284df00dc01291a502b9095622c870f00f2039c0258b3100ca0f2c1e683dd001e41dc1d5875c80f301e46004243807e0fa48da423583862fc20b2c037004a05741828bfa80f301e4061824280f3012c5988079186205945fa82990496469c11a8c0a848701e40b28bf50532012c598824b1862090c2c58c0b046a01a622c806884a72ec464d424380f205945fa804b1662092c605859107c6069c45a87a300d301a4604423180ca1d747738f4f1f5e19e436a8005010a0524116416582ca01e40258b3110820a541598bf705722ff40718c3104623bfc04c8c3100962cc403280250eba074c2a08c0884630aec8f88c0c830b341c810416580e200940b28c051dae300c6008165180a01c40128185181211848ca80e4830b05946028071181601e40258b31004a20dc0728463181a163414e83bd0f4d0596038807900962cc40128c0b106e095c1fa80e502ca30043818c0d069a11a423382431812300c17a8317237e1304873910f00061c64341814682cb302c60080790e061794606407997f201e46054151859e2fc20a3c3dd236903ee8ec8bf080f3012c5988037004a20dc03c858b0462051c5fa8315213603ec5f9803d180216341f18c0d0102119c234867918063024387910f17f613048de8164828f2f0c03cc04b166201e40388bf5049e20d45fd807906aa012c598807117ea093c037814717da00dc0128bfd064a073c6b991d909762fea03cc83700962cc401b802500f2093c12a8bf517e62fec7b08e9703fa0c342248303028e41145ff8c011bea0c2c25d407980f206142d0818500f220dc0258b31004a3d842248c0122fe0544602845f08c246846018c0904de3a5c5f9814704a509be0258b3101360f8c18b81470cd105460258b3107c620dc01b815104a62fcc74b81fd0c6a41145ff8473007e1c6434191b4830b20dc0258b31030a2fd418a909b17e603ec1298c0084cb082411e425380962cc41f1803d089200dc01290170102300c33c84650e1e30241e59061237e05920c2c079181a012c59882a7030a300422d823587c6198a07dc04b030901e641b804b1662009403d82b1180a03940a883f50892119c2348c01180630247a9809b0e2e3b9438c8eab0d0603ec1189017007a2fcc84d807917e908c60258b31049e09545fa909b17e503ee012883700f630140258b3108ce300c6008f530e321a0c38b8eab1dca026c2348c0908920fd40a8807917ea167407d876f00fe2fb45fd835b0ff903ee0258b31006e000c01f803d17fe2fcc74b81fd208a0bd41888f6880f3012c5988037004a093c5e88231010a2ff417a91d906b22fc2025c04b00f215945fc4079809609942c58c0100f23034605883700da00dc01280fb180a118c71580e517fe0aec15b82bd07aa0da45fa8bf717fa3fc41268ea5180e1b6c8d4871917da3f1c1e440fb809601e46068c0b106e01b401282350576115c072404b84ca162c6008079181a302c41b806d006e033c083810917f2301422683db04de2fd42ce804b04a62fcc5fd8051169a07f41818035053e41141b3837917fe0f1c6018ee501f5012e0848c05009613645f6404b84ca01e46068109180a041c5fc80e70b163004605804b17e2152c604828b053620245fe428b83860f6c226806b1dfe1c3c3ae800f078d09be6008c0b021230141ed844d020e2fe407380d1019e09942c5883700962fc47bd8299051509966008c0b106e012c5f8826f17ea164413280cf01a2039c08381091ef62fe46028299089a0f6c145c4d90c9644d2132cc0b04de01e460688370096)) (q (ReplayFast.packedGroup 6 0x1a2e07f868a8e47016c73c471d83924552002c28900091c0e13891568e03077c83444f787aa3fea1f9c605111d031606284f707c20f641e98bc8818b03141f983ed07ca2f4a1f9cde307e62f1a062c0c51bc915f678d857c8ddb0e3427890628dd313ec6278e88862f1e7469a874f062e145a280c62f0a02191a314c62917491b8616990da8db714cc1a38eee8dab052434946d39e2222ba356c52d0dd11236242861d09e239a46b087870f0a1e3c39a873b0eb631c464784c3091a153c02481c302ce04cc07c869f1f311a4e1a382d722051a3630a903c8cfb060c70a422d8c2a08b2336c611186519a62ac8eba8cc7118c00340c5818a37ca140c341014e386c140464b8baa45ca2f2c55d215e16fe1d185808603135c08d84d0857308a40a4830084cb0c7c19082b904c916f66938cbb02da2e6a2cfcd71066235ea2cec5590485166e2968e888b270b6472f4565868e29322a2c2d70efd1466226847489b301141c8868d015512ee7c5892e82fb019c032817c88af13ec81d443189d222ba211ce6306c50f367c985ce8793113480443c182ea3eaa170c4c918b90b7e30582e105be37c21dec3a30b110eee74183af8f521bec3a48f4d06690eae1a0833f14990e1e30a83ba869b0d341c38a0c873f007c0178142871300bc01983b31a320eda1c3c389069a0e1c500436f827a04e4236434d8f620e22192c45f08310c5e20e84231dc50c5608b904c848f0a9412391ba86231154839430d85b240b46b5430ba06a1602183c33f209e2eea182c05519dd0c0e07f82cf80aa02ca03cc07920d60bc2161c52d19fd0aee2ea85d114d50ace2a88c6b0a2d0ab629690970a310a7e14f82ad16fe091c69242ad84a209145be429f9a422dec1258d1e851700bc00e821e85070144046426f867e36b212bcec5181e3bc212ac5e11f91090e1c6836e847717746864235a26e4472119c2d905d6416c10c8159006908c62fb903c845f190c0bd86b30f1d08b6098903c840b13ec102421389e24582104c0a308ca4202103c5291e0d081627584f31611074e2998b1882cb07546bc4135826a256426f896082a30784770414b991a052c62f817716c5052e0b8816b169504d62788c14824f252427889508223037c11e40fb85a20d7a062c4f707d22f52060c4c7170101e61cf83af0966402a03bc3410baa10c203ac3410baa029c39440698d3e04d2025c5d721dd00de10c814105e1009630586030639003617582f3023e01540dd80b30a3e050a005c44f03a61d72003c2bd210900160808057016a148c775400383be4322000c00305ea002c5fa800717da000403c91a31769000e0038bed00962cc40018bf102da01e40738037004a00145fc8c0118160f8c65c8e190cf23d545f740058002001c5f68079000a468c5fb4005801a2ff40058bf5000a001c5f6804b1662000c5f8816d00f2039c01b8025040a38645f78f37007a2fcc1418e60801b01e40878c0500162fd4002800717da012c598800317e205b400080c50182039c7f4807d0cf21dec66c400b97f600041528bfd053230ba002c07901a2033c06491af00062fc400080790192012c5988025000a2ff414d8c9d17f2301416780748007000403c810b17f20a6c5fe829717ee0a74606829917ea03140038bed00962cc460080030cf2475425b84c10f023022001c07902162fe4600800105362ff414c8bf523264732000c00100d23002000c00b00022fd40018005a33e012c5988e9923ed000e005800717da012c5988005000e2fb4001823500f2000c0038bed03922fbc005803703e2422a001c00117ea00340038bed00f2039c0258b3100ca3b0c001803d1d962fcc17a80fa801b00dc01280971c322fba000c00b00962cc40038bed000200165fd816d213d0006006807901ce01dc5fc867d001a01e4073804b166201f408880010009044603c800717da070c5f8907701ce012c598808523563002002c07717f200340038bed00f2039c0258b3100ca1d747738ec31b9e19e436a8005010a08bc1e08c0080ef473c005400d80f2034406780c92321002e0038bed00f2039c0258b3117fa073c0068bf902162fc40b6800b040e2fd2005c00717da012c5988079001a2fe40858bf100163a5c5f987a100eb012c5988e9723ed0036005804b16620034128824b02222fcc0fe8bf4801b01e4073804b166201940038bed17fa073c0068ee70daa3b443ae86c90cf201dc5fa82f91ae61b841098075041101de005804b166201dc01e8bf301f707f403c80cf047501de005800717da2ff40e7804b1662019403c80e7001a1d7433c80cf006e009476191d917e241dc5a6823117e500360058bfd000e2fb403c80cf019600dc04c809b000200345fb8c0300ee2fcc0ff911b17fe044407d86791d7a049c5a68bf4824f0be4116411180f2033c0258b31049608ec5fa40fb80f2039c0258b31006e0094121807d20ee03ea03bc00b000e2fb45fe804b1662094403b8bf505f2204a03bd1f50017001c5f68bfd039e01e407380cb00962cc401b82f502ca2fd403b80990136002c5fb8c03040a049c5ff911b17e604446029077021e2fc45fc816d0295044601b809917ee081404d8c0300f2032c88d8bf30016000417a800717da012c235815117f2044411886790d4a214c25b8c011f5a171c604423180962cc4128820980f2) (q (ReplayFast.packedGroup 6 0x1d6c252812f17060bb42a8852717c110c61f984ad0a150fce011806d080d0be64128b31102d09463de85211b361fba122c327004d066e41487851c2620446288347102d062600c8838804f43cc5d94023903a006600c88a7004e00640cd889d09ea018c0c488590a22383c3c7875b00c601bc0368023113e41ec293855103d20914263419b804e018c00c818910b22da43c7875b09f61484450859b0ff50626013801900c6062444f84ed01ba0364287854321f20c9c6ea41898032009c0c4806f091e18dc26b905d09ba149c87f806f00e243a20c4c07100de22740c490e909ea0d0c33b85271789062644e84f500c6227c45787870e6a2ebc3f340278f9a006612886c509d2187421887870f1e1d243ad8019004e147c29087cf0f721f742948e771c16293c6e3819b083e2faa013c0190d8a094421887870e6a187427484b700da1f4c2858bf9191d0066362825107e610c43c7875b0d6613a425b848d0032142c434802380de052466682f90fc9006606e80d9019601bc01380230032147c29080b3083207cc0c6880310d207ac7448149196205ec6088caf194a1554256818918451236218878f0eb61e1439d84e90a52122c744862b091a1fd4290885e8d8b094425b83f301ba0364038806f00da1fa443c84eb0292236c29e852916da338c6678cc10496142c2578cc506b62e22128c25111b60fcc12888790c4a232c06e80d90a5a150483d84dd0d8a07a444b87268d8b09443f480dd01b21504465907b09fe0fcc5b0425187e6094436287c909f6115c3c3878f0e6a1d6c2a881e909f6037406c854117121f5c29084af048a1f0a3ebc12f0fae2d6442f88d711011f5e43488d7110d1f2606e80d90fae150483d84dd0f911b161f98891117d09461f986c504a22246293852d1932235443442518c32224445c8361068619dc5ae84dd0b62094245cc0d9019607a40f98d610a421f4a448c4fb08ae19dc3c783430eb622441b046c581ba0364037806d0a861f5c27d84570f1e1d6c45f88911a590fce038806f064e44741f9831b21e630fc40d83430d8a232c3eb84fb1c2e22e42eb88c5a0fe17aa362c0d901ba0c9c879806f00e20fcc40d854306360d0c891812f019601b446287e90d8a14cc29081f31a592316037832700e20c6c1a18842917323142d88e910bae172a362c8b90d8a232a5fdc34117852fe61bf840508d643ec6e34bf7918e0d823e1c7f503d61f0a5face4f17b52f860378be0978b32645d947c98f92235c3e1417d867e05f25d9c07100de0c9c1f9881a975f04bc8914b6b9af62ecc1278db8848b0be412248d58a5a221c0388791192a23525b0c8b916c214b446d4b6190f218945c4812f11b6329c3998e130cba225e1a3889696bb3a343f448658286448a14fc14305e10916038806f00da2d4c174829f16c209145ae42f980de01b41ad83551a562d4c174886516d60be45e247e580de01b45d78b6a84a309443f24bf3836e0caa5f8c5ad1b7513962728c8e975f01c40378baf19852e8e037806d02ce05cc5b74253889a0f12128c06f04a50916038806d04a209145d14be389d21b4a5ecc0bb00fd1bb62e886ec95b301b42054a2f8ba215647254a2d825e30623c5c251174516e619e833f132516ae2d5878b165216e4575478b8b6616b457445ab940a28b42d58a2e87b70f6c5f1878b1bed28c630586070c1a168c56c917e856f0cf419f8984841717242e782b704151f8e071835287b71f8c1ed8bd8932b28c41a0899497df180c8254bed973204b25efc56103fa160a5ebc09f18752f562968b24916f10a402283d106d211cc8b48392801f30f400788b6979f116c1e542058c6e135c5d8860d04092f363098615162508167108d5c826b081409a4395893a01241ca437986f240b25e5c121224513862708710979332cc0b98b6c9787184478b4bbb810e40647f94bb59c8233525a7c0a1169d2eae04b8f40974b077c7fe4b87970e25fc2d4897c970f16b42db89d09703376c88c8d8896ff0d045214b7d88a231d25bdc1e316c7075c1b04b4b832606f2570ceb70379297601d80f102e601f237cc3d70df11da604c82971dcd1d7e25b894109d6251a37ccfcb007e45aa208c4111ece443a121c38d0ed2090a361c94112c213e457046bf8d7e2bfc2ea8a728d7f174c2e88a5c8b77174c2e885ba8bf3119c456452f8c423c7a095c191200604ac26d433596961e1a183c9970ba2266a0bec1eb09f618440c18bbb060e1b0c35f86c70f121ac473386f90ebe39a4321817d02fe3a242aa85f70bf20fd407a852f0a56147419a83390136107c6444b5989e2306231fc61b0b6218fa1ddc52d07752d062338418869b092c1a6416f82de2d0237ec6fd219d0eee0c183ba96a303a485f4b4b8e6a306259ecc8121ea32d2150c2a5054235c2355c5551cda314a199d0cf06661c743558ea496630d1c7854adf868e39c2535c5d11a65198e08686629293079c8e148b58c4634ba1edc3db1799223e0e18ef690a703cc65c484d88a2445a422c24b2121104622984109083107411c4087889a021a419c2871ce5204e07491468ffb0b4414647b5807233ca3d8c16b22291e9e25c91128f4713fc82c4303836a0c0a3d0c40121b91e6e08191668f0701ac7f647819d06305a17dc1c305f51dee0b58b868b5f16d42d7476f8a662b7a394c0ff2035) (ReplayFast.packedGroup 6 0x8de11b846c861b156c41b8592846f203c704805f0ab618d441b830d21a2168c11b87c2861b232c4078e0900be20dc82a8e5b0619232e4078e0900be156c31a8837073a168c11b8bcb006921a643484f1160913b64658b0709da255a465c4f509c6257a45fc4f112a91eae2e887728f1313ec486465f8066008410f40b5803a02d2236c8bf0686232c2eb846d106e0364450903308da18ec46a88db0cbe1eac3c4845691ab18442d485b711aa27dc4ee8a270c320cf441248db921616c44b448bf864e03ec45f48d58b5216dc2e989dc9197232c236883701b222842f448cba1de22fe193911d224622fc1b091390c6e438c18d47f5842616c42d484fb121516be0f7836081b316bc06c85af0fea280245fc2d9064e447489c831c915f0d442f1c32701f511b62f18351064e03ec23645e3915e11b441b90ef0bc60c9c19548b986120c82457d03308db20dc88e8235051644e42368dd0914f17742f448a186a20d3c44f47c384a21f0a44fc47908fe039244ed0eb0f51225e2748a1291230bb441f918e86130b641848f3302bd0dbe1b782ec90eb050443a48878c3214b46e348838c123742440c11d032121e61939130850317541404875827600d2434c4ed09c62552431c2371ba121662eb8e16907f046c19048178a6613a445147d3892a1f4a3bac11d02850eee5f390c71a6e3c646d940dd81962a1455980dd136a2b941d7c33f068e31442968183075d03760658ae9150a2acc06e852115b9037616b834715ca184c3128c510a5a121c3d487750e92156464b80dd15d50e2e0ec8e9b03e5032e065838b102e20fc42c83bb09f6250a1ddc3470775216627d892e907f032c1c587ef102f40ec3c3878f0df61d6c42c8863068e0cfc70b90cf0bae060c40b894303d620fa431c85920761e3c3ad87851c261e1c5588677147e2abc628906510bf0d0c79f4859934226c446b43bb867e0eea41ccdc320ca065c60c46778682350206dc48701b50e2e33b838a905f174413740cb8a42032a33bc4fb12410e2e5418a7720761e1470987870c322a042968d67106a371c2eb88391465032e277867701960d1c70b85d705ae31dc81d878f0eb61e1470987870e6a20bc2918c5110b22b6c4a1838b02ce129242cc34718a220fe41a855514a220e62358c38905f0d1c6288ae281972ac455689ed0b6e032c2918aaa8cef2a0c53b8a7f20761e1c33b8343106a28cc79e81e9105d20d619e8d40905f29fc81d878f0eb64194540467794fe19dc2968a808edf14b43b748298292440a412c52d1ddd208e0a485390ce120860c18882903b44fc2d0481793662b8a408c4af05d9200e3098c68833713a40cd47fb830639da3fac5b115cd1fc62e98dac8fdf26d427d88f28fd3075c0b144118a2a10423f2c1e309b51f761cf82f0803300645a747d780322f5a102c01904091c8e00c87228cc70064331470180321c021e6c01907990b7e00c82de861700641854209803208221c4c019071108ce00c823288db006423647d380323dfa1b7c01906dd01e600c8078861b006418644238032108a12ac01904a91f3e00c8ed68f9b006482247c98032446a03dc01900f5001e00c80068f87006483647bd803240d2030c01900c1178e00c85e28f73006476a475f8032354a3aac01920611b4e00c90ac8d8b006483345938032164a361c019204d1aae00c900a8c8300647a8457b803234622b7c0190fe1151600c857a8a5700647b244c78032420a249c01920d1123600c8ba08863006480e43f38032404a1d0c0191f9d0d7600c8e6285f3006471340e58032039201ac0190069094600c8492848b0064708419b8a521b4a0c4c30919f9052e68a85f71b5904fe5358c2681bb103c76240db8a8a15bc11340d98b6e16a450140cb94d620fa038c60f00df00647c9406d8ebe1b0a031c019027a40ba013c11b02bd006600c832d00c6006406d91850032036c00c8863117d008e1b483908033006441c87bd019604bc27d802310222da43c3878f0e6a1acc013882518b21f9c0bd882303d604fc3f74027803220e43de80231022187c065812f09f620745b4878f0eb6009c0c48822804f13fc83d8527027e3a243f74023804601c4037802706b60d6418d402780321ef406e80d900de01b419380270a8620942998d2c8197006441c87bd01960914408819b16d1032e00c87bd1072448c4088b690f0a384c17c40238032207400c8839004611ac038806f00da032c19388110f7a187c5b484fb0f0e1e3c39a875b02960944411850b096e15546e381c71052329c295812f1746059c0b98b4916be35a45b3425189fe006441288390f7a13ec6e385291051052e27d846b00da10241bf814b10460e941d0882f1042174411188351b8e322c45f414b89f601bc0368c530aaa07a484740cb8032008c41c846b01b2032c037806d0f7a13ec12884090182052c263837f03e604bc09f86ab1045094600c88390f7a13ec06c80cb07e613fc290882503e609441ae88750ea90fce011801910721ef427d846b1046142c12288110c3e2da43c7875b0aaa2e0c0c4c6411051008e0118ad90312008c00c84dd08620c9c4088e0f0f0a384c1f984ff05f10fce0c484dd00320fcc21883271022383c3c3873506fe208c11388288863008c1f9837f09ba062400c843109fe09143de88231022383c3c3878f0e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a4453825501b20dc40df8be7077635bc6fd8e031b4237844ff881f14060f0c1234801983a14345ca41898f16307428688df223a2ad45e540c181820624193832d06b6143460e85eb0be2177c76e843f1faa2f2a0c4c0c1031217c44a2835e831303044a188b906b241fc6ff8ef117c2143484d85e706362002060c0c1179a0d942f5914d06c617c42868c1d064e0b8c2ee81891d8218e45a98bc71faa3e1c06c890117ce2e0c6d04bc780be2f1a060c2d1059a0304193832d0a1a2fe42f3880186e203747ea8801087241c25fcc5e9183a143483e9105172b2e5406e40c191720d841a18bf90bae17742f38dff0a1a307406083711b812fe6168907f17c344142e5860b11092f7e2f48bc50b912f5e2538bd287bb35fc1ee8d82975b2eb45f34bd38b961734051806e979b0cb41b24bb3a0663ee48534b9597663e1a3c5c32d22ea1922125c78b1b6e2e541258d5a8f1735dc3c58d50853f0b9402e829f076d251e19380dc928b07647a5492f8c0e2212490c901128a251c497879112412f2e7c380dc928742d44a14bc7887e3f9a5e2c43521952ece21f83b093fb016c724860f0e46157c10f42c793fe27f43398a0484e7353c61b82731ae101f6079824b058e3cec03e4bad8e06328a5d1cf5f076d2e8619f867c97133a5c74c835e8e0705a43814b83849636ca010c0310042050a5bfc26f068224425bec0cf01be07ca5b3c33f122122e654182d9157d1aae16c8635063a0d4416c863511710f9e01d803900010f6e1f383da8c0b0fdc71142458c12181412244f9963e14e459244e789f2139c4b04291864e0a443554b63902a0a0c1794b61902a0a0c85c82f10c1a12d25afc87505d92d760a48a22969f038c77947e383ce1f8c7f74abf85d60bb402d8e2e956b2afc17945758a522ad206dc73501b5128e3b187350aea17ec25144e389c604fa5a4c8491735245e27489168617086c1d2830a947f00cc018855f147d2c1628884d09607241409f890295d308445204ae78c0e257a3aac8710b57160c30585aa8e0733940b18e7f227a075c6518be702e635222d5ce050ea90c2e3fb830b0b0e182c01b40d981b216aa1e4c0e90e05077e07883c8831f077c0c74ae58c222f32571c6130cd5091e01e82468be7019476140618c1a0182118c5f304612b7614e8b7c95b70f8c8a5431582ee0c5256cc0f7238d13b62768daa861721c418546c58d8a235255fc05d1f9926964d2833f16fd26964d2833d13112ace19f8980888b111427184f512692ac609a8dd6955f3d1402e83b8955b18cc24784ff09a125c62048fbb0805199633289710682274a555cf7522e12a5654a89a90682292254ac33d067e263a546cc1920ca3e546e14a858f8637746ef48e9851223a2541c16319fa2d8a33ec48b0a7219f2492c4f109f62492540c33f104129fe27f905694ef0e942c44a5188f640ca527cc67183631bc67445f79b5a17dc30f861b195a2a3469d8aa483a714b40e94a4b8c160b6c16e8a3f8ade1602500ca0113ea16a44fb4a018b6e16c456849ed939a0d04538499193da264419f8a4a93db0d0419e89aa936713c454a48bf89f622fa14fc0330062008410f829e935f0e9c1cc86c2930b2dec1b081e709b5257e3068fb691ab0bac179813d0d85018e03186c305d922860f381e309a5225e0f7836286a7033c06680d103e20d4c211488585d60bb4145912c8fbb0b6c3ee42459bd60912432c5eb06be17c43318364901f04c462947c38c6630823d9c34112f90bee17d828c87df040c14743e787de2eb45e383e717a51e960818cf48ccb0cfc19e896e819718ec06544e5823646da236c12102850e763d288b4861b157c2c040258c06182c30482650236057c06f81e3004908de278889682ab11b441b8237061a18ec236839d02a90c961929070873b20dc3708235064e448c88e821711aa0e7428584e50af715bc18544e5906e046c66d88a106350e7688e8217064e08d4370883705be18dc1ce8a3f1c6615bc4508406847b08f480a8d8c875b13c427d8904804b158411e8024861b18ec2368155106e0b7c40790e51c120dfc18681351b8a120c3d985d7075911162748abe875b40ec45187870cca2c0a1cec3272246046c3e14309930a17544d742fb99ea0a3a0aac46d106e055411bd0d1223a448c09d82f882ab0c9c0aa846d215e08dc72d911d00be219211bc46d215e08dc0aa82fb0b02182c3018561147e0d444d9830885f70bec2c082d91cb6463a1c4c34306aa363c70b42fb8c1628020aac32708da257c28f82fb046e27b441b8445073a0554891811b05f1055641b846d088a0e741d6864121720dfc28f85830af60e243018155147e0d0c1a7831311962e44442837113fa27fc480873509c928fe18e823d08930b341af44458b1216042b088d5004a0d440af811b22450bee11b89ed1282257c23690af064e106c41b8235223a448c16c8217231e02343e1853b11aa0474301831b0b020d4421f84450be20dc41ae83590ede112468d8ce318aa2f946cf82fb1a8d28ce11588f29403180c3e149ed92be11b441b8a0102b227b4509c2f90abe164a500c8371762164c2c149ed906e16241ce857a936718dc19382d9231e05643e1495f8c76341a4abc32b106e250e87790330cc603ea3e1c3210f860c7a46ad07921360d7a465c47d08ee03923e1cbdf20f1) (ReplayFast.packedGroup 6 0x812030c03306be0e2c1b24033806642bc019807900660adc19685210a2100ce019832d064e007c03080b9087202dc28f8511052241fc7e140b7816e018405c843f206602e403080c500be147c5d140c580c202e406282f105ba007c193860d0c0e1342062c51f053d02e67ea82b7016f01841968d0680fb086c630406180fa018419684ad0a2101867ea807d00c212b41d8406180c20f6c196894680c300cc168832d00fa00cc087806105d206141938e971dd611ac26e835b003e12dc14585e71cca2f142d0815d01b2063413083b501ba02e41db406180660b44019810f00fa45dc19680b70a222f14257806105e101f68bb801f018a0644184837d05c6087410b821b0afe07ec1b88033064e3a5c77582e905c60d541ad832d003e248403e8b711732134a03ec07d09de1fbc247860f166a293c6168c25231a316c0bc82a50002133c6408c7f01d2116456d437d818a0c9c148801e861306440628327003e0a442bf80330bce043c5ef42918522160a0c8c01f064e031418482e903210c261488584818b00cc18480c505a23db2062c32d064e03141848033021e0ba400f9057064e3bac1ad832d09de40841be82d109a62dc403e4309864e007c1848ae705e10c2615b84b30761031606280dc856f0cb4193837d01b908ae1a080a71895064682b852480fb08ac4d08309136a0adc6ab403380fa45dc196801f032200cc28f8b7d0a2217c4465843f07e6075c7208580806706441ab807d006645dc1968327003e12dc2f8851f16fa394c23e84350a2213bc5a683f31c6e1f5c1df828301b10efe5f38db31bc236847008e0719ca347407984550f3d06460c88362876b2cf40b9816d18c909861308be8832301f41968d07032109865ab826117150646019807d05d20b8c8bb801f0322125c2f885eb08fa11dc15e8f9b1a4603920c8c32d00fa00cc174851f09de0cb42f8846b08863aa40c88b5304560eda1becf8707ee327c302434d8ac60be2192c90b1606243a0fdc55b05f1063e0fd86e28173309459a83d7184600041da819918d901f603e832d031e13bc288803305d20b8c193801f064a087410d8fd51fce02e472d8617069a0d8c754908b16a628ca1a6ce5b09de14441b8846b1cca0d8c0ae908b09a62d4c11585271b8e23e2192c3b105062cec06c8da117ce36cc1a68dee85f30fc43e98034831f01f400f803305c602341be90d122ee0be47ea848f0aba183c10d821d01720c9c59d82e9065a0c942568363031e2dc426783bf168e2cdc45883c3033e05cc47943c396661fbc4d88be4877f240450284fb0785063e0c790d4864b0df401990d11faa007c24782e30aba183c10d83bf09960c941b843c384560e244bf43bf803e12b41b884d31cca38b217bc11505ed0ede47c888711e90ed663c83d718f50df61938033003e0df41da85eb205617c42e183ee876b180c14585eb205617c423180cd02ba1504886437d864e430c894902b0be203341be426196f22f741df8b6e811b158c6a1403380660234196851f0a220c9c00f829104c2161a148c6090c16180c18082f084c310fc2f8408d865a00cc8bb808d05e2147c288832705ba007c130836316fa3e3426a83f30be109862888ea909aa20242f5408d84c20174046814300620eda130c327065a0234122c51109de2f2a046c51f006700cc03ece53217900ce19383630be217ac73290a4803f00cc00f8815011a023c424801d03e2041c5708362804b156c01240798a42148c1d840338066007c2908523215e0ec2036c5eb06ca198c1af40338066007c29085088067007c01991890a423074163806d215e3e1c06e9189183a44e4355853880db007c8c48521183a42bc88e8bca80670c9c00f9189215e148460e8bca803f01f4130832d003e143c5b0401f84c20cb4287807d006612a4130801f05c60c9c19682e90a3e01b42bf860f050618e2036c06d076a3db40b090ef2066175c231879b1cca3b740c68b531e7a08ac1a18caa803f01f4130917700660cb4287801f05320c9c259807905e203741b8860b0c0e1e6c29f90a7041500ce130803305d20cb4193807d0a1e12d43048581048a1432019c261065a01b4130832d0a1e098403e917700660cb47c3853b0a1e1dbc2738ded1ada42845f242838bba2074778403387860a0a00fc01f006612cc14843dd921e2d744f543c38ac2161a141c5870c16157c14142998c1a1244141c87505e109865b1807d0506447417582f30c1a181c30583dd095e12cc130850d0bba169a141c07d050612a425982ed0c0e182c16e82db0f920b1c105428380fa3f541e1850f05320a0c2ee8ef1028243bc25343c38c920f0c32742998a1e0a6229cc0d91bad0f7686c889b06bd0eee1ee8b9a861b258429c896685330a0c2868141042e0eec1868298877700942c0429981ae0eea036c29900d914368c480d909ce0a647c344e780da1dbc29d8e068787181c40843bb8d862d7a163c94306550a664a084e685071f8425a41719b0a05c465d4247a3763d3c0748c46831306242c785911b9506266bf858d1b1501f603e80c18506023c88e80cf019a0b4c0828c2a80fb030488e878b11be143460e8189048e17ac2ee8d4b01b22e345f38d6f1b4236cc01e829900fa2eb43818bb3053e3e1c1634247818206248bb878b183a14343ee88df223a0b4c78c83551002)) (q (ReplayFast.packedGroup 6 0x18641838f0f0f0a1bc419984910886126c0b08347189a0b5c3198e8d0b720bf42eb8527028a088426d86090b4d126e78787870ec6126c4d284ad148229ac27a8910895b0d043ed838d1345126e78787870ec6007c21f89911686260c4888a470a5a1ba2248c3331e1e1e1c37d86191786105e2e885d3148228d4862879104ba3bc452d43338c322a545e18333076a28ec2ea8a8a876b0d1c1da43078cca0b7417284170b52124424d830706fa27a2183c6110caa1bfc33a8d570c320d1c7768307216d126e1be8a008923007c308843f140225f44f48821144d105e30889f513ce25ec4108a24860f149c18343b59e1e1e1437887870df63dac746845d0c321e4416b90c505fa09741128ef1076a1b8a1f7c37d14e20ed62ea8afc86672ae42ea8a48860f13742eb84b705ae0bf417f82210b1e05141998bb509ea2862172c5bb047d0b7630c8f0f17861e1c11f8d410ba227520b0c4430f22264203cc5f502c21afc05b80790c260fba03cc79d0eb601e44d6893d15920ae62758d9a847f276c2ea8a0c82c316442fa8161082e0b5411f82b90c320b744d2867d08850b766d68bc30b5213b215cca9510d2355a11fc6190ca60a9409a8e690f0e08fc2e885bb0ba60ed42ba8a5b053f1e4451a423f9cd21e3c3ad912b047e0c1c6cd8a9a847f44ac73487850de2384c11f84e702620ae211fc9f51662287a0b0c161146216420b0c5910bea007c30682db135e0b740b082d5047e126c1728619053e18e42218a950cca26446948229095a084465d849102921e4452246398c320efe5e18dad1f0a16dc254429f853e3e141df449b8c3212d426e83bf1aae110c54a8665132239a42db85591a5208a43c687850f1e08443b686f10e761d6c75d82fd0cae126a1dfc619053e39a40cd8ccb0f0e235c3a483be8beb1644525801e8b23164431c801d11be1f042fa467d8cca26441118d290f220e3457445f5803e142c4b845918fee18e220bc5631de2430c2c8407980f2273c4e5899f138a184c1a38cd280f32b5c03c86130f2e1bc420b8a9d0cfa2a8a20bc2d7068e208420b82fe80f301e45538b2509f217d41a381830df918e6141863881c74414828826b01c622b231cc52505e218e40a084aa8edf271456483af153912ae25580708e073a3c20544a98952243c2758a228ddb25fc50880a713bd1aae50b82271449198e538833d15a1186e02b88e88c2f13ec8494605968642c22fbca0113c227d430f89f10dda27ba1dbc847076e2f0a2e1caf309e625422dcc61f05ae42ea221c995067a2aca165c22915990ad606782cb056a0bec14784430bd91646135907d0fb9161e10882448b0b08fc59d90d683372b1c4d48939159607ac0cd45758c2204fc31e8a09141e1e1c2428f128ac333845894541927229ac4984539871a28ba15cc9cd13860ae447b450f89f613a449a450d913e30e21dfc307077e29ea284ca2512f627d43fd8a1e89cf39a43c3873518e2139c5338a550b6e29aa273c5d30baa2bd226ac2170af50fbe1f78b2515a6060c4e744ad9f0a084427d8916895313ec2748906893715446d6849103d626344c08df9131512465bf88ee88fb295c09f8a5e846f08dc51184df143511de1458bd6887f1fdc5564417963605244b343f78c263d6a1f8c4f316250fbe5928b1f12d6366455343db8b9617342b48418828f15d455b403d807a051a1ebc50b15610f0e12a85ca877f2a7c7938a9a876f186c30f89b2876b17dc6a085d114810eae48c8c1912290e1e876853511450df62ee856319bd0dc615d8af686b718cc27f895f01190d561cc887486132be46948af685c71df41c38d150ece126a15bc5590af10a9615285d10ba6294a152ca610baa2bba14fc5d30ba2261c5208a35075e295a148c5d312990986304917b04a109163098cd6840b410c2e441fb8c160314361418d890e21f20c2c6070c1a079c3f240c18a1614ec06040c5882e173a060cdb11ba901864b684f3162900ce1a0833d11e1007e0608061215e00cc03080c522462fcc88e8235030a018406291230272007c31b82d9046a4474019818d21563ddc4fe8191898a0c820c6c0c5003e18dc11a82d900c200cc89891230272447427785111eee27f44418538830b00ac10f40c580c200cc06282d1065603ec0dc828f03de449206cc8d5042a086403140c580c242bc0308033003e03640c280c505da04f45d187ff0489031601980d90c0e18341458185018a007a0c2c52100c103660308033003e3ffc17982eb0272183430380c58c922c1205cc52d171d02de2dc83ab135901e64e78b2515a62a04553406180c200cc3ff801e80c300cc00f806105a201e488e9123046a0b6431b80b70a222afc5d8846c816f18dc16c848f105a39242ae821e80f30184169803300f203843ea807901c2231c030407980c20b4401680790066007c05b82cd05a603945bd83610a22131c26940b7803e0b44166802d05a6039428888a080f30184019807901c2394c5fb407980c200cc00f848f05a60b4401682cd01ca01e4176860716f6261426384da80f3018401982d1059a0b4c01680e516f6007c03c8361098e12bc269407980c20b4416682d3005a039400f84af1141018603c851100c212bc891407980660d7c1b281d903e60324729801f00c24474891823505b201e4717848f0ff101e631b832103fa) (ReplayFast.packedGroup 6 0x15642ca813118a62eec0d440db9e1e1e1c39a87490f1e1d6c025851f02a6007c23d80db1312297c29686e91229036e787878f0eb61e1c3a487350c32184c11b84f116b2370c83280db032e260a11bcf0f0f1a1db436e87870e6a29b44ec898d0452092c2eb85ed057e096448c8573101d054e4c08a37147213c40a3cb591b86065c832404b8ada08dc0a3804b0b5216dc1c48a0e8097051c006820f0096194c694856d046e184c787878707120cd2025c1470712054c2b68237028e3c3c3c28e13060a003410a821904c21e1c3b1820f05a20e0c17480790096137427d84b5129e0dfc15b404b85a23c3c3c28e13009602bc57c4079924601e4544430592060b4427d80af1415054e182856d1e1e007c0a3826d046e0c940a9833300962bc2199cf0f0f1e1d6c3c387350d820f3c13684f1070e012c4a7813103d612940d4855501de08be6758ff280971e343b6855900963aea0a9cf0f0f1e1d6c3c387350d82248c4928a8702623a2415c81eb1b2208bc25285370352155408c815320223fca192c997136e1e444d143059e1e1e3c3ad86b30f0e1b043b186190ada007c1e7800d028e09b431d820f046e25d45078a070ab213c42bc8325071e04c40f581a902fe155407789fb1fe5051e2b68237028e16a42db8283141d051e2b68283046e0c1433682370ba60a444c381470dd10c16006820f0ca634a41824237866608dc2db85a920660e24513846b121a13ec4434237866616dc2d48237050609a63d9829e846f007c19985b70b521744134861f046e16dc2d4863b1aae0efc1ad8788846f0ccc2db85d10c76355c3fa837d046d0e0e07d838b06550cce1c1838905a21744006820f1e1e34a43c28e130666447c566807912750cce4ce89c9066626aa1c4c5dd21dd0e0e006820f0ba219b4694828313210cd64db912115750c1652d8341136d0c0e207825d0b9d0b9630e84e2854b0cd4321429982aa19b2134c9e906fa2fac4f1424b8b5a19a2111c2d915cd06ce10d8754818b15a4062419b97de3a2a0bec6131d59058631186da828f05840a385d10a5a295a0b0c5d3028f14b41b8407989f602ba006c07900fa00340a381610a4205f487785dd0fe9058603e85b70b52447430890ef0bae1774500897d141e27a42e8915e828f003403c90b5214e1ff4168801f223a09a40d98521053205840cd85eb0bae310c7b583431e7a0c0c25a84ff028e31342968a888337447429081610ffa09a485a8299003e429c1688f0f0f1e1d6c3c28e130f1a1db43c38725079e186430885d10336175c2ee8c431ed60d0c79e81e906060bc425a82d509ba13fc0e98559044616542cb877f0706116425f83c50aaa359c772847111822f420d9c2d10bd6429c2eb8f6b06863cf40dc8524833702942f6846b1f7210bc178840f0c161722057cd6719f6221a006c07900fa00340578521117e05f64ab87fd214e0e240dc81b303760e6a057c155106e01e4057801f00fa0b443fe90a72066058489f82690a0e0c1414c8b8d096a13fc28440af80f2055403e82d10ffa429c877913f0a0e175c2ee87f5171a385c500834713cd003688e800d00fa2a2c78787851c262ae41a38c5115ed0036006852100f201f400f82d10ffa429c85a816104ba44fc1348507053202bc26e84b5060a1012057cf0f0f0a384c057817d223e266c19989c682fb1e3c3ad87870e921bec32990c5153e266c49582a502f902be4fa819b09fe092a006c07905ca01e403e88bf015e429c0dc800d07123cf2172d0a70a0e02943fe913f04ba0b4403e82e5076a2e344bd43b58ffa44fc168807d223e2e344fa42e580fa194c172897b13360ed44d442e580fa3c3c3c386fb0d820edc8628a9305ca24aa1dbc07d0d822b04278854105cb04c416ec1eb035101e688e828300f10a7e4ed85a913b901e614f863b005a148403c42a5910e419420f8197208d0a7e03e829f054a0b943fa8d5705ba16a4183ca0f14320e3424d42dd93b60cf450042a580fa16dc2d88a7115fa2c444b485d509ea198c6ab429f8c320a7c1d6807d054a3c3c3c382db106a17da16dc9d5027e275a152c07d05ba276c19e85f6853f3c3c3c3876300fa18ec14f88bf0c0a084a14fcf0f0f0e0a9414f876305b6298c41a8ac285b72d0c51b879114850a7e787878714d61d8c14f8a5b106a2aea14fcb43053e2902152c07d05b60a9453083b7067a2b0216dc07d0c323c3c3c38735060e0edc16d812f1832198c213833d15950b6e03e8619060e0edc17886630c160b6c213833d040a103c65e8aca884f28ec3c88a48860f3c3c3c7875b0f0e1cd400f83cf00fa11f41b88c1900920e1c4438cbd084e22ca11fc307047d126e81d87870e6a126c2d485b7144e089c50c449b8d5616c4588822716450a468958291122511f631e87870e6a0a9411383710ba611f2132c15904c912462eb910088871754336443f8aba173c1f7c5f922090ea62a18f5d08d217b21cdc1bd050a0d8a199c34718a1058616890a70ffa099c80d8729019a30aa03ec16110e216ac199807d02c10cce0b082f1003e429c37083bd059d05862c4911d02c200b400f83a907361b0c17881390f7a160a0b0d11d005a18ec03c83bd003d01e603c88df02c10c1e2e885d313a9058618381610b6e16c454a83ef0c22355c3b9878706660df489d4333803e10fc22b896882c3))) (q (q (ReplayFast.packedGroup 6 0xf8c6c4408181ce2114040442f8b7a05cc26484e519090b061608e471b0d0b061608d7d021e35d40848b9b00ca040c61b810d1a4e11740e388a91df6403c6c443ab832632ea160c10f1aea0a740848b9b00ca040c61b8039012a043469380e71afe116c1d58d8507c237a433c868115b21d743778d7b038e07040e18d871a0a32ec2178d4f04ee2ea4160442f824603247ed90b30c6e0c3c21787cc875735fc22d810f1aea0a740848b9b00ca040c61b8039012a043469380e7019a0eac23b88a91df621142f98a5d0b7a009c6424477821a349c0e38d9d1b0d0eae0868d270756071c0e18d87087f132465d43ab9afe116c0878d75053a04245cd8065020630dc01c8095021a349c07380cd019222a43ae8efb0dd60eac2f98a5d0b7a0e7425a8c85098a132c0ac8d4f1c920b9c3e643ab82122e6c08788451ae90e766938b9b0b7a05cc36b8c8487373c8c862432b82aa3a32191c64106450a7e2f2843f1fa901860308ad4850307ac2764061853e2c9c1408aa905ae0d1c62887ad0eb61ea439a852d12da19c42908b1500c2329c0b39064864318941a38824853f27441408aa9075e2c9a140c321162a2ebc4b68b27194e1ccc7098061071607a4296911d0502448c09c832711d60d841a1829f14260eaa190c87905030cac580911d0502086c59485d10c260c9c00f8ad513a20cfc47580fb06be0d441a7889f1872175c190839d16410a0688e820f224604bc193832b16022b544e8833f14ea43f40538b2b014e175432a82810d8e0afc73e81a886572b544e8833f06522ca4309911d046a0cac53a84770ba6175c3cb8b27030631ca195c327223a23ac28f8b15224604bc194835f06420cac5938dab03d20e2a194c55d0b7e007a088c3290c62007c837885d07360442188c36b084a0c4479480aa8aab1824305812c8a8707ac2aa454181323f42211c4230a7307c4072451b894a160a28cc1eb17c514362eb83b48a13189417e8fdf1ce113d61a3882889db13cc1c544e9843601f2273c3470c510cd605184db198e106406880e106690f9e1f3807e89c7159451e44db9faa117c45641298c1e392409487c8897f01ac04d84531dcd12d607b86d0895b055403c44ab97722efc28a8b7484af095c31a8282894b07fc135907f2315126e2748a2a89230b4414787fd1872173421b87a488fb137c2998485116a3e3c3d487ad0e6a1d6c7218b7288e308444f544598b5a15642cc43018c660c02217c4cd099e39220a9c7870f0a1d24709815281db03b43b4441f8a362baa20bc3d10a310fde352870f0982116461a853082df2d4c62d816f0ef605d45ad416f98b605bc5a243bf80ca01ac5db43bd8f260d921dbcd7f08b2361a1dac1551ed50996735805b042e09942c943aba23a0d7c1ad439f898a148c55789708737141473d42658c12157c31b864104ca00d21c5d0651cda30621c3c47b07463a1c1de438386fe0fda119c63504650d7e163913886b7448c1908bf302b6447411a821f094e080c16d82d385a60f0a190c2d90c6e0c840ac9123046a12ac55f431b8636438c1b0433584aa17a2199c6130f550bbe31a8ef116aa3102088c2d905de39ac08882151fc50c963f38e6d05710c7e310862314410c26299862319ba22ac77742e38c260b8a177c2d9064a0c24177828b21123a4c84a831f01be057a192c2d91fc639ac09e81391eee4222184c39f0223044483c883f2111044618f831d0222009a16dc26106ca0d7c0f8834f05b5056e1a8815b06350c1e481838d12090c162628fc485f324740f5899285b7039412a8c57172d0a7e7d4865c84d33f046d7426186a216ba11dc6130a7108de44e88b4806700cc5b388ee8467345c08d9088804745a401142138c6e0b6417582151cd6008455f82331d260c82093c2550a1901e6025856d00f216a42db85210a460a0c3fa830680f3012c290807909ba18ec11b800d041e04d409389250ba2187c6948e1f0476084c2ab8215043242d457382f8846f007c30b8925046e313203cc04b0a42012c291800d041e0a0c30c863d0f0e1e143b186fb0e92384c130826905a201e42e880af15f22adc3c88a0a84d3174c329841705b509862b685771016155c2fd8153061204fc586423b8c7642c47878787106a185a093c63b09f6049a03ccf0f0f0a384c30c8079015e04fc54840db8ba6161a065c1831b85012e06d804b003e16dc2d485b50ada032c11d851f0c321fd414f82690fe1032e1688f810195092e528801e846f175c68640db803e012c06d8f0f0f0a384c3c6876d08f608ec1308c390bae08dc19f8d67049629e211bcd67046e2662130c0db0096147c00f823b08f6194c78787851c261e1c3a487350ec618ec1308341060a14b437483250aae182c2bb820f05e242c409783aa864b054c24389a4860b3c3c02580db0a3e194c00f847b047609841a082b7867e291a130c7851c261e1c3a4876304c2359c2eb85ed059a0adc3f9840f172d0ade2fd84870aee2624108897684c326344bc8b431391054e6b384910fe5036e78787851c261e343b687870096007c28f847b1a8219b411d80db1872175c7b583431e7a07a40a98c4d1ace092e4f9824b159908de4e4824b12f1054e78787851c2624940a98d671521054e78787851c26359c78787871a821e3c3ad878d0eda1cd4360861913322a8449488170aaa) (ReplayFast.packedGroup 6 0x11442278d8b0ebe361a01ec00f007a2e6c0678cbb02ce3cb464240fd801e38ca068c42909b1033e01e8b9b001e033c642817501a23612073c00f01a33f5c7988d8701a2100401340dd9df230da068c00f011d033e01e8b9b001e1dda01ec07303d216f45bd80d100e607a40bc8d85085e0edc01e8d87038e05cc64285bd023603c4032839d02be18dc25b84c5200e037461b809d00aa1ef404e8d7f05d639244198fb105121f346b88d751afa1bdc067876881bb046c0af9007098a18dc6828d8701e200e40cc8d0505d6037441b8d8881bb392439187cd06f635f41888d8081a301cc0f481791b0a10bc1db803d02e632142de811b01e2077442b8c37239242cc2628b71023601cc01c84b70c6e027c6bf82eb1c92016c50987cd1f6235f437b826d09c23f2a01ec2d90079033e7728fca8103025413585c504da362c05482a91d8d00f601e8c3700e607a40bc8d85085e361c0e38173190a16f4078839d1f3e2dc473f80d31a0a12dc6bf83b7033202041e7801e810334146c380811afa0174361836706e60f146c087110a2a1c7c20a40819a0a35ec01c80951b0e01941888fcb1b023b948e28ee71ae20aa42e28d8a807b182c303807303d205e46c2842f02e632142de800f00aa0b6473f81bb01660b9c2369053096213fc66486f701b9009e2a58d82801f042c6ce80811b0612dc0078d7d004e00f45cd91630cf2033638780871afd009e013803d9afe003c6be80fd186e01140408d83085212dc04387110d0e041a013c00f1afa02046c18d7f004e13246c2838101fe30da013c00f1afa02046c18d7f01a2033406785bd086230dc2148578801f02046c1800f089a35fa007c4b7004e02046c1800f01ce36142648d7f197604144618b9b02022f6c6938e4f007904164618027173610bc0b48c85023e017425881f10285039e00784dd004e181c30684d7004e181c306830f024a134201ec71d1a0a07c45d2400f896e009c30586070c1a04240408d8301a2033c0648d7b01fe30dc1828d27020a131c5cd8d750536003c6c280e7039634146bf8201102619e43878253221e0d9c6c0912f0252106c01e420182ee3fdc64240e7973600e40328095004e0424073875d1e9e19e45d4881302ee0b9c642400f9af6032406880cf060a349c2638d75053603fc61b8105173600e40328095096e009c08480e7099235fc65d81cf001e1a647a781690e322ea4642910f0402047c3e48d80860b0c145cd85750997230c6c2430581020c146c140ff8102360c07e80ff1736349c182c1010a9a3612080c4ed1afd009e0808d85004e30dc07f85751a4d009e0808d850102360c0138d7d060a0e046bf4305804e35f42b980c901a2042c06785871a4e131c6ba8305173604046c281090102360c4098d4d0cf21a0c13887050e6235c47978d8b0b8a21046c040278ae60324068810b019e161c69384c71aea0c145cd81011b0a04240408d83004e204c6a6868304e21cc46b88f2f1b161714265844b1b01009e2b980c901a2042c06785871a4e131c1828b9b020236140408d83019a05c40bb8c85004e046c26784cd1e8a1c8c01e8d7e8ae7042c0408d83083615ca2c3c1011b0a15d604085658a9a360a182c1011b0a02046c1810505831534693410781fa30dc08282c11a4d04060858d7f020230dc2b285751afa020408385ef00d602046c1844d08520c140828d27020e35d404a81090102360c073829b038a1a3a2bac8c30acb040461b80811b0635fc226810b01a2033c0648b9b0aca349c2638d750aea132a2bcc0d10102360c07384170e5e3b9471e84b7010d00f66ba8d4f007a3cac05645758836042c0808c370102360c2b9c4211b0210a48a98d7c8acb2e6c0408d8309da3672160c0e7019a2d9416080aa8abf113421484748203042c08480fd020203fc5cd8d75085e157c4298d888abf02046c1810b1afe03f45cd80ff1a4e13b40808d7501a21a043778c8317263fbc6bd44ed896e13240ef8cba885f349c2178b9a899704240408d8301ce3d1c216410b9afe033406780d10102360c6c3854b1a4e10c461b84ed1b02132c2768d81019a033c06880811b06152c6938431186e02540828b9b00ca042c6ba81090abe09c46b885c51b1614dc56e455f819a033c06880811b06152c6938431186e04145cd844f0212039c675877889db02046c1854b1a4e033406780d1086230dc227836d0102360c210810901ce1cb2265c0811b06034420d8429115a35f225acefb08590eae1d58d04807b2e6c5d4803d1a9d10b642287b4858310b4642410f8a96361a084c3cf0102360c1dd8d7f07a2040e85c8d7c8103043c08181091aea30dc5cd8081058221145a842c1821211dc16043a987c235fa182c8091af50b061608109060a0ea429f84088753043c0848c8301022402182cd811afe0b046c286790e1e043c066910f096e12e41d48d868583043469382c11b1608340738103186e02041828c850cfe1b3406681ed085b06540cc842d1a090c1633f86cd033e07b2106c1c7038a070c6c38d7b197613244a440ed970a3412040c109173601940818c37007202540868d27021e35d406680c902f216f40b9839d1b0a3214013811b096e13246bf83b71b0e071c25a80810cf23bec3878ad901da3f2c1e28d7b1ae235f41b38305041a017401a44b5821211de5cd8d7f08bb)) (q (ReplayFast.packedGroup 6 0x458c34086ef01f2003c02a8d930d8609b462282eb10663bac6b8914f1ae9047e00a80851afa06545ce81bb186d0216693811f010a32ec08d8f31021d021608483ff173603e41e78015024a19fc002c813010a30dc6418005172104960ca86cd111d047e0848d7f07fe2e6c02e8d27005e050c08d8cbb03be12dc260853b1b0d00e66c18109079e00bc00a800f023e35f402e83ff173635fc01c8e29028638bc6c38113197613045fa85308073362441b8d83173603d400a8195036a30dc01c88130cf61a1c0559075083636041b986c510d9047e08f8e8f1735047e00a800f00ca03d48b186790d4a1adc08f8e2903e6361c0df81d703aa07642278cbb1a0a35ec38e81191d7e2eac1a285290315047e00a8195036a047a084c02f1bfe042208fcb9d186d042e75a8d888213042401785108213361401784ef215636140178952820f117401e40a7802a11042198c37014e3602047c5471b0d00be017801e8047021c0228429004500be257802f081612bc017808f080504067968b9a81fb0f446bf402f803e12cc07e8d81005e0f3c6be836b093212dc7dc8c37008a10941c887070e1e443c6bf40fd81fa361428f800f08be120427f802f802a14ec01740fd8a3e003c22f8481096610641bd84dd014610248618e8f1a4e15246c386a906c1034e2a48d26819f20dc6bf800f01ca095414a8d8b0312116c8b740ad8e8a13f2053c3e1007901b638e8d0480a30f8425e803d8e56204a017c95b1b0d005601e8d2700a22e6c00a8d8502ee3214007817103ae37f200ac02f186e01445cd80e900ca025400a8d83007a349c007806d03e638a40df81d903ae361c6bd8cbb003e0f3c1fd8d7f076e35f42608369078a3b9477382a90536362c044c5e71ae901b60288b9b1b1201b41f18d7e80db01b40ca80891b16362441b8051002a360c01e8d270b4206245018c8306b235ec32b8d87059a0fca044c02f186e01445cd803901d200546c1803d1a4e179c2318d751dba10b420d8fdc80db00bc61b8051173600e400a8d83007a349c00783cf07f6362441b847900da179c0038d75190635ec14d8a5904da020613882771ae212946a7406d9afa35fc6c483cf032a00bc61b8051173600e4074803d1a4e362c0c4845b09ee1c4438b87190d0e1d4c34180a9085a1ed41368d75167e0d642528d7b0542176a028c0151b063fc401e8d2700a23a3c64240519b0a00546c18e2b1afa00f4693816b093a32ec0eb8e390a42148c0d78d0500a23604051845f06ba01b2028cd85005e30dc2128aed09f614542e1864d1b0d00be01e8d27037200f4693800f03e63be45cd80151b0600f469381d7197605a47dc8c84802b005477c803d1a4e003c01781f303ae32ec0ec8015173605a464280fb1d3900be00a803d005306e46934015986e00f4693802f03aa34140ed8d871afe005423583bb005232ec26080891b0207646bd805101a6033c07780811af634142e287831ae1005600a8d7d011f003c18c408988421042017c0291976014461b803d1a4e00bc6c2817102d62e6c64280891b120f3c04783591af5023e6bf84bd106e019c0778095039e151c6c3875f1b16062478e8ee5179d020632b8d8a805f014401e8d27005232ec00780151afa230c5cd8169190a0d6447081f28053014401780ad011e11ac1dd803d1a4e438c6428c37216634140ce81d702be00a4067804102c6003c6c481550102360405381890b42107a056c03d1a4e075c0af801d01f9023e1e7803d1a4e00bc8718c85186e42cc682819d00a2075c0af8029019e01040b1800f1b1205540408d81014e06242d0806106b209a2040c421008500be61b803d1a4e075c04786d7190a01045b88d05033a01440ae8029019e007425b80ef08d6003c6bf806b005e360428183cf01160eea017c03d1a4e075c36b8c8500822dc4682819d02ba044c01783591af6072c35c8d7105560202047c08f2245029e15884671ef1023e00a8d7d00a200f46938d89106e023c1ba83771035023e02e83590645014600780151afa0c645cd805107ea3622028c051032a30dc00780151afa0c645cd80391aea023c6a78ba91f063cac8da408f80a2065461b800f002a35f418c8b9b1aea017c0538d8101460dcc216867b0d0e0f240478d70814f01440ca8c37001e00546be8319173600e4210844b0085023e0ff806280a3362400780151afa0c645cd8d75186e03bc01e8d271f6a01441fa842d12e61a0434186ef0e6238a46c3844f08ea029c1644051879e35d461b809508d600f4693800f17363ed401c8e29076e07cc0df81d9048e0a6c6bd404381de33ac0554015801e00541e783e9011e2e6a00acc3708520dfc235803d1a4e005402180ad06b20142056c03d1a4e033c21480ef015a09b411740ad807a349c067842901de02b40ca8ceb174d02b601e8d27019e2e6c21480ef08ea1cbc3988efb0f6a00f469383591af62e6c03280951ec606fc34c82a1094a2e42028cd7b013e02840518d051ae2111c198887e808700545cd8d75186e12d421486890e421cbc3bc884d04e2362c6b885c50472360200acc370852011407e801b003a01446a78d890ae204046ba8c7d015a010c344801518c504060808d7e820b06540ce81651a0904062148045007a349c1b488b707260624383875f0e1e361c04384c1096e03fe5bb8cba819f) (q (ReplayFast.packedGroup 6 0x4c3008d6480bf35d4136805f002e321400a84a703fe15fc0998017190a044c08a86d3197617240ee807a80d309b402f8017190a010400a82711ae2129c0ff857f026640dc08986d30b91010e6c180ef002e32140208015012236140218d7d07ca12745d380d10d12004c0344043812236146c18017190a01046bf83d9089a010c20d84211b02454c6c1808f1b0902466bf8d83002e3214020844d012235f421483d10085024609b800f07fe024209bcd83002e3214020801517362e746be83bb1026008433c841b084236040058d7f026e454c6c34137802a152c1fb8d2719762ddc09181368157003c21d901b01460dcc06c909880170dcc25b80a3002a003c04a80ab079e0ffc1fd8d7f17360efc6c18d8901ea204c22680050cf21cbc38783c50796004c0c4816508ce32ec2648d870a96349c0058f78815702ac6c1845f01c710cc0808edd1a4d02ae055814d173502ae07781431afe113400b8c8500820dcc25b801517b601fc35086790cf61a0c38786870e620f140098165197613246c3854b1a4e05ac682819d11ce02ac3ca8499083609b41d983b10bf2038a0b5c4b706e635fc0a180ef002a005c642804100fe1a0c398844d0cf21c3c1e2801302ca32ec0ee84c91b0e01ac04a80a3001e05ac23380e50017001c14a800b1af505ae6bf844d002a005c642804101de01fc33c806b012a362c0b58d7b0552002a0b5c015002e321402080ef00fe3bec1ac8d750a6e22a20b2c01517b6393c22685311b0e3d64897414d801e02420a1c46b1afe0f6426583ba807b005c6428d05033a2e6c01d8065022e025c00a8d7d1afe1bdc1b487951026362433c867b0e1e1adc3308687017e07d401e8d8b030e170412f90c304d635c201ec017190a067400781cd0396361c6bd84650a8a123401e4137885235f40778017190a34140ce811700820054007846f06321a745cd4125801e408487b4119802e321408a819f008200543b890e08203117c007810102322e6a080cd7f002e321409286790cfe1c3c3668101032a067c8848c368203005409b8d7d1b1213dc6c585e7041a040209bc45f001e07da092c0f1002e321401d8d7f002a117403f411988021202053c017190a065c08b80151b0a3eac0534109801e1f3c22f8017190a1aec7ca81091aea14ac157859e8213070400a8072820301cc6ba4081802e32140408b9b01e20c54053c53f1af9020600b8cbb190a045c00a8e2b1afa3eac34d86a51ab235fa039c0f703d901b63d38e1d1f5501765cd91630cf63abc09b405b87d6362202ac03f1bd101167158b9a807b35c41e48d74805f38ac6be4021902603a47ee401780aa005c0db8d26802f3624010805b186e01540ca805d1afa04241e780151afe0da400b8d850f422e6c40987950cf209b43878ed31b16179c0408d74802f01746be8109007a0154007805b1afe0da40358c3701d636240228095032a0f3c00a84dd0812193c3bb8cbb097a070c01784d3170a341408c871d173e005c35386af0d0e1c640548ed304be362c2e28d70805f00bc09a405b9f72008202ac03d0042003c02a8437059d01560078101186e0154084801500ba35f4010802f08f63f54183890a80ab04241e78015102619e46c4870f00e6008402e8d7d1906179c6c5804f89ee35fa01ec05d1afa04241e7802f001e360401e811b0eee2e6c6c4804f0286015402d806d186d013e02e8d7d001e00f43bb8b9b007e360408483cf002a06540278c37102603a42128fdc809f00f40278d8502363cc46c38d81004235fc2298d89001e1ddc5cd805d1afa00540da81b11a4e341407885151bea24240c485e71905013e007803d0eee017426e8409021100f665d8d8100ba35f408483cf1b1200f46c2812500aa013c02d8c37173601b66a78b910ae221ca01ec05d1afa008408483cf002a1e845cd8d7f08a6029c01e910f0df230dc38a8c831722393c0368eea814f00840848d7f0f422e6c033805d1afa0f3c25b84c11b0e11840538195025238f46934129807e4542053c021021235fc229805d1afa1e845cd803f1b12026c1e7800f014e19e43879149031225246bd8e291a4e2b6404441259976049425e8d7e824b32ec6c0805d1afa04241e780151afe443c38887150d0e393c38e8d05024a06540d581b11a4e30dc02280eb0f6d049600a8109079e35fc88787151c9e1c74682802f0ee9029e5cd80150106204c6418b911dd630da02ec02102120f3c017801500ba0fec1fe8d85173635fc0928cbb097a029c6c0803d221e30dc38a879b1c9e01b60d8806c814f2e6c6bf8d85197612f40538128824b008402e802f024a10cc094c37309b60ee2092c02f021200846c48837024a349c6bf83fd17360fec6c283cf002a360409481dd029a06c42a48c371b0e00f40b1c4611edd05360ee80150f3630dc01e84b709723d746c34129801e00bc08480211b1220dc0928d271a0a07046bf8d8108a60ff45cd80f107f636141e780150a92361c23081e501ca0a547b78712824b046c02e8e2f1f2e438c31b82d91fc6284c7a2839f0e4500860108d850212360c2a687031a4d047e38786a5078a004c0a640859b0a00e62a38d82800b2e6c00a8efb000900866c1800f007204040428d27023e35f40848125004230da092c01522c61a0c39880f9079e157c6bf4021805e1fb401080151afa) (ReplayFast.packedGroup 6 0x360400a800f0072362c38d83a1186e027c21285a5022e341201cc0131b0e079c007802908c2124c6b882a31afa36246bf84f70b1a34f2009c029008a00146c283a901e2005c642803b1b0e079c007802908c2124c0028d851bd219ec3438039186e067c05482730026362201cc67b1d5e19e436f8017190a00ec0f3800f08c2124c6b88015013a01643cd83a104da06546c58263002204ca014c0050aca3612002cd87000a007a010c017190a067c021401d81d603c45a48c36800b35fc0058d81002e32141e78005003a12dc264910f00f632ea002c3cf001636046bf836d08a601ac00b8c85002a003c1fd83ff1b062e6c6c480f9007601fc41b80050cf21c3c1e38189074235ec0e291c51ae200640f081e51a0a32ec0cb9150803b0f3c0058d811afe114c035809b002e321400a800f1afa00742308401173636240788df51d6a20dc0c48679041a1d7414a80e503c207946828cbb032e04a200ecd7d001636046c1841d01f235fc6c4801d1a0a078420b872f1dca11cc72e8188803b360c07c8017190a005400e8197022e0124843401d8016360420e8416801700e461b801d1a4e005c642819f0086002c6be804900520054080841b1fe22e6c37b802080bb2e6c01ec3cf109100e621e801d1a4e00e46c1803d08ca043a01ec0391b060074693800b1afa00a400b8c8500ba00f425b84c91afe32ec22683d11f9601ee72890e0807b35fc01e8b9b21a609b42838195009a00e46c1844d00d6017400e8d2701f2005c64281511a0a025c08b81c10a7a079c6bd86b91ae217148468d8b1aea0aa4764403d8072360c01e805d003a349c00b8c8502a21e64682405d803a349c01c810f1b05014e0738cba807b002c07e8d7c8073007469381010051007600b8c85001635f40248029002a003c01e8c37003a117c21b8edd1afe0f3c200806b1736362401c80df052a01746c585a1031213dc22d81a71bea02ec029405d81460952029cb9b002a3b9438c8ee70d0603cc0418d750c362cfa01cc01d08be00f461b84371dba0f3c6bf800b1afa028c00b8c85002a003c10487b91ef2361c1db8d051976130408b80390a6100766c18d7f002a002c6be807b1736458c34187311df603d40328081007a30dc0428cbb16ee014c0eb801d1a0a025c04381cd00b9021e226800b1afa028c0078ee7052a03942338d8b0a820a746b884171aea106c8464085889a02040428015001635f403d8b9b22c619e43528efb01ea019400785311b0e05441048d05052a025c0e48ee6810b005c6428113022a03fa040c00b1afa0054040867922c601ec5cd4081896e002c0668d7c80f7037401ec029002e321401e8ff1020a010a01ec03d014a2e6c0748b9b096e002c6be8029002e321400a8d7f0dee0f9c33c870f0d4a3f2c06183b7215210fa01ec00b0052005c642807b1a0a06740218ff10dee005c014800b190a01ec682819d00863fc45cd80a3002a1e54136803c80f7002c6be8017190a00540298cbb022a171c6c38d7f076e14c426086af0e323f2c1ea8d8880bf14c426080398d5e1c647e5400b8052005c6428015015630dc0058d7f0072360c02180ef033e06746938d051c622e6c1dd83e70cf2014c65d83f700bb171c6c3405382462dda01cc02908be0fec071402980a630dc01c804d0052361c6c28017190a003c6bf84b900ba02cc20d84370876360c6be808722d2442a02ec0291b0e36146bf8017190a01ec682811700a630dc00a819500da02ac6be40398052361c0298c371b0a103c5cd8039011603cc0788d831aea349c21b861b1afe0f840dc84b9002e321400a879b001a35f424e80ad0f4d00a61638017190a36140298c37005210ec6be849d009210dc6c183e5083601ec6828117002a003c02e80b1032a3eac351870d072e15b47fa801700a630dc014843b1afa003c642807b1a0a045c20d84371b0601740588195002a36147d5804907ca1274351870d07220d9c05188d480bb005c6428d85002a013402e402988ca441c0428d7d00a630dc00780b3032a00a400b8c851b0a01ec6828117002a3eac34f854d1b06017c0f28080810b014c0558c3680f701ec6c18d8500a630dc0428d87173206b4160408580f60212045cb9b01ea00e203dc053186e01ec6c38d85221206b4069407b886e078489780311c31014e0298d2700d2361c07680531a4e01a46c38017190a067c0218d850102079402f869f014d017e365810880a7103c029805f00f6361a029c0531afa14fc04740539afe361405f8053197612f400b8c85093a0f4c011809080a7361400b8c85002a003c0eb808b003a014c0af8d7d20ae24fa05fcd85002e321400a83cf011e11ac29f8d7d1b1212740488cbb1c72193c290895902aa01e47ea8954812335fc1b48017190a12740f48041002a2cbc08a84bd012202fc47180c305ed02fe24e80410e221c2475783911f5610ac0d0855281231ec472887a6811f36146c1808f00f7119472640698a92361202fcb9b01d200e66c28d810072149c6c28017190a2e6c01d8015001e117c21a8481079e01fc33c870f0d4a1ec465d8d7f076e362425c80cf079606fc0f181890e2635ec2e282a08027010c0228043002e321402080150042204c3ca841b0cf219ec3878eaf00d2004c7df8d04802735d441b8017190a005402f85e71b1644146bf80bf06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x187431e878f0eb6010453b83a51d0e11ac021c95b0a9d010630e863d0f0a384c495803d966224e201dc4dd0c861e1470985210c32147c01d82d1015e24dc4a5882f11e900ee2b6829100662f0a01cc7e919fa0d8a017c8c5220900a6860884a804f06245c0402588e22a9a010c33f0ef900761bf8fd48033121c0a940178452001200ac01f22460c9c012904a80271614002401180221f0c46f87d104c9004646f800f096e0f3c0fe80110b162a1417a83bf0026027c050809d014620dc6248bc11b4e37346e48d1101d2452422987151dca393c4498cd1062636e40e591c4802700442ad88df03fa164c542401191be2cec84a80d504c9003e7ea86e10631002e6da8db8800b002c00780051a4e075c00b8f56801f005c891400b9afe0014693800f1976004c00584c1097a361c6c28e29032a3be461b8ff10085002e008800b1b0235fc1b68453002a1b643534015801636046bf8cbb0022006488783cf06da114c0098017190a0454035809b002a003c0a7871d22ca0bd46828d7b0d2a353c02384130e42199c0fc90251ae100660058d8106da114c41d4013997635fc0058d81002e321400a8b9b0076004c23b801d221d004e5cd8011197635fc0028d27096e13046c381db00263d741dd4013802e321401d800b1b0235fc22980150026360c07a8f4700fd004e0028e3f1a4d004600b8c85197604540058d811afe114c0028d27002a106c0088d83002635f42128c3700322e6c37b805f1b0e076c0b180491f96007638a87191c9e1a0c5ec90a88033005c64281150016360422980051a4e005402685070d1639140ca8d051b0a07241e984bd1f56047c34d4013997600446c1841b1afe003c0098c3700322e6c1fe90211b0e07440028d2700322e6c7188d85097a005c642800b1b02005485486af0e32443c1ef8d888033002c6c08015003201446c240198016360400a83fb024a041a009c0111b06001469381b90f35004620d800b1b0200146938421083a30dc6be81b90e5100160028027000a071c0058d81002e321400a80111afa0124009802900320f3c2008b9b1afe03c403f8efb097d00660088d7d0016360400b8c85003a30dc2128b650d0e00646bf401d805200446bf801d0d9e1bda00ec013002e32140088d7d009200140e3800b1b02005400e84bf1dca3bec03f910f00422e6a00cc013001636040028455038e026c035801d0d21004e0098019173635fc010c005097213040298d84803300446be8275002235f40028d7f002a005c6428049017a01fc33c800b1b0211546fa83f7197600646ba85e703123622009c0bd00262e6c010801e805301a40024021802e32140088d7d0092002c6c0800508aa00541e7807f0cf21c3c7e58d7e8027004c65d8017190a008408b81931a0900860098cbb003235d40108d710546179c6c54021802632ec00c8d75002235f4002800b1b02005c64280150bce362c6bf802100da36143678c37084a36245b2901909ed008600b8c85032a067c3378c368033003c14d8297053a35ec6b88d8b01423e6a009c0111afa005c642800521c2004c5cd8119186e212400b8c85022a002c6c08455002a0f3c02f8d7e8027393c33f80bd002235f400a810a802300447158476802301140058d81000a115400b8c85002a00ec078807f0cf21c3c3828d7f06da443c2948414800b002c6c0800508a635fa002c0051b0a00441d48b9b0026008401e8c36802700146c2801107522e6c01780051b0a016c008c0111b16004c6bd81c5000a36146c3800b1b02026c00b8c85001e00a45cd803b01e237a402a867f05360a843668d75003201040f08c370a9a34141428d83032e0c5402c8d7c805300446c580131af600146c28d870016360400b8c85001e013c01c805d05360a846ba80191ee607846a78d05022e065c0148e2b1b1235f42b8836b07820e5438686a2809f03e407b804e80bb361c0088d8b08d2004c6bd81c5000a36140058d810136005c642800f0d2e1d7437786c9008230dc04e804d00ba06540cb80b11a0a09b40f080e505620b146ba405d838a002c6c0809b0eba1b2400a80730a9a013e6ba85e71b0501060e28017190a00540cf802100e60222008c0131af607140028d850016360404d8017190a0aa40088d7d009e30dc02080eb00420174022805580ca015202ec0051b0a01741d48b9a80bb0f3c0088102809f00146c2804f07520172027c0131af60aa40e280051b0a002c6c0809b002e32140278b9b00ca00ec07880559d3e37a2027c0111afa00146c28d87001e15346c1846108820ff42404011802200e60358d7e8023002c6c0809b000a36140098d7b038a0aa401c8b9b002e3214008803d186e03ac212916d0d2100460028d85002635ec00880eb01ee30dc6ba8d8900aa1c1c387804e80ab002c6c0836b002e321424e8049072a0e442b8841b0c36353a008c00b1b02026c0e282a900722e6c1b58017190a127402480151dce1a4480f869f0e163ba436483910836109461b804d0a0e434c0ca826d00e63eac6ba8011211a098c6b8403980ca0fb40788e9f00a9004e0028d851b0e002c6c08017190a003c0f3802908c2124c6b880131afa012424e836b00722e6c03283ed01e2015433d8efb0e120e442128c37013a0e846c585410382070c1d54039802e32140028d85002635f424e8d870016) (ReplayFast.packedGroup 6 0x13446e80970136411c3a487570e961cfc29684eb091600ec31182070572130c43d880d02ce0c9c8989041117501368c484dd003e0cb483791831d02161428281a7014601340528627014e20ac00b886a814f14cc04b809b091600ec1568d9710c2059c820404d812e1f7c3ec804d0f8902964338017104d028e40c801710a9028629d81d31bb1027e7358e8100c20d7c18d834303a60caa046c09f00f221e4050807900b21e1c04f85d304da15b4308800d041e34a4891832705b244e4051808d0465028e4c887728143147c04fc07904da15b488e9123064e083c89c812f05b2055404f85d30c3201643368e1f1a521e1c19e85fb0e6a111425082331585027e2e9826d0ada01e40aa8637223a448c11a820f227204bc10f8203013e34a419e86170c8633b43c385fb0e6a12842d18ac2813f05542e9866c813b068c3a391808123225c211408fa0661484047879b214e13fc04782230a420e9c1cc851f091e085404882ed22ee00d404e84d3196e055c0458267113d02768a08bec81230854047808501ae0d52047c2d114fe023c27f82e9229a2aac1de810d0809023e16885210a3e29fc27f82930a0e3ee4202408b8b962d042e74085a246123c40d85690ad642d443a406b80d62c3a03fc5590b5a036a038c1b3009101ae279896680c73be47d2829280872dc436b815d016a06f2020c4eb183d00be00f83cf1df9005600a802f00660104316862f0c62191449d891f126a14cc00782290b0a368c3f182e122b900be8c48032802b00bc019800f003e066c00a89390b5a3e7449d40419d2a00ca017c033005e24e400785ad230624ea017c033008218c47ea837f11be24cc0078029005e191c49d85d709ba16cc11b84bb126901067ea837f11be24cc019800f008600bc49d85d70b6612ec49a84df046d00ce0198935127a010403183f90bae4144207807f126d018e02080630f0e1d8c019893900d6021448880711276022616c8327223a18d4145835f21110216168804100c61e147098033127a143c057893680e32d0c007406b80f224f2020c93d02aa003c2d88283127500ce49e80331272010402985dd127616c4007404180d6018c3c38041126200cc49c893d0c2242bc478864b09d22442035c063006624e449e855d109e24cc00c893680c73c3c49e404180660ca449c403380661484499893d00f2010478787870e6a448c49b8617145900ce49e80411e1e1e1c3b187cb11e2012c16c8033126200342e88677041e2444405821504320d3449d4033927a012c16c87cb00c600cc193911d046a147c10982150699018e478893d00823c3c3c7875b0f0e1d2439a80631266185c41c893680c724f402580410c322f0c247863705b21f2c2e98911006e20b4038813b02b201ac2aa40418b520df449d400f801e148c031400f810a243c020800f1216240c1998787010f016403c40859d2a018c020800f1216184c31786310a46241c47e89030ba2058447f4063810a460c031890511da003c485890f009601643c3874911fe032c484408580c60104007890b121a0214487804b0b52016433687850ba6384c47d83ad05a202bc484408580c6003c19680838c920b1c4974063803e018c041832d121d020e031800f12160c9c0254063801e242c041890f009605540314083802a193a031c6190082003c4858bc30ba20212020c041120a1484476833f11fd010600784990082018c4878083065a1924303852312ae2212041c00f1216007c0208063121e3e2c4838499060e126404184df1e71018e00784ad1215010624c8653001e242c020890f0c32018c481830705ca04fc48384dd1e1e1e1c3b184a3025e088c2be406391fe0cfc29188ec80831264329800f121641bc0889183120e23f4486831f090a156447f833f05ae23b40be8523060d003e007804100c641bc4834041808224140078f89120e191c24284df0c0634042c087350e990106007819b003d003e3df800f010e12a400f80410f45021e487903b0f0e003c487861109d2148447688fb0c96021628f8902801f243c00783ad121e240c04284e911f5021648785d51aae0cf447f400f810a007c1d1847b001e1032042c3870a21020e4828485093d018e26e8e81003e066c1c3878b065a035c10780690436085c10e86490062018c30188650b020afc1bf83fb0bd2175c68082370dca281c4eb822b12ed008e1e88022810304c4140407f8c3a126a03dd17b078501ce2b3886280db0af415a406b973204aa034c21d09a9017e27d83f080bb05c45cd405b81920d4a02cc1551e1d01560c88fb080a700bc46f4051967638343fe404f803a01d41818076809b0d1c79040498aba146c14f4047a23a0c9c7358235094a098416d813900de0b4a022c585002d010e2ee8c87167217aa01ecac9127a052453e4025804a28f201dce551bf1005629080150a0a00ec021891d0ba600f2021c03b0a0a0054185896b0ba2147c4a840418276050426a8a768077141400a88f909fe25844b3803b0c2600f6427896a80772e8449e401589fe00540aa884f0a42012c47b895d125624e419f88db12723bc412e839b0079005601d804109fe005201dc4dd0c861e1c01d84ff008623dc49c895d0e923c9c4b1404390f2010601d84ff09ba01044ae892714ee0e9430f8e870c7a11ac3c7875b0085010601d84ff09ba)) (q (ReplayFast.packedGroup 6 0x44741078d2900ea148c0594075864e448c5f9802080d7012c0238079014a012c02380790ada08d488e821f040601ac31a8235223a3ddc2d1406b8096011c0468a6c808f007c01080470bca011c03587d1147e157428d808a80d713a40254047959628940258021008e0b441c48523164600343c88a9f224606dc8a6404791a628940258021008e028a025c04b04ae0182025cacf1452012c57d8075164a174401085ad00ee083c40587610de2139c551887914522b3c0258afb00ea2c942e885ad00ee083c40587610de2139c5518559161e448c097806b048501de51480770ec21bc4273911d154501de03a8b25145216b40258afb004216742908b0e80eb00840d980490041012e2918020806f2a0c6674021817e007c0108037065a462428288850c0e3a5201bc021065a0b1a010c01f017e012c01b8b25139628a4309809915f61744199877d0eae1d9c03a8077161e0e345f8802080eb012c04c8afb017e2c943098a29139600dc537821100fe01d405a80608133012c05f8b250c2628a400f8037013229bc2e9821100fe1df403086e7014202d612e8ef0814309f415f8f808133012c4e58099002a02d4567409984da106c02580bf164a184c46c8a291396007c01b87730eae01dc58780150c261954363866b0e6e1bd435881eb09e602a409881a30f8e1ce4116817f02f608c40d481d1071e0e142ff84890ef21a243428ed101321adc449822503160d1c17e4077811e028458d404b817a007c23d804b00fa0e8c743404b80960b6405e8077064e147c442404b8096030c06380a31595031e19480bc8187012c05e8329144902f605e800d041e01dc3088037053219b40258283018628944bc89d91416013e2ae804e8187012c2d88b23017f02ac00f40bd803e01dc05580b281472a7c3c88283164501de274826d0c3200dc052804b153e2b2c51282d7068e1e4400f8843162e023c58584f11c1e235c70b87870f0a14d437d86f1218a063c17e4037817e00dc19f89f301462b3c088807723060b2c53c40a3806e0cfc4f980bf1596222c05e86530c32012c2db9123223a08d410782151c3e34a42ab8acd0bc6028c1a1850d0b9100de05e80bf0ca620144bc89c70186272c30c804b0b6e0b64891911d046a04bc10782151c3e34a42ab89c9069a18d44e0860f0ce600dc4dd40c392f202fc08880772306266411489c8817f02f4274821b017e0cfc3c589ca817f1e2c56740bd817a0adc4c640bd867a0d044d340bb845201da05ac01f070e02d459285d3049629ba05ad06f065a460c28f81110b0a02ec05a8a9101522a6205dca1d0152285205ac2d7002e13d400c406d864e007c07d806d06860d441da889f224d02ce1b882bb0ba6295a058c8690ac102b61c682e2815304c419240a18572005204fce81003e0cb43c580d700d200c4362819b070e149200cc09f003228847408077065a093c04981d30a762efa04fc019065a028200cc09f163a0064053c84f003d00660308b0709e240ec04f8b1d0aba006458c409f80c201e42b68327013e4472052c327058d00ee01d8fd2813700ec06340998076199a04bc03b1d9101ce2ad80730c6a1f447ea82df0ade048417640558c6e0b647bb8054812b3cd4178409395561e2a043c9cf075e2b4a01bc03704a101de1969183002501c64f48a21029220a429985ff0e8101460478db1011e14ec02881831a1e2cb4047884f064e0d5c28f8d13068e2a9c54e8a8f0ba22e82028c183002a07ac67c4015802a018402882ef0505014600a80218712018200ac00f0b16008488e8015214e0b440288ef917190056038896b001e16b400a809312a22474043833d04762562010c07112d6003c2d6809312a21744107880b0ece00844ac87611cce384c00a807712ce370c197852e80ef01c44b5809312a2003c2d685d1041e202c3b28ae28043024c4a8807112d6174430980150a42008447c4071803e025448e809312a2237c10b884f00e215741028fd512b223e4207837f0c2a01da04ac093003e086c37081b30b12406c85340938a46007c1c3896711f2024c28f8097125a025488e4097875e005204ac2d9064e18dc1af88908127259c00a88f903060cfc4b0830d23021d4437f8f05125a0c9c89188810a76343a043c96b0a4223e448e800f0682095c03f8060809b14d42ec8c428077024c01d8087009a024c01d80950506069c31f8830809b024c01d80a9009a115c3e2404d812600ec5b4803b0c7600cc3ef83470099025604980590075024e04a87870e921bec3b1803b0126447403c886f014a2232049c0970136029c01d809300f202944374093841e00ec0498097013602640aa832722460d7c1ad831b06860cdc19d86530bfa17fc2bb851d11a102ae2ae884f0b7e1492054c0a90075025601d8787012a02a60aa801f046a13a488e9123042e024c2bd811d094a342204ac03b09d21d2437d86e5012e026c04a80a7a08e222204ac03b003e01f41078095014a20f204ac097012a026419e833904fe09ec16b85d5057e3e0442d40a5812e026481440a38c6a04841bc8034809b025c04d90471e1a314201dc04d0fd6013446e80970136025400f90470ea21b1c01d88cd014622ec047852110a220341a081eb0349028e02688dd012e026c823874f0f5a1d2c39b852d090e13cc250812f224621ec56f88988077) (ReplayFast.packedGroup 6 0x13ac3a04051811e014400e86d50051000e00182d11f021492001c6e1006a099c02f80e1216a0b4444b81ef00c63f841b2806b050e0ba4001406b802a0a4c0dd82f102de0614285405fa16a049a01dc03b00261744004403580be22bc168828d042a017c07080df051e015c37090b500de11ec06281fb087a17b401a85cf0c1201ac79e80fb0fae3de4174812c80d7001c7f08f09229a01aa037c38900c2188402f80e101be0b4414786e1216a0bec0dc81bb112e005c00a806306863f840b785f109ba11ac356406b8aaa01ba02fc6e1216a095403d8491187217342b4852308f21062006c05f0a3e01e400683af00b1017e040808d075e01aa000c00100bd011600080448097000402540bb80021dba028c00100a100560008014804b0004012403d800200f205bc00109c501860008060816b000437640b380020be2058c0011a7d02be0008db0815b000405b40ab80020f72052c0010d7d028e00088ce8143000445e409d80022c2204bc001153902460008ac8811b0004547408b800225fa040c001137101f6000899280f3000454b407780022992035c0011579019e0008a4c80cb000453e405980022b12027c0011479013600089ac808f00044fc403b8002284201bc00114d100ce0008a22806300044ef40298002271200ec001133d004e0008a1a801b00044df400989e602b2000c00909d20024819800905a20004291800d216a007c23c801d113e004c0f7914c803b099c2f083da802700240008523001a007c23c82d10a4201e445f90b5113e02441a18003050e21641ed4009806600c400980010052007403c800914f62a9419e85b10a46110c54540098062000401480790c76002456885212276235c2968016801300c400f83cf0002007403c85b10c7e1e443c3878d0f1e1cd436e875b0a46148430b800d002e2b041078008806700c40098029003a01e42138a70806301240004013800201240334009910e089c6488cbd20ca1074225801d038a152c07c8c430e5a01dc004803a800300040358013001a000400f82350156197c253821f0ad6022a010c03100d2197a009c00100f2007c28f8387117e01643c7875b0026255402789bc802701e400f851f070e22fc0aa80468003000403e84e9003e0e1c04040018026000400f80790042023c7c28ccb003a18fc3c7875b0f0a384c014863b0f02217c2a840218002092c292401380f200a44e68001003e004c0478b1d12d214cc28c401380f200a44e680010c7644ec81d878f0eb640cc235854312d10006014801d00f2000428f80130b620082009c0010a3e00a403c80130043273401b8b10802701e4000851f0026266c01b8a92802701e4787878f0eb6000428f801d0f2222fc009804f1351004e31d8032800301e4014801d000216c45388afd13da17546ab84fb12d100060468079005200743088f0f0f0e000411489cd14e2192c57e4001803a000478787851c2600341078f25057e0a4427d8020800301e40148f0f0f1a1b743c3801d001a33dc59d828b041e023433689ed009a08a40098f2504b60ba403280f30002263c48d86e909f614dc04b80770692385a000c0790c2245cc13c88f7000205a40b98c131f1a30a2046c0290c32007403c8a3b154a2a2c4cd85b10baa2fea014c28305b20df42b186350c1e120c02c80290f0a384c3c3874900f2005c6658517081e36548064087849e2ef2036ca8503fa1f0a01bc037002d011e891812f008d01ae85a806c806f13c481d878f0eb61e1c3a48735028d007601b80a70039013e2cd8016806f007403c89f50a4201e44bd801f0a3e186431d800f09f6115c137878f047e1d6c052808f057201aa00ec079009e00744bd89f5142e148c27886191cd21e1470980871aae00dc11f40878c3239a43c28e1300f20cf401b89da803b013c00e852300fa13a4040401d89d2007c4bb866512de13c400e85d50aba16fc4ba404f80f206540278665067e13a44fa404f80f2013c4fa89f1003e13a42788d5713a617541c389ee809f013c278903b0f0e1d24065801681030cd4838404f80f2184450b801f00fa13a410789d7070e013c503401d803a052a03cc079014a01e42b68067a23a448c11a832722720a2c10f84a700562f4c2eb835b076a0d0c18d405f80ce21dc46486931129012e00a801700be273c04e801f010e02045538b130c6e447411a804a80bf2f54290808d064e2a9c56982d7068e189400b8b1300be0282046c017013a14845898ad311ca017c04680d9092a15a440d8aa70c4a0d1c16b80a18ce21c9c0b38e75194d02765698b1f09f202845539123064e08d400a809d139e21e405880c0813b04bc00b8195067e060c4408d0f013a36742728e33195205b45ba40a195a60b5c1a38b1f002e208c00a404585ea0114030408d962602344e780998102005a046c52317aa1afc57f805f16262b945398017011a0cf4569408d890e0c5a03bc29d054e096203acdbf1b7a1454685406b944601e450f404b811e123c7d84047854a005a01bc2d1004302bc00bc01f00423e2c010809f008e0084088832d2306161402580371532287400b8018809700848c1800f125202ec4b240378a7600dc4f28aa10a6616b46ec40378b0a14ec0a480371ff2005c0e940478a76332c4b18b17004204441968a9f1506201a010c04700d6012c03c856d0042))) (q (q (ReplayFast.packedGroup 5 0x28c40978585003a016c291813d1c6600d40318012806b01842ac82f3025e011459f80790486023200ec035008a01e404c801c806b004c04c808a8023000c00f838711be00440168a4b00d20bb409c85248003000419380790026000c03b9177003e010402c8039067a010c0a28049009601fc01a40499496237c03482e900da125c09680610302139c6788f0480870b5c19e862500be0bfc37986750ee61ebc572865b0bae014a020c32700f2005404e86d500b1000630a8015064e000c02f806702620004020801d011602b402686550cea0df42738060808300542798067025e000c30a832722ee0df4024801700c2012c29684870c42156402082f10c1a0b54303860b1fca103c1054041802e14b4291805b003e12940108fa50516010420784190566038423281e902ce010c5e44041802e14b409785cd079a175c2ef85e104aa015c161805102ce05cc5a581bd03c22db2004c33d00120232000c32715ae005403384f30c2a000c02f80010082013c0328097067a1214299877319ba1cf478a40418c2a000c02f8041006e024419e8321002d0106279848508fa1b540a491590a6618ac154834b00821cf43a1873f08a21cd43a486b50eb243c404d86bd151a005a014c01d00521b54026406780ce0c9c1414067802a0c9c031c01700c2188427980030a5a02e4653838b081e1ccc0f48e130f0219641a185d706c60b345cb405f80be000c052855d0a36160c83883ef0b01017e00183290096174c0318523006e01dc02f807c80c7000c031832900960df403086210ab2174c03380b7009e00c416b86510ca608a431485090de6144c00b40638652000c29182d9064e221202fc0a90029008e00f884f0046018c011805f1462023c178828b1559008e280808f0a4202b4280804b00c21564309851f011e029402f806f041e009432a866b0f3a1b1c3b2876b0eb6008c4018bf1106e1484047851f0a0201ec4d7806b05e101ee27f8521011e147c280905700d70054097806a8047140427f85210c42023c28f8499096e0dfc82b8015002e04bc0358211045201f405984591c76008c0d4406b80d6022a037c501002a012c03085590a3e023c05283830a0213fc290804b00c21564309851f011e029482b812f0caa091436385ad170e01ae05a82dc80c713fc02f848f0601017e0538637010a123c02f81411f62447202fc637010a123c16c801f012a29fa028c1ef0a7100e603c834700b100d61be80608007007c168838900c21b8401a826700be038485188af0006148404780170a7602bc01c801500c63cf43eb8051008e019401e8e2480c7005404783430e020144048803d0916) (ReplayFast.packedGroup 4 0xc04480a5227202b403080050c42156400b800d0b1e14b46f3400d815a0912004c003003e000400880ad109e147c052804b0c260054006800880231484000400d8002008c3ce875b057202ec00b40098002008c01440018002002400682f3025e004400988a5006500460048135003e000c88e802d05d6292c0258009002a2a0c2858ccd1ac600f401282110daa00da006c0010012007c001800d005a2e24010801100361b145258abf002a142c555805d199a2ef46eb824f0155006e00080110012000c02f8ae5003600c40198309067a011a00dc001001a2e2400280110012142c555808707ad00460048134801b002409a80090006017c0088077002602740068ae506120cf402c4011a24604bc004800300be229401b8091067a02c4346400d803e0024891812f001a085c0348073023608f400a850b15560f5c043805c801b028445280a28013000c00880090056006c06b821f1fc50026008801f0006002488e823505b244e431b815b063a0d3c02a889f0dc2336a004c00905d6007426e822280130044025800300be00d4056888505aa28c403080090c42106c00b818d001900d65c48523001228c41b78c948013000c00a80110096083c01a805f008a01e4027800900c900d60018031008e0cf401d401d8022012c00a82eb05e6)) (q (ReplayFast.packedGroup 3 0x341208005003e000c7c58011001a001c001800f003213ac0384007803e000432780090b16090401380090b160904001800b000219245a7801308fe179c3dd80071799004e00086490c06181c00980010c92181c04f850501261e2c16382ed080e221421c9000802717c42e7907f05d500260008449057a456c83791830012003c01389f713d21b5400c40098892456c1578009190500466dc8221049209345b58d5f1ee636a2006c85d00010026049800080070024000801f2312000c28280828013000400486070c9100261a18361036e0bb2001c09f00030004011801f0a3e213c0258613001244741939131041e) (q (ReplayFast.packedGroup 1 0x192467e85050c0e2d3c7f780d70f161b841638aab01ca00844428f09037e07640ca85231f7a005c6b284ab00ea14b401f8d391a5a00ba001c0010012) (ReplayFast.packedGroup 0 0x832d00023a040008009003e000c04f8f8b0c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30525 : (runProg 6 (evenMask 217) (s30525,get4 s30525 0) p30525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s30525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4088,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5132 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,(R Z6894 u99 99),Z1862,Z1862⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7838 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z164,(R Z4382 u93 93),Z164,Z164⟩,⟨Z1102,(R Z5446 u109 109),Z1102,Z1102⟩,⟨(R Z2078 u112 112),(R Z7080 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3357⟩,⟨⟨(R u71 Z363 71),(R (R Z4756 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5745,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,(R Z7318 u116 116),Z2271,Z2271⟩,Z3611⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨Z1714,(R Z6783 u28 28),Z1714,Z1714⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7591 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4146 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5160 u84 84),Z917,Z917⟩,⟨Z1928,Z6923,Z1928,Z1928⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4482 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5483 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),(R Z7165 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R Z4801 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5809,Z1391,Z1391⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7400,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3665⟩,⟨⟨Z669,(R Z4967 u93 93),Z669,Z669⟩,⟨Z1749,Z6813,Z1749,Z1749⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7628 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4200 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5224 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z6990 u116 116),Z1963,Z1963⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z4591 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u32 32),(R Z5545 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z7224,Z2207,Z2207⟩,Z3452⟩,⟨⟨(R u90 Z486 90),(R Z4840 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),Z6731,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z7466 u116 116),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),(R Z5021 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z6846 u28 28) u116 116),Z1773,Z1773⟩,⟨(R u117 Z2757 117),(R (R Z7746 u28 28) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨Z87,Z4331,Z87,Z87⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z7049,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3317⟩,⟨⟨(R u71 Z331 71),Z4675,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5678,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R Z7285 u116 116),Z2244,Z2244⟩,Z3519⟩,⟨⟨(R Z543 u76 76),(R Z4874 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6753,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7523 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R (R Z5088 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z6875,Z1827,Z1827⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7792 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z5139 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6898,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2961 121),(R Z7852 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4391 u93 93) u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5456 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z7126 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3375⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5759,Z1373,Z1373⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7341 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3633⟩,⟨⟨Z621,Z4927,Z621,Z621⟩,⟨Z1724,Z6790,Z1724,Z1724⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7595 u28 28) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4158 u84 84) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5170 u84 84) u109 109),Z926,Z926⟩,⟨Z1937,Z6933,Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨Z268,Z4532,Z268,Z268⟩,⟨(R u7 Z1149 7),Z5501,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z2167 110),(R Z7178 u28 28),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),(R (R Z4805 u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),Z5855,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2402 48),(R Z7416 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3677⟩,⟨⟨(R Z678 u46 46),(R Z4973 u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1754,(R Z6829 u28 28),Z1754,Z1754⟩,⟨Z2668,(R Z7688 u28 28),Z2668,Z2668⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R Z5229 u93 93),Z974,Z974⟩,⟨Z1977,(R (R Z6999 u28 28) u116 116),Z1977,Z1977⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z318 71),Z4613,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5557 u93 93),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2222,(R (R Z7250 u28 28) u99 99),Z2222,Z2222⟩,Z3469⟩,⟨⟨Z503,(R Z4849 u76 76),Z503,Z503⟩,⟨(R u63 Z1571 63),Z6737,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u48 Z2461 48),(R Z7484 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5031 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,Z6858,Z1789,Z1789⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z7752 u28 28) u99 99) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4338 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),Z5283,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z7056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3322⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),Z5696,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2248 48),Z7294,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3533⟩,⟨⟨Z548,(R Z4889 u76 76),Z548,Z548⟩,⟨(R u1 Z1663 1),Z6759,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7547 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3782⟩,⟨⟨Z758,(R Z5097 u84 84),Z758,Z758⟩,⟨Z1831,(R Z6881 u116 116),Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7808,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z5146 u84 84),Z877,Z877⟩,⟨Z1893,Z6902,Z1893,Z1893⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4403 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5465 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7145 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨Z386,(R (R Z4770 u76 76) u93 93),Z386,Z386⟩,⟨Z1381,Z5774,Z1381,Z1381⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7360 u28 28) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3644⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4932,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,(R Z6796 u28 28),Z1734,Z1734⟩,⟨Z2623,(R Z7613 u99 99),Z2623,Z2623⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4167 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z5208 u93 93),Z941,Z941⟩,⟨(R Z1949 u46 46),(R Z6939 u99 99),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3048 121)⟩,⟨⟨Z294,Z4556,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5526 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z7198,Z2177,Z2177⟩,Z3434⟩,⟨⟨Z453,(R (R Z4815 u76 76) u93 93),Z453,Z453⟩,⟨Z1461,Z6713,Z1461,Z1461⟩,⟨(R u48 Z2406 48),(R Z7437 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3696⟩,⟨⟨Z683,(R Z4994 u109 109),Z683,Z683⟩,⟨Z1759,(R Z6837 u116 116),Z1759,Z1759⟩,⟨Z2675,(R (R Z7716 u99 99) u116 116),Z2675,Z2675⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5250 u109 109),Z982,Z982⟩,⟨(R u7 Z1987 7),(R (R Z7020 u99 99) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u71 Z322 71),(R Z4627 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5572 u93 93),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2236 u99 99),(R (R Z7255 u28 28) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3498⟩,⟨⟨Z518,(R Z4857 u76 76),Z518,Z518⟩,⟨(R u96 Z1585 96),Z6743,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7497,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3741⟩,⟨⟨(R u7 Z723 7),Z5049,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6863 u99 99),Z1819,Z1819⟩,⟨(R u62 Z2789 62),(R Z7760 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4348,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5298,Z1079,Z1079⟩,⟨(R u48 Z2045 48),Z7064,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3333⟩,⟨⟨(R u7 Z339 7),(R (R Z4737 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5712,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2254 48),Z7298,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3572⟩,⟨⟨Z555,(R (R Z4907 u84 84) u93 93),Z555,Z555⟩,⟨(R u1 Z1675 1),Z6764,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2576,(R Z7568 u28 28),Z2576,Z2576⟩,Z3800⟩,⟨⟨(R u96 Z798 96),(R (R Z5105 u84 84) u93 93),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1835,Z6886,Z1835,Z1835⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7817 u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4135 u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z907 90),(R Z5152 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1919 u109 109),Z6918,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5473 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7154 u99 99),Z2136,Z2136⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R (R Z4776 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R Z5791 u109 109),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7381 u99 99) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z654,(R Z4958 u109 109),Z654,Z654⟩,⟨Z1740,Z6807,Z1740,Z1740⟩,⟨Z2637,Z7623,Z2637,Z2637⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4182 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5214 u109 109),Z961,Z961⟩,⟨(R u110 Z1955 110),(R Z6964 u99 99),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R Z3069 u127 127)⟩,⟨⟨Z298,Z4582,Z298,Z298⟩,⟨(R u71 Z1172 71),(R Z5536 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z7211,Z2194,Z2194⟩,Z3443⟩,⟨⟨(R u90 Z472 90),(R (R Z4820 u76 76) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),Z6720,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),(R Z7450 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3713⟩,⟨⟨(R u110 Z693 110),Z5010,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1763,(R Z6842 u28 28),Z1763,Z1763⟩,⟨Z2682,(R (R Z7739 u28 28) u116 116),Z2682,Z2682⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),Z5262,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),Z7037,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4641 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5663,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2240 u99 99),(R Z7274 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3505⟩,⟨⟨Z535,(R Z4866 u76 76),Z535,Z535⟩,⟨(R u96 Z1640 96),Z6748,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2509 57),(R Z7512 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R u71 Z739 71),(R (R Z5065 u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,(R (R Z6867 u99 99) u116 116),Z1823,Z1823⟩,⟨(R u63 Z2842 63),(R (R Z7766 u28 28) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4015 u76 76)⟩⟩,⟨⟨⟨Z160,Z4362,Z160,Z160⟩,⟨Z1090,(R (R Z5423 u93 93) u109 109),Z1090,Z1090⟩,⟨(R u120 Z2062 120),Z7074,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3351⟩,⟨⟨(R u7 Z343 7),(R Z4749 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5727 u109 109),Z1358,Z1358⟩,⟨(R u48 Z2260 48),Z7304,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3589⟩,⟨⟨Z564,(R (R Z4913 u84 84) u109 109),Z564,Z564⟩,⟨(R u65 Z1703 65),(R Z6777 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,(R Z7586 u116 116),Z2584,Z2584⟩,Z3825⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1844,Z6890,Z1844,Z1844⟩,⟨(R u57 Z2941 57),(R Z7827 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4090 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5133 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u99 99) u116 116),Z6895,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u121 Z2955 121),(R Z7844 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z165,(R Z4384 u93 93),Z165,Z165⟩,⟨Z1103,Z5448,Z1103,Z1103⟩,⟨Z2083,Z7096,Z2083,Z2083⟩,Z3359⟩,⟨⟨(R u71 Z364 71),(R (R Z4757 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5753 u109 109),Z1369,Z1369⟩,⟨Z2276,Z7320,Z2276,Z2276⟩,Z3613⟩,⟨⟨Z609,(R Z4923 u93 93),Z609,Z609⟩,⟨Z1718,Z6785,Z1718,Z1718⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7592 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z918,(R Z5163 u84 84),Z918,Z918⟩,⟨Z1930,Z6924,Z1930,Z1930⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4494,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5486 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),(R Z7168 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3420⟩,⟨⟨(R u65 Z424 65),(R Z4802 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5823 u109 109),Z1392,Z1392⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7407,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3670⟩,⟨⟨(R Z675 u46 46),(R Z4968 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1750,Z6814,Z1750,Z1750⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7630 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4210,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5225 u93 93),Z969,Z969⟩,⟨(R u110 Z1965 110),(R (R Z6994 u28 28) u99 99),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4592 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),(R Z5546 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,Z7244,Z2212,Z2212⟩,Z3454⟩,⟨⟨(R Z488 u76 76),(R (R Z4841 u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,Z6732,Z1553,Z1553⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7469 u99 99),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3724⟩,⟨⟨(R u7 Z710 7),Z5023,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,(R Z6849 u99 99),Z1782,Z1782⟩,⟨(R u117 Z2758 117),(R (R Z7749 u28 28) u99 99),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z88,Z4332,Z88,Z88⟩,⟨(R Z1046 u53 53),Z5272,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2013 71),Z7050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3318⟩,⟨⟨(R u71 Z332 71),Z4676,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),(R Z5681 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2245,Z7287,Z2245,Z2245⟩,Z3525⟩,⟨⟨(R Z544 u76 76),(R (R Z4877 u76 76) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6754 u28 28),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7527 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R Z5093 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z6876 u116 116),Z1828,Z1828⟩,⟨(R u120 Z2858 120),(R Z7798 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5140 u84 84) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6899 u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z190 u84 84),(R (R Z4392 u93 93) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),Z5458,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u71 Z368 71),(R (R Z4762 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,(R Z5762 u109 109),Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7354 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3635⟩,⟨⟨Z625,Z4928,Z625,Z625⟩,⟨Z1726,(R Z6791 u116 116),Z1726,Z1726⟩,⟨Z2613,(R Z7596 u28 28),Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4159 u84 84) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R Z5178 u84 84),Z928,Z928⟩,⟨Z1943,Z6934,Z1943,Z1943⟩,(R u57 Z3034 57)⟩,⟨⟨Z269,Z4535,Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5521 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2169 110),(R Z7192 u28 28),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3427⟩,⟨⟨(R u65 Z431 65),(R Z4807 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z6061 u28 28),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2403 48),Z7419,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3689⟩,⟨⟨Z679,(R Z4974 u93 93),Z679,Z679⟩,⟨Z1755,Z6831,Z1755,Z1755⟩,⟨Z2669,(R (R Z7695 u28 28) u116 116),Z2669,Z2669⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5230 u93 93),Z976,Z976⟩,⟨(R u7 Z1981 7),Z7003,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R (R Z5560 u93 93) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2225,(R Z7252 u28 28),Z2225,Z2225⟩,Z3471⟩,⟨⟨Z514,(R (R Z4851 u76 76) u109 109),Z514,Z514⟩,⟨(R u63 Z1572 63),(R Z6738 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u48 Z2463 48),Z7489,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),(R Z5034 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z6859,Z1790,Z1790⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7753 u28 28) u99 99),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5286 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,Z7059,Z2030,Z2030⟩,Z3323⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5700,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u48 Z2249 48),Z7295,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3545⟩,⟨⟨Z550,(R Z4892 u76 76),Z550,Z550⟩,⟨(R u1 Z1666 1),Z6760,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7557,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3787⟩,⟨⟨(R u48 Z771 48),(R Z5100 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1832,(R Z6883 u116 116),Z1832,Z1832⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7810 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z5148 u84 84),Z887,Z887⟩,⟨(R Z1894 u53 53),Z6904,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z194,(R Z4404 u93 93),Z194,Z194⟩,⟨(R (R Z1128 u94 94) u118 118),Z5467,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z7148,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨Z387,(R Z4773 u76 76),Z387,Z387⟩,⟨Z1384,Z5777,Z1384,Z1384⟩,⟨Z2308,Z7367,Z2308,Z2308⟩,Z3645⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4935,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1735,(R Z6799 u99 99),Z1735,Z1735⟩,⟨Z2632,(R Z7614 u99 99),Z2632,Z2632⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4168 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z5210,Z942,Z942⟩,⟨Z1951,Z6942,Z1951,Z1951⟩,(R u121 Z3058 121)⟩,⟨⟨Z295,Z4568,Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z5530 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z2180 110),Z7199,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3437⟩,⟨⟨(R Z461 u26 26),(R (R Z4816 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1469 u61 61),Z6715,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7442 u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3707⟩,⟨⟨(R u110 Z687 110),Z4996,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1760,(R Z6839 u28 28),Z1760,Z1760⟩,⟨Z2676,(R Z7728 u116 116),Z2676,Z2676⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z5258,Z983,Z983⟩,⟨(R u7 Z1990 7),(R Z7029 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z324 71),(R Z4628 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5575 u93 93),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2237 u99 99),(R Z7265 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3500⟩,⟨⟨Z519,(R Z4859 u76 76),Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),Z6744,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7499 u116 116),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z725 7),(R (R Z5059 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z6864 u99 99),Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R (R Z7761 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u48 Z2048 48),Z7069,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3337⟩,⟨⟨(R u7 Z340 7),(R Z4739 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5715,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u48 Z2255 48),Z7299,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3574⟩,⟨⟨Z557,(R Z4909 u84 84),Z557,Z557⟩,⟨(R u65 Z1692 65),Z6765,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z7569,Z2579,Z2579⟩,Z3818⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1836,Z6887,Z1836,Z1836⟩,⟨(R u57 Z2933 57),(R Z7823 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z908 90),(R Z5155 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5475,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R (R Z7156 u99 99) u116 116),Z2145,Z2145⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R Z4778 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5794 u109 109),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z7392,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z655,Z4960,Z655,Z655⟩,⟨Z1741,(R Z6808 u28 28),Z1741,Z1741⟩,⟨Z2652,Z7624,Z2652,Z2652⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4184 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5216,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z6965,Z1957,Z1957⟩,Z3071⟩,⟨⟨(R u7 Z304 7),Z4583,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5537 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z7217 u28 28),Z2196,Z2196⟩,Z3445⟩,⟨⟨(R u90 Z476 90),(R (R Z4821 u76 76) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1473 u61 61),(R Z6724 u99 99),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R Z7451 u28 28) u116 116),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3716⟩,⟨⟨(R u110 Z696 110),(R Z5013 u109 109),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1764,(R Z6843 u28 28),Z1764,Z1764⟩,⟨Z2686,(R (R Z7741 u28 28) u99 99),Z2686,Z2686⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4327,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u28 28),Z5263,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1996 7),Z7038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4642 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5664 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2241 u99 99),(R Z7275 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3506⟩,⟨⟨Z538,(R (R Z4868 u76 76) u109 109),Z538,Z538⟩,⟨(R u96 Z1649 96),Z6749,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2535 121),Z7518,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨(R u71 Z740 71),(R Z5067 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,Z6870,Z1824,Z1824⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7768 u28 28) u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4016 u76 76)⟩⟩,⟨⟨⟨Z161,Z4363,Z161,Z161⟩,⟨Z1097,(R Z5425 u93 93),Z1097,Z1097⟩,⟨(R u120 Z2068 120),(R Z7075 u99 99),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3352⟩,⟨⟨(R u7 Z344 7),(R (R Z4751 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z5730 u109 109),Z1361,Z1361⟩,⟨(R u48 Z2261 48),Z7307,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3591⟩,⟨⟨(R Z569 u28 28),(R Z4915 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1704 65),Z6779,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z7588 u28 28),Z2585,Z2585⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R Z5127 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1855,(R Z6891 u28 28),Z1855,Z1855⟩,⟨(R u57 Z2945 57),(R (R Z7828 u99 99) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4092 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5136 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u99 99),Z6896,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u121 Z2956 121),(R Z7846 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z166,(R Z4388 u93 93),Z166,Z166⟩,⟨Z1105,Z5452,Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z7097 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372⟩,⟨⟨(R u71 Z365 71),(R (R Z4758 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,Z5755,Z1370,Z1370⟩,⟨Z2282,(R Z7322 u28 28),Z2282,Z2282⟩,Z3620⟩,⟨⟨Z615,Z4925,Z615,Z615⟩,⟨Z1720,(R Z6786 u99 99),Z1720,Z1720⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7593 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R (R Z5166 u84 84) u109 109),Z919,Z919⟩,⟨Z1931,(R Z6925 u99 99),Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z247,Z4495,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5494,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),Z7173,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R Z4803 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5826 u109 109),Z1393,Z1393⟩,⟨(R (R u110 (R Z2396 u109 109) 110) u112 112),Z7412,(R (R u110 (R Z2396 u109 109) 110) u112 112),(R (R u110 (R Z2396 u109 109) 110) u112 112)⟩,Z3672⟩,⟨⟨(R Z676 u46 46),(R Z4969 u93 93),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1752,(R Z6816 u116 116),Z1752,Z1752⟩,⟨(R (R Z2664 u99 99) u116 116),Z7634,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5226 u93 93),Z971,Z971⟩,⟨(R u110 Z1968 110),(R Z6995 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3107⟩,⟨⟨(R u7 Z316 7),Z4602,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5549 u93 93),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2219,Z7245,Z2219,Z2219⟩,Z3456⟩,⟨⟨Z493,(R Z4844 u76 76),Z493,Z493⟩,⟨Z1564,Z6733,Z1564,Z1564⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7470 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3725⟩,⟨⟨(R u7 Z713 7),Z5027,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z6852,Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R (R Z7750 u28 28) u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4334,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z5275,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),(R Z7051 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319⟩,⟨⟨(R u71 Z333 71),Z4688,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),(R Z5685 u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2246,(R Z7288 u116 116),Z2246,Z2246⟩,Z3528⟩,⟨⟨Z545,(R (R Z4878 u76 76) u109 109),Z545,Z545⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6756,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u71 Z749 71),(R (R Z5094 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z6878,Z1829,Z1829⟩,⟨(R u117 Z2863 117),(R Z7799 u99 99),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4115,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5142 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u116 116),Z6900,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4399 u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5459,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R Z7133 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3380⟩,⟨⟨(R u71 Z369 71),(R (R Z4763 u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,(R Z5763 u109 109),Z1376,Z1376⟩,⟨(R Z2292 u76 76),(R (R Z7355 u28 28) u99 99),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3641⟩,⟨⟨(R Z646 u93 93),(R Z4929 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,Z6793,Z1729,Z1729⟩,⟨Z2619,(R Z7605 u99 99),Z2619,Z2619⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4160 u84 84) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5181 u84 84),Z938,Z938⟩,⟨(R Z1946 u46 46),Z6937,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨Z270,Z4548,Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5522 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2173 110),(R Z7195 u99 99),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3428⟩,⟨⟨Z436,(R Z4811 u76 76),Z436,Z436⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6281,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7421 u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3690⟩,⟨⟨Z680,(R Z4977 u93 93),Z680,Z680⟩,⟨Z1757,(R Z6832 u99 99),Z1757,Z1757⟩,⟨Z2670,(R Z7710 u116 116),Z2670,Z2670⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5233 u93 93),Z977,Z977⟩,⟨(R u7 Z1984 7),(R Z7007 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z320 71),Z4615,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5561 u93 93) u109 109),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2228,(R Z7253 u28 28),Z2228,Z2228⟩,Z3472⟩,⟨⟨Z515,(R Z4853 u76 76),Z515,Z515⟩,⟨(R Z1574 u32 32),Z6740,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u48 Z2472 48),Z7490,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3738⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z6861 u116 116),Z1791,Z1791⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7757 u28 28) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4340 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5287 u109 109),Z1076,Z1076⟩,⟨(R u48 Z2035 48),Z7060,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3326⟩,⟨⟨(R u7 Z337 7),(R (R Z4733 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5709 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2252,Z7296,Z2252,Z2252⟩,Z3547⟩,⟨⟨Z551,(R Z4896 u76 76),Z551,Z551⟩,⟨(R u1 Z1672 1),Z6761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7561,Z2560,Z2560⟩,Z3789⟩,⟨⟨(R Z779 u32 32),(R (R Z5103 u84 84) u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1833,Z6884,Z1833,Z1833⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7812,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4132 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),(R (R Z5149 u84 84) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1897 u53 53),(R Z6910 u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5468,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z7150 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z4774 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,Z5781,Z1385,Z1385⟩,⟨Z2310,(R Z7370 u99 99),Z2310,Z2310⟩,Z3647⟩,⟨⟨Z652,(R Z4952 u93 93),Z652,Z652⟩,⟨Z1736,Z6802,Z1736,Z1736⟩,⟨Z2634,(R Z7615 u99 99),Z2634,Z2634⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4170 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨(R u110 Z1952 110),Z6960,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z3059 121)⟩,⟨⟨Z296,Z4570,Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5533 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),(R Z7200 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3439⟩,⟨⟨Z462,(R (R Z4817 u76 76) u93 93),Z462,Z462⟩,⟨(R Z1470 u61 61),Z6716,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z7446 u28 28) u99 99),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3708⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨Z1761,(R Z6840 u28 28),Z1761,Z1761⟩,⟨Z2680,(R (R Z7734 u28 28) u99 99),Z2680,Z2680⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4315 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z5259,Z986,Z986⟩,⟨(R u7 Z1992 7),Z7031,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4630 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5579 u93 93),Z1235,Z1235⟩,⟨Z2238,(R Z7270 u116 116),Z2238,Z2238⟩,Z3501⟩,⟨⟨Z531,(R Z4862 u76 76),Z531,Z531⟩,⟨(R u96 Z1637 96),Z6745,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7503,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3758⟩,⟨⟨(R u71 Z733 71),(R Z5062 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,(R Z6865 u99 99),Z1821,Z1821⟩,⟨(R u62 Z2792 62),(R Z7763 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z156,Z4351,Z156,Z156⟩,⟨Z1084,Z5305,Z1084,Z1084⟩,⟨(R Z2053 u56 56),Z7070,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3339⟩,⟨⟨(R u7 Z341 7),(R (R Z4743 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨Z2258,(R Z7300 u99 99),Z2258,Z2258⟩,Z3575⟩,⟨⟨Z559,(R Z4910 u84 84),Z559,Z559⟩,⟨(R u65 Z1694 65),(R Z6769 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z7578 u28 28),Z2581,Z2581⟩,Z3823⟩,⟨⟨Z811,(R (R Z5109 u84 84) u93 93),Z811,Z811⟩,⟨Z1837,Z6888,Z1837,Z1837⟩,⟨(R u57 Z2936 57),(R Z7824 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R (R Z5157 u84 84) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1925,Z6920,Z1925,Z1925⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5479,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z7158,Z2151,Z2151⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R Z4782 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5802,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7393 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨Z1744,Z6810,Z1744,Z1744⟩,⟨Z2657,(R Z7625 u116 116),Z2657,Z2657⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4195,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z5220,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 Z1959 110),(R Z6969 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z305 7),Z4584,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5540 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z7220 u99 99),Z2198,Z2198⟩,Z3446⟩,⟨⟨(R u90 Z483 90),(R (R Z4824 u76 76) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),Z6727,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7454 u99 99),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3718⟩,⟨⟨(R Z699 u94 94),Z5015,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1770,(R Z6844 u28 28),Z1770,Z1770⟩,⟨(R Z2689 u56 56),(R Z7742 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z7042,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4643 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5670,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2242,(R (R Z7276 u99 99) u116 116),Z2242,Z2242⟩,Z3512⟩,⟨⟨(R Z540 u76 76),(R Z4870 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6750,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7520 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z6872 u116 116),Z1825,Z1825⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7777 u99 99),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨Z162,Z4364,Z162,Z162⟩,⟨Z1098,(R Z5429 u93 93),Z1098,Z1098⟩,⟨(R u120 Z2072 120),Z7078,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3353⟩,⟨⟨(R u71 Z361 71),(R (R Z4753 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5738,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2266,Z7308,Z2266,Z2266⟩,Z3595⟩,⟨⟨(R Z571 u28 28),(R Z4916 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1706 u99 99),Z6780,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2586,(R Z7589 u28 28),Z2586,Z2586⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z6892,Z1857,Z1857⟩,⟨(R u57 Z2946 57),(R (R Z7830 u99 99) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5138 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6897,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u121 Z2957 121),(R Z7849 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4390 u93 93) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z5454,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7105 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373⟩,⟨⟨(R u71 Z366 71),(R (R Z4759 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,Z5756,Z1372,Z1372⟩,⟨(R Z2289 u112 112),Z7334,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3632⟩,⟨⟨Z620,Z4926,Z620,Z620⟩,⟨Z1723,Z6789,Z1723,Z1723⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7594 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4155 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R Z5167 u84 84) u109 109),Z922,Z922⟩,⟨Z1936,Z6928,Z1936,Z1936⟩,(R u57 Z3032 57)⟩,⟨⟨Z267,Z4506,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z7174,Z2164,Z2164⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R Z4804 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5830 u109 109),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2401,(R Z7413 u28 28),Z2401,Z2401⟩,Z3675⟩,⟨⟨(R Z677 u46 46),(R (R Z4971 u93 93) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1753,(R Z6822 u99 99),Z1753,Z1753⟩,⟨(R Z2665 u99 99),(R (R Z7650 u28 28) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z5227 u93 93) u109 109),Z973,Z973⟩,⟨(R Z1973 u118 118),(R Z6996 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z317 7),Z4603,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5553 u93 93),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2221,(R Z7249 u28 28),Z2221,Z2221⟩,Z3458⟩,⟨⟨Z500,(R Z4847 u76 76),Z500,Z500⟩,⟨(R u63 Z1566 63),Z6735,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u48 Z2459 48),Z7483,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3733⟩,⟨⟨(R u7 Z714 7),(R Z5030 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z6856 u99 99),Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R (R Z7751 u28 28) u99 99),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z5279,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),Z7055,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨Z334,Z4702,Z334,Z334⟩,⟨(R u90 Z1322 90),Z5693,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2247 48),(R Z7290 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3531⟩,⟨⟨Z547,(R (R Z4881 u76 76) u109 109),Z547,Z547⟩,⟨Z1659,(R Z6757 u99 99),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7537 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5096 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,(R Z6879 u116 116),Z1830,Z1830⟩,⟨(R u120 Z2914 120),(R (R Z7801 u99 99) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5143 u84 84),Z864,Z864⟩,⟨Z1871,Z6901,Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4400 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5462,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z7134 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),(R (R Z4766 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z5766 u109 109),Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7359 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3642⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4931,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1732,Z6795,Z1732,Z1732⟩,⟨Z2620,(R Z7610 u116 116),Z2620,Z2620⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨(R Z1948 u46 46),Z6938,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3047 121)⟩,⟨⟨Z287,Z4554,Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5524 u93 93) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 Z2175 110),Z7196,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3430⟩,⟨⟨Z440,(R (R Z4814 u76 76) u93 93),Z440,Z440⟩,⟨Z1450,(R Z6409 u28 28),Z1450,Z1450⟩,⟨(R u48 Z2405 48),Z7425,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3691⟩,⟨⟨(R u110 Z682 110),Z4991,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1758,Z6835,Z1758,Z1758⟩,⟨Z2674,(R Z7713 u99 99),Z2674,Z2674⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z5247,Z980,Z980⟩,⟨(R u7 Z1986 7),(R Z7009 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1222 96),(R (R Z5564 u93 93) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2234,(R Z7254 u28 28),Z2234,Z2234⟩,Z3491⟩,⟨⟨Z517,(R Z4854 u76 76),Z517,Z517⟩,⟨(R u96 Z1584 96),(R Z6741 u99 99),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z7491 u28 28),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3739⟩,⟨⟨(R u7 Z722 7),Z5045,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6862,Z1818,Z1818⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7759 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4347,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5290 u109 109),Z1077,Z1077⟩,⟨(R u48 Z2041 48),(R Z7061 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3328⟩,⟨⟨(R u7 Z338 7),(R Z4734 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5711,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2253 48),(R Z7297 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3550⟩,⟨⟨Z553,(R Z4904 u84 84),Z553,Z553⟩,⟨(R u1 Z1674 1),(R Z6762 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2566,(R Z7562 u116 116),Z2566,Z2566⟩,Z3799⟩,⟨⟨(R u96 Z787 96),(R (R Z5104 u84 84) u93 93),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1834,Z6885,Z1834,Z1834⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7813 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4134 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z899 90),(R Z5151 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1903 117),Z6911,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3018⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5471,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z7153 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z4775 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5790 u109 109),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7378 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3649⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨Z1738,(R Z6804 u116 116),Z1738,Z1738⟩,⟨Z2635,(R (R Z7616 u99 99) u116 116),Z2635,Z2635⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R Z4172 u84 84),Z35,Z35⟩,⟨Z958,Z5212,Z958,Z958⟩,⟨Z1954,(R Z6961 u28 28),Z1954,Z1954⟩,(R u121 Z3060 121)⟩,⟨⟨Z297,Z4571,Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z5534 u93 93) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z7203,Z2189,Z2189⟩,Z3441⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1471 u61 61),Z6718,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7449 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3710⟩,⟨⟨(R u110 Z691 110),Z5007,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1762,(R (R Z6841 u28 28) u99 99),Z1762,Z1762⟩,⟨Z2681,(R Z7738 u28 28),Z2681,Z2681⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4316 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z5260 u109 109),Z989,Z989⟩,⟨(R u7 Z1993 7),(R Z7032 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z326 71),(R Z4631 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5655 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u99 99),(R Z7273 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3503⟩,⟨⟨Z532,(R Z4863 u76 76),Z532,Z532⟩,⟨(R u96 Z1638 96),(R Z6746 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2507,(R Z7510 u116 116),Z2507,Z2507⟩,Z3759⟩,⟨⟨(R u71 Z736 71),(R Z5063 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R Z6866 u99 99),Z1822,Z1822⟩,⟨Z2825,(R (R Z7764 u28 28) u116 116),Z2825,Z2825⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨Z158,Z4361,Z158,Z158⟩,⟨Z1088,(R Z5419 u93 93),Z1088,Z1088⟩,⟨(R u120 Z2059 120),Z7073,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3341⟩,⟨⟨(R u7 Z342 7),(R Z4745 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,(R Z5726 u109 109),Z1355,Z1355⟩,⟨(R u48 Z2259 48),Z7303,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3579⟩,⟨⟨Z561,(R Z4911 u84 84),Z561,Z561⟩,⟨(R u65 Z1695 65),(R Z6772 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z7584,Z2582,Z2582⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R (R Z5110 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z6889,Z1838,Z1838⟩,⟨(R u57 Z2940 57),(R (R Z7825 u99 99) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4143 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5159 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,(R Z6922 u28 28),Z1927,Z1927⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4478,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5482 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z7163,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R (R Z4799 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5805,Z1390,Z1390⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7398,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3663⟩,⟨⟨Z663,Z4964,Z663,Z663⟩,⟨Z1746,(R Z6811 u99 99),Z1746,Z1746⟩,⟨(R (R Z2660 u99 99) u116 116),Z7627,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4196,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5223 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 Z1961 110),Z6973,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4590 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5542 u93 93),Z1182,Z1182⟩,⟨Z2200,Z7223,Z2200,Z2200⟩,Z3451⟩,⟨⟨(R u90 Z485 90),(R Z4839 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1510 62),(R Z6729 u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z7461 u99 99),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3719⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨Z1771,(R Z6845 u28 28),Z1771,Z1771⟩,⟨Z2690,(R Z7745 u28 28),Z2690,Z2690⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R Z5269 u109 109),Z1028,Z1028⟩,⟨(R u71 Z2007 71),(R Z7043 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4644 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5672 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2243 48),Z7283,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3517⟩,⟨⟨(R Z541 u76 76),(R Z4871 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6751,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 Z2541 121),(R Z7522 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3764⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,Z6874,Z1826,Z1826⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7780 u99 99) u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨⟨Z163,(R Z4380 u93 93),Z163,Z163⟩,⟨Z1101,Z5444,Z1101,Z1101⟩,⟨(R u120 Z2075 120),Z7079,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3355⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5741,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2270,Z7311,Z2270,Z2270⟩,Z3596⟩,⟨⟨(R Z572 u28 28),(R Z4919 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,Z6782,Z1712,Z1712⟩,⟨Z2596,(R (R Z7590 u28 28) u99 99),Z2596,Z2596⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5129 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,Z6893,Z1859,Z1859⟩,⟨(R u57 Z2947 57),(R Z7831 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30525 ok30525)
