import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451723) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 100067101294636) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 136354072559706) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8781587004781436207116) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605194) (lf 16644137080) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 132504104607917) (lf 100062672142390) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956382669815962) (lf 9150666049822886068324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 1745045) (lf 864776894657544220) (lf 1745045) (lf 1745045)) (node (lf 12886466742) (lf 868410) (lf 12886466742) (lf 12886466742)) (node (lf 128108474425509) (lf 1130525562596212762) (lf 128108474425509) (lf 128108474425509)) (lf 3473723)) (node (node (lf 6375612447) (lf 1080949679992946716) (lf 6375612447) (lf 6375612447)) (node (lf 1908937) (lf 9150566950839874437184) (lf 1908937) (lf 1908937)) (node (lf 7584210991) (lf 1130534361507938372) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 1597579) (lf 981884780365135883) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 990909030104334484) (lf 9150548947436481200212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 206716307161204) (lf 7453232285785140805654) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 12416606357) (lf 116560447045686) (lf 12416606357) (lf 12416606357)) (node (lf 53332690034775) (lf 138001461084168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 127555698245674) (lf 3277077) (lf 3277077))) (node (node (lf 12416376981) (lf 8265006121918684200988) (lf 12416376981) (lf 12416376981)) (node (lf 5033730115) (lf 1117012562409111610) (lf 5033730115) (lf 5033730115)) (node (lf 16577798375) (lf 792723702222815268) (lf 16577798375) (lf 16577798375)) (lf 3424585)) (node (node (lf 10625612834976808796176) (lf 1116992771199516712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385788735498) (lf 13422641224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171728) (lf 5682272789415183171592) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 131948912001035) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761493) (lf 9150566962934502342742) (lf 1761493) (lf 1761493)) (node (lf 1941725) (lf 7674611231267590848538) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 774704900767809564) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 138001461116940) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 909834889216999492) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 8265042170506912530496) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593)) (lf 3490133)) (node (node (lf 12013854883) (lf 1116998268757737512) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 9150566955237920948296) (lf 1695947) (lf 1695947)) (node (lf 8892402629997261095088) (lf 8781397851398063046664) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539327))) (node (node (node (lf 9740205152083120300038) (lf 1116998270033264704) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867253227720) (lf 1026940568922259546) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3227907) (lf 936839987327189024) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1116998268757737530) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 8191291228506517274698) (lf 3326251) (lf 3326251))) (node (node (lf 18143888187405) (lf 8412679153700431380508) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503909065) (lf 8412670166292385923136) (lf 15503909065) (lf 15503909065)) (node (lf 7584194667) (lf 138004279984176) (lf 7584194667) (lf 7584194667)) (lf 3424613)) (node (node (lf 1368103) (lf 117654858416168) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 125358553464916) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 104463000141836) (lf 2023635) (lf 2023635)) (lf 1116978477548142599)))) (node (node (node (node (lf 548869) (lf 963864884028997643) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 9150404810258172526636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430134419) (lf 131956428636256) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 104463537012756) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 1117009263874179083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281685164) (lf 105565330604086) (lf 131954281685164) (lf 131954281685164)) (node (lf 6241869853) (lf 1117024657037197418) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 104465954029606) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 963856087936090140) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 1008922871206674490) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040516) (lf 137999849668640) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375425)) (node (node (lf 10671579287) (lf 864785690750451752) (lf 10671579287) (lf 10671579287)) (node (lf 114912455598217) (lf 9150593972437638709312) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960495) (lf 1130534361910591562) (lf 7449960495) (lf 7449960495)) (lf 3482023))) (node (node (node (lf 873787397950750852) (lf 100062672109579) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 33538393350187) (lf 7896071249239915102252) (lf 33538393350187) (lf 33538393350187)) (node (lf 12618104422856248672278) (lf 8855419056655101018196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 936849887629803542) (lf 17249018089) (lf 17249018089))) (node (node (lf 113260302041226) (lf 123152416636939) (lf 113260302041226) (lf 113260302041226)) (node (lf 12349489300) (lf 125356540198966) (lf 12349489300) (lf 12349489300)) (node (lf 6510338079) (lf 138004279656456) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 882806693846089776) (lf 3277079) (lf 3277079))) (node (node (lf 1515671) (lf 8855301932278463594524) (lf 1515671) (lf 1515671)) (node (lf 1614019) (lf 125351439925306) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1130514568150859812) (lf 16577847527) (lf 16577847527)) (lf 3293515)) (node (node (lf 2617548835) (lf 123151745237032) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 8265096218100487585864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074449) (lf 6125012661583527231496) (lf 132507192074449) (lf 132507192074449)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 900825483422728203) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 11543593004) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711868617) (lf 1026938369899003990) (lf 16711868617) (lf 16711868617)) (node (lf 25636552798) (lf 104465953931290) (lf 25636552798) (lf 25636552798))) (node (node (lf 14026940553) (lf 10469310492) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 8855464076158700388406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 936859785516154954) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 126454307012636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 116561118134336) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117020816129425608) (lf 1130514568553513002) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359067)) (node (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 8486529204579442917448) (lf 1958095) (lf 1958095)) (node (lf 974965) (lf 936849886690279432) (lf 974965) (lf 974965)) (lf 819740903416971292))) (node (node (node (lf 106507) (lf 14630469643) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 9150593961442522431532) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909905947) (lf 1080983764853407834) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 114361557975072) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 774704904928591900) (lf 1220629) (lf 1220629)) (node (lf 1414163272303001626) (lf 981894675969933370) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15369789635) (lf 1130517865746268182) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 85837127663780156267462668) (lf 981870487788011548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 126458200129730) (lf 8043744292016778559552) (lf 126458200129730) (lf 126458200129730)) (node (lf 7584194605) (lf 114361558278224) (lf 7584194605) (lf 7584194605)) (lf 3359079)) (node (node (lf 30239724199971) (lf 1080983764853276712) (lf 30239724199971) (lf 30239724199971)) (node (lf 1008921229322158224) (lf 136353669906516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056371) (lf 828755799320117260) (lf 2056371) (lf 2056371)) (lf 3892641803)))) (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 954857684640153644) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995625029) (lf 136354743648356) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 909831588266197012) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 1117010363385823243) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 1130485978969063432) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 85769020981276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187618913386528) (lf 1008923970718318650) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1062977070777794724) (lf 16845881376) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506497)) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 15638077641) (lf 1116998268758081600) (lf 15638077641) (lf 15638077641)) (node (lf 132507192058063) (lf 1130534363252768862) (lf 132507192058063) (lf 132507192058063)) (lf 3506547))) (node (node (node (lf 2483101701) (lf 105557411708939) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 9150611997831264501844) (lf 14967038103) (lf 14967038103)) (node (lf 892989) (lf 765696601867157530) (lf 892989) (lf 892989))) (node (node (lf 3288473613) (lf 125351439925259) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 1130488178260787212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 1071961176730878000) (lf 3195163) (lf 3195163))) (node (node (lf 1515657) (lf 7896107269240841109532) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 1080990361923141690) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 1130496976098770982) (lf 132506789404901) (lf 132506789404901)) (lf 3244369)) (node (node (lf 3422871587) (lf 136347495383080) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 792708304429383688) (lf 132507057856721) (lf 132507057856721)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 963875879145439243) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 954857686116761644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711950549) (lf 1080981565830152278) (lf 16711950549) (lf 16711950549)) (node (lf 17248952545) (lf 127555698114586) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812111379) (lf 85769020833820) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321437) (lf 138001461182484) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 1071971072872398928) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 7896161312436369653788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276696404162) (lf 125357211287616) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930565173291) (lf 1130534359763107882) (lf 59930565173291) (lf 59930565173291)) (lf 3318163)) (node (node (lf 11611185315) (lf 16107044904) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192783) (lf 1035937872572366920) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 1044942874816839688) (lf 974931) (lf 974931)) (lf 10470121500))) (node (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 1116987273641803820) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765561280206010400794) (lf 8855464099248444571744) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 127556502716448) (lf 3482023) (lf 3482023))) (node (node (lf 10182981046450943836164) (lf 7084369465202851627036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 1080973869248479290) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 137999044313114) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 86321998758028) (lf 1008892085552283676) (lf 86321998758028) (lf 86321998758028)) (node (lf 180325276262468) (lf 963875880487796800) (lf 180325276262468) (lf 180325276262468)) (node (lf 15906676909) (lf 138004682702958) (lf 15906676909) (lf 15906676909)) (lf 3391851)) (node (node (lf 88859811120685952419553286) (lf 1117015860944044072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 14362165334) (lf 5839167571) (lf 5839167571)) (node (lf 1126035161941164210) (lf 882806691430170636) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 125351036780555)))) (node (node (node (node (lf 1335429) (lf 900819985864507403) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1026915279751823404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308438262509764628) (lf 16643981418) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1117028512710705334) (lf 747680004065984534) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647215) (lf 1026940568519524363) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 8412616117599299239990) (lf 1466515) (lf 1466515)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 855780697632538666) (lf 3326223) (lf 3326223))) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 1117010363385823290) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257891) (lf 16846225440) (lf 15638257891) (lf 15638257891)) (lf 3227973)) (node (node (lf 53330676293663) (lf 100059450884136) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979639883) (lf 119860189937736) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 630578716770140168) (lf 16040902862) (lf 16040902862)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 119856096297018) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 8265042159511796252716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14967038103) (lf 1117009263874359380) (lf 14967038103) (lf 14967038103)) (node (lf 2056429) (lf 7453232287984164061210) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 1080990363735162982) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 8855392018564662329398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973726) (lf 1130496974353940492) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490077) (lf 114361961480272) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 900805694495195164) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 132506789404873) (lf 1130514568285077542) (lf 132506789404873) (lf 132506789404873)) (lf 3375445)) (node (node (lf 11476967587) (lf 981890277923356712) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 141303419314353) (lf 6272640657369000624136) (lf 141303419314353) (lf 141303419314353)) (lf 3408255))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9150548925446248644652) (lf 3288719399) (lf 3288719399)) (node (lf 16711950537) (lf 8486511200076538052698) (lf 16711950537) (lf 16711950537)) (node (lf 3162371) (lf 792723697592205344) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 774704901707366428) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 963875879145439290) (lf 12953526455) (lf 12953526455)) (node (lf 17248821457) (lf 137998775877654) (lf 17248821457) (lf 17248821457)) (node (lf 3195179) (lf 999910180702109770) (lf 3195179) (lf 3195179))) (node (node (lf 33537319477275) (lf 954848890023739420) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026937276696404100) (lf 136352327729216) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13355938164705535279146) (lf 138001461411888) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3490145)) (node (node (lf 15369347237) (lf 116555346772008) (lf 15369347237) (lf 15369347237)) (node (lf 12396716473473078771728) (lf 1117002666804592712) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987)) (lf 1026906483658555403))) (node (node (node (lf 1155085) (lf 16107044871) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 12214288438) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956933029675210) (lf 9150621011627589025888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 104465954013220) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 8264961085922410414108) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 14630469690) (lf 4362575901) (lf 4362575901)) (node (lf 13134604253569890156580) (lf 1130500273828397082) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522871)) (node (node (lf 120956816359564) (lf 8855464061865049227292) (lf 120956816359564) (lf 120956816359564)) (node (lf 15638012101) (lf 8412697187890150195264) (lf 15638012101) (lf 15638012101)) (node (lf 62129856929839) (lf 138002669486160) (lf 62129856929839) (lf 62129856929839)) (lf 3539307)) (node (node (lf 15436406946) (lf 1117024657037197352) (lf 15436406946) (lf 15436406946)) (node (lf 5839151123) (lf 125358956118106) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 909831587729326092) (lf 2023543) (lf 2023543)) (lf 136347495235595))))) (node (node (node (node (node (lf 90117) (lf 900814492802809900) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 8264961094718503436332) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 125359358771296) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 828747003763834900) (lf 974951) (lf 974951))) (node (node (lf 86321394720901) (lf 1026937269984591883) (lf 86321394720901) (lf 86321394720901)) (node (lf 132503030833297) (lf 1080963973643714614) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810525) (lf 1080990361923174502) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1044928583178731558) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 900805692213379100) (lf 10537312389) (lf 10537312389)) (node (lf 12886466718) (lf 16107044922) (lf 12886466718) (lf 12886466718)) (node (lf 130307766132933) (lf 138004279803930) (lf 130307766132933) (lf 130307766132933)) (lf 3506491)) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 1646729) (lf 8412724209487914467392) (lf 1646729) (lf 1646729)) (node (lf 7449960551) (lf 1130517869235929162) (lf 7449960551) (lf 7449960551)) (lf 3408241))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 11476942986) (lf 7379562415175108132908) (lf 11476942986) (lf 11476942986)) (node (lf 1761367) (lf 8412697198885266473044) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 7674593214670058078230) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 12013838485) (lf 117659958689846) (lf 12013838485) (lf 12013838485)) (node (lf 6510338139) (lf 1130514566271811592) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 909831589742592042) (lf 3162391) (lf 3162391))) (node (node (lf 1237141) (lf 8412580074508629049372) (lf 1237141) (lf 1237141)) (node (lf 5570601027) (lf 1026943867054456890) (lf 5570601027) (lf 5570601027)) (node (lf 15638257831) (lf 1130500274499485732) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 10625756950164884652048) (lf 475176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113263322349706) (lf 131954818023496) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792662171696) (lf 675614713043927048) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 136347495383051) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101255881) (lf 1008923971389489238) (lf 15101255881) (lf 15101255881)) (node (lf 140754267504860) (lf 8191120065332397817882) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11879456909) (lf 819740897712603164) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 981884781439172662) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051153) (lf 1130514566540247052) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277089) (lf 936856486981271620) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940559313576148996) (lf 8412616123096857378880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063176) (lf 1130500274902138922) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359063)) (node (node (lf 15235080355) (lf 13422362664) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 8412724213885960978504) (lf 14966972619) (lf 14966972619)) (node (lf 9445818464107209818288) (lf 8781415865796572561416) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 85764591550475))) (node (node (node (lf 13490069641) (lf 13422362635) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 8486511174787770613804) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 12752191520) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 8043555121041219354652) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 13422362682) (lf 2039993) (lf 2039993)) (node (lf 6778806339) (lf 138001058545686) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 8781587038866296668234) (lf 3391789) (lf 3391789))) (node (node (lf 33537319477269) (lf 8855401011470265925660) (lf 33537319477269) (lf 33537319477269)) (node (lf 15503909059) (lf 8486457142587358347328) (lf 15503909059) (lf 15503909059)) (node (lf 7315742821) (lf 1130534360165761072) (lf 7315742821) (lf 7315742821)) (lf 3457381)) (node (node (lf 30239321546787) (lf 1117010363385823272) (lf 30239321546787) (lf 30239321546787)) (node (lf 132505178546321) (lf 126458065109076) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603)) (lf 1116978477548142603)))) (node (node (node (node (lf 548871) (lf 981879282806915083) (lf 548871) (lf 548871)) (node (lf 1333091880732491784) (lf 864785690750566444) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 1117009265149542484) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131953275011216) (lf 7822284278442500816950) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510321749) (lf 137998776573974) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 981870486714007580) (lf 1237015) (lf 1237015)) (node (lf 35738221944865) (lf 1026937269984591930) (lf 35738221944865) (lf 35738221944865)) (node (lf 1062977070778040484) (lf 138000118136864) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408193)) (node (node (lf 12819095707) (lf 11543085096) (lf 12819095707) (lf 12819095707)) (node (lf 15638012101) (lf 9150611986836148224064) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 1130525566220091472) (lf 7449927759) (lf 7449927759)) (lf 3359091))) (node (node (node (lf 1089541) (lf 100064887128118) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949585891350) (lf 9150566961834990714964) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1153058410315186360) (lf 999900282413105174) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187857) (lf 1080987063388209163) (lf 1187857) (lf 1187857)) (node (lf 101167016476820) (lf 126456051843126) (lf 101167016476820) (lf 101167016476820)) (node (lf 6376087639) (lf 1130534357481406472) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 936849889374634032) (lf 3293463) (lf 3293463))) (node (node (lf 12416360585) (lf 9150449837458353291292) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 1080989262411497530) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 1130525563267301412) (lf 16040911015) (lf 16040911015)) (lf 3342667)) (node (node (lf 2885984291) (lf 125351036928040) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 8412670170690432434248) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 6272586614173472079880) (lf 132507192074417) (lf 132507192074417)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761481) (lf 8855464093750886432854) (lf 1761481) (lf 1761481)) (node (lf 17249018097) (lf 882806692369694746) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027202705) (lf 981870486713860124) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 1130488178797658132) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 999910180299456586) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 10469851164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 117660629778496) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117024664621465800) (lf 1130517867088445482) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391835)) (node (node (lf 55528088969251) (lf 15033172008) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040845519) (lf 1026930673317609544) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 127555697967112) (lf 958547) (lf 958547)) (lf 85765799510027))) (node (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 1026915280154820652) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909840411) (lf 1117012562409242714) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 107764890763296) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509587) (lf 8855211860285916020764) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414163272302936090) (lf 1008916274136809530) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15369789603) (lf 1130525562327777302) (lf 15369789603) (lf 15369789603)) (lf 3178801)) (node (node (lf 86322065875085) (lf 9150566931048665137180) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200178888) (lf 8265105220901695832128) (lf 126458200178888) (lf 126458200178888)) (node (lf 7315693613) (lf 138002669437008) (lf 7315693613) (lf 7315693613)) (lf 3424615)) (node (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080978823360086160) (lf 119861129461846) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859795) (lf 855777397084340236) (lf 1859795) (lf 1859795)) (lf 327691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 963864884029112364) (lf 58827831861283) (lf 58827831861283)) (node (lf 12544308438262509879364) (lf 15435907174) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 127556100718612) (lf 16577781975) (lf 16577781975))) (node (node (lf 139275) (lf 1117010364661170262) (lf 139275) (lf 139275)) (node (lf 3959840787) (lf 7822320307239519846454) (lf 3959840787) (lf 3959840787)) (node (lf 14832853205) (lf 1130488177992351752) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 127555698212902) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044239291965446) (lf 1080949679992553500) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691389105) (lf 1026938369496236090) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 138002265882656) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 14966841503) (lf 94565113888808) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 9150666030031676768320) (lf 14027399305) (lf 14027399305)) (node (lf 16108085478) (lf 138004683096174) (lf 16108085478) (lf 16108085478)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 475147) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 8855301941074556616748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 2023639) (lf 8855473099850629562452) (lf 2023639) (lf 2023639)) (node (lf 761917) (lf 101165404782618) (lf 761917) (lf 761917))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 7896161326730020814902) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195735) (lf 137998104789004) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 1044949474571059248) (lf 3244315) (lf 3244315))) (node (node (lf 101165137297544) (lf 8043681221830785957916) (lf 101165137297544) (lf 101165137297544)) (node (lf 1728707) (lf 131948912394298) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 1130500274633703462) (lf 136904835916005) (lf 136904835916005)) (lf 3260753)) (node (node (lf 6644097059) (lf 12885426216) (lf 6644097059) (lf 6644097059)) (node (lf 6375989323) (lf 8043744296414825070664) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 936823494652723208) (lf 132507057856689) (lf 132507057856689)) (lf 3539325))) (node (node (node (lf 73735) (lf 981890277923356683) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 8855392013067104190508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843413) (lf 1117010363385987158) (lf 1843413) (lf 1843413)) (node (lf 17248952513) (lf 909831588668850202) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812127763) (lf 1080949679992406044) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 900825483422728250) (lf 12953526455) (lf 12953526455)) (node (lf 15101321425) (lf 1130514567077117972) (lf 15101321425) (lf 15101321425)) (node (lf 3408169) (lf 1071978769453793374) (lf 3408169) (lf 3408169))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 126456722931776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 101166881873968) (lf 61030076604459) (lf 61030076604459)) (lf 3342687)) (node (node (lf 125905692565667) (lf 16643981352) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192777) (lf 8855473093253559795784) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 828743704692031500) (lf 974899) (lf 974899)) (lf 954848888546885643))) (node (node (node (lf 1269899) (lf 868359) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 9150666019036560490540) (lf 62126769446953) (lf 62126769446953)) (node (lf 12765570287405265141786) (lf 9150612004428334268512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 828753601907441700) (lf 3514795) (lf 3514795))) (node (node (lf 1220755) (lf 7379517370382741323804) (lf 1220755) (lf 1220755)) (node (lf 4094124077) (lf 1117002666804314170) (lf 4094124077) (lf 4094124077)) (node (lf 59930162520133) (lf 1130493676758532122) (lf 59930162520133) (lf 59930162520133)) (lf 3359031)) (node (node (lf 120956816408724) (lf 8855446047466539712540) (lf 120956816408724) (lf 120956816408724)) (node (lf 180324806459400) (lf 8855401031261475225664) (lf 180324806459400) (lf 180324806459400)) (node (lf 1957999) (lf 138001864179780) (lf 1957999) (lf 1957999)) (lf 3441003)) (node (node (lf 88859811120685952352403462) (lf 125351439925288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 131955757547606) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 909828289194442764) (lf 991349) (lf 991349)) (lf 126453166161960)))) (node (node (node (node (lf 1597573) (lf 12214255627) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1035922479140782124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916741) (lf 136355548954736) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 999881586956828694) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 119853881704459) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 900819988146356278) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 1130496974085505032) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 104465954062378) (lf 3178773) (lf 3178773))) (node (node (lf 118209782145171) (lf 7822284264148849655836) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922736) (lf 1026940568519524410) (lf 140750441922736) (lf 140750441922736)) (node (lf 128108608643239) (lf 138004682096672) (lf 128108608643239) (lf 128108608643239)) (lf 3293509)) (node (node (lf 35736342732817) (lf 954863182198259752) (lf 35736342732817) (lf 35736342732817)) (node (lf 12175256455500754599946) (lf 123158724870216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 123154631229498) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 900814490588217388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101255893) (lf 9150666041026793046100) (lf 15101255893) (lf 15101255893)) (node (lf 2056413) (lf 7674593216869081333786) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 131948912394251) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 792710508083281932) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 122058542874718) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 8855337961075482624028) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 1130517866820010022) (lf 136904835915977) (lf 136904835915977)) (lf 3391829)) (node (node (lf 12013838499) (lf 1026926274868150312) (lf 12013838499) (lf 12013838499)) (node (lf 1712335) (lf 8412697192288196706376) (lf 1712335) (lf 1712335)) (node (lf 132506789224625) (lf 828753600028393480) (lf 132506789224625) (lf 132506789224625)) (lf 3441023))) (node (node (node (lf 9740061023700435124228) (lf 105560230330379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 1843401) (lf 1008926170412744794) (lf 1843401) (lf 1843401)) (node (lf 3187075) (lf 792724797103849504) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 7084324429206577840156) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 981890277923356730) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564942032) (lf 1130493676490096662) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 999913479236993104) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521691) (lf 8855392004271011168284) (lf 51129505521691) (lf 51129505521691)) (node (lf 13893181635) (lf 7896161332227578953792) (lf 13893181635) (lf 13893181635)) (node (lf 13355929156955920744490) (lf 1130514568956166192) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3514795)) (node (node (lf 125905692565637) (lf 1117009263874179112) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553901350691461298454544) (lf 9150666034429723279432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13651122103079349665842) (lf 855768600991186956) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026906486276390940))) (node (node (node (lf 80999653353768227677749252) (lf 16107044875) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 954863182198292534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9224371956933029675162) (lf 1080987063388291168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529))) (node (node (lf 1286293) (lf 8412535038512355262492) (lf 1286293) (lf 1286293)) (node (lf 4094009373) (lf 15033172026) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076771388835266596) (lf 138001058578458) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 8486484164185122619456) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 138003609010270) (lf 7584211047) (lf 7584211047)) (lf 3285391)) (node (node (lf 126456052375714) (lf 819749694074175532) (lf 126456052375714) (lf 126456052375714)) (node (lf 102157552558725185994768402) (lf 126458467762266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 991351) (lf 1044942875085275148) (lf 991351) (lf 991351)) (lf 136348770959400))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 819749697295401004) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 855768601528057876) (lf 974935) (lf 974935))) (node (node (lf 95118293082253) (lf 116555346771979) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 1116992771199549494) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510321755) (lf 1117019159479009382) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 10469457948) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550622) (lf 16643981370) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474179749) (lf 1130534358689366042) (lf 128108474179749) (lf 128108474179749)) (lf 3522875)) (node (node (lf 6375596059) (lf 9150666010240467468316) (lf 6375596059) (lf 6375596059)) (node (lf 15638012041) (lf 8486511185782886891584) (lf 15638012041) (lf 15638012041)) (node (lf 61030076833871) (lf 1130525565817438282) (lf 61030076833871) (lf 61030076833871)) (lf 3441009))) (node (node (node (lf 1597587) (lf 1008906378532012043) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 52232641470487) (lf 8486484175180238897236) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956299961) (lf 8781397859094644441110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695883) (lf 1026943867054456843) (lf 1695883) (lf 1695883)) (node (lf 12416491669) (lf 119858981978166) (lf 12416491669) (lf 12416491669)) (node (lf 6510338135) (lf 1130517864806744072) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 1044957170749915178) (lf 3211543) (lf 3211543))) (node (node (lf 12416376969) (lf 8486367050803601473564) (lf 12416376969) (lf 12416376969)) (node (lf 5570650179) (lf 123152416636986) (lf 5570650179) (lf 5570650179)) (node (lf 16040911075) (lf 138001058660388) (lf 16040911075) (lf 16040911075)) (lf 3195211)) (node (node (lf 10625756967207516225552) (lf 116553870164008) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119860593516682) (lf 136352864600136) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657386792527724592) (lf 6124994647185017716744) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 136348770959418) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 125355869110316) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711950551) (lf 8855446079352376918102) (lf 16711950551) (lf 16711950551)) (node (lf 210014640652382) (lf 1044928582373425178) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14026940557) (lf 85765799608348) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690051105) (lf 1130525561656688652) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 127556503666756) (lf 3326241) (lf 3326241))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681115941660810297348) (lf 8855337980866691924032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465828) (lf 138001058709546) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424599)) (node (node (lf 12013887651) (lf 109958276907048) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 1008916274808094792) (lf 16040714443) (lf 16040714443)) (node (lf 9445818464106941382832) (lf 828759097586614280) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 774704900767711243))) (node (node (node (lf 109960827576452) (lf 963880277192015879) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941189365801) (lf 1008900881645305900) (lf 26941189365801) (lf 26941189365801)) (node (lf 52233044189211) (lf 1035947768177016922) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 107764488110112) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 954873077803057210) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 138001461198870) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 1044957172897398858) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521677) (lf 9150548916650155622428) (lf 51129505521677) (lf 51129505521677)) (node (lf 117661570236610) (lf 954868681233039424) (lf 117661570236610) (lf 117661570236610)) (node (lf 7315742765) (lf 16845881528) (lf 7315742765) (lf 7315742765)) (lf 3506533)) (node (node (lf 30239724216359) (lf 1008926169741606952) (lf 30239724216359) (lf 30239724216359)) (node (lf 132506252353681) (lf 14227947604) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 7231871351402665394188) (lf 2056419) (lf 2056419)) (lf 94560953106439)))) (node (node (node (node (lf 286739) (lf 1008900880973791243) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 900814488306401324) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 15301689444) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 936849887495585812) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 1035945571368353878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131954281685136) (lf 864791191127326774) (lf 131954281685136) (lf 131954281685136)) (node (lf 6510321693) (lf 16845881461) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 1026906483658801180) (lf 47832446984211) (lf 47832446984211)) (node (lf 175926223011888) (lf 1080980466318344250) (lf 175926223011888) (lf 175926223011888)) (node (lf 1044961022799544484) (lf 138000520839200) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440961)) (node (node (lf 14966579355) (lf 981879282806915112) (lf 14966579355) (lf 14966579355)) (node (lf 13490495625) (lf 1035933474525855808) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 1130534362313244752) (lf 7449927727) (lf 7449927727)) (lf 3391859))) (node (node (node (lf 872488965) (lf 1080963973643681803) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 8265006130714777223212) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761491) (lf 1008922871877861460) (lf 1761491) (lf 1761491)) (node (lf 2056411) (lf 127556100734998) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 1117015860944044043) (lf 1140957193) (lf 1140957193)) (node (lf 11946721428) (lf 12214681654) (lf 11946721428) (lf 11946721428)) (node (lf 6376087631) (lf 1130484879725854732) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 999900284157935664) (lf 3326231) (lf 3326231))) (node (node (lf 1220745) (lf 109961632350236) (lf 1220745) (lf 1220745)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 138004279885860) (lf 16577781927) (lf 16577781927)) (lf 3178833)) (node (node (lf 3422855203) (lf 7114014760) (lf 3422855203) (lf 3422855203)) (node (lf 5436465227) (lf 954873079279550536) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 738665108095631368) (lf 141303419363505) (lf 141303419363505)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 954868679756480523) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 136350985551916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 2040023) (lf 9150611998930776129622) (lf 2040023) (lf 2040023)) (node (lf 17249018081) (lf 909828290133966874) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1080963973644107830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600452128) (lf 137998641659924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 127556906319946) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615114) (lf 131951865233436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907571875973) (lf 119859653066816) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621449416) (lf 1130525563669954602) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490139)) (node (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 8855464086054305038408) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 1071957875511640072) (lf 958515) (lf 958515)) (lf 864776894657298443))) (node (node (node (lf 352267) (lf 15033524320) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 1035922479409578028) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955625000986) (lf 9150666044325327929434) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 111063425695776) (lf 3350935) (lf 3350935))) (node (node (lf 46731190509573) (lf 9150359765465805717532) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584825526706189451290) (lf 1026930672914726970) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504007363) (lf 138004279771158) (lf 15504007363) (lf 15504007363)) (lf 3244337)) (node (node (lf 121506572230797) (lf 8412724189696705167388) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 8412679173491640680512) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 138003608961118) (lf 16175177957) (lf 16175177957)) (lf 3457383)) (node (node (lf 88859811084653856798556166) (lf 1035951066443415592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8855446076609906933904) (lf 123159664394326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763)) (lf 116553870016523)))) (node (node (node (node (lf 1138821) (lf 864791188308672523) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 981879282807029804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308438262509879316) (lf 136354877866086) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 6125012669280108625942) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 1008926169741606923) (lf 385035) (lf 385035)) (node (lf 1499315) (lf 7896107283534492270646) (lf 1499315) (lf 1499315)) (node (lf 14832853149) (lf 137997836353544) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 1116978477548388380) (lf 12282159251) (lf 12282159251)) (node (lf 106115624272048) (lf 117654858416186) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 138002668584992) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 1080958476085461032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035209) (lf 116561655005256) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957436235982) (lf 5534653800828964536328) (lf 131957436235982) (lf 131957436235982)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1138746) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 9150449846254446313516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761431) (lf 9150621005030519259220) (lf 1761431) (lf 1761431)) (node (lf 1711431637323710524) (lf 104463939665946) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 1396180759362289702) (lf 8043735279319965663286) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1008928926708973774) (lf 1130493675819008012) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 107764891713604) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 136347495776314) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 138001058676774) (lf 128108608659657) (lf 128108608659657)) (lf 3342673)) (node (node (lf 3422904355) (lf 954868679756480552) (lf 3422904355) (lf 3422904355)) (node (lf 7449731147) (lf 963880278534307912) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 1071931485487104008) (lf 132507057660081) (lf 132507057660081)) (lf 3359103))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 9150539918246993887276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745097) (lf 9150666042126304673878) (lf 1745097) (lf 1745097)) (node (lf 17248821441) (lf 1044942876024799258) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570224147) (lf 1116978477548240924) (lf 5570224147) (lf 5570224147)) (node (lf 1515703) (lf 12885426234) (lf 1515703) (lf 1515703)) (node (lf 17248821471) (lf 1130525562193559572) (lf 17248821471) (lf 17248821471)) (node (lf 3457321) (lf 130857454469230) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 8265096193911231774748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 12885770304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164705535475786) (lf 138001058758704) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3408225)) (node (node (lf 15369281699) (lf 981901273039798312) (lf 15369281699) (lf 15369281699)) (node (lf 12396644407632502259728) (lf 9150620998433449492552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 855765302456254476) (lf 811091) (lf 811091)) (lf 963856087935844363))) (node (node (node (lf 1400971) (lf 868363) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 864791188308705334) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066907) (lf 1035951066711900256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 855775199671664676) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 14227767354) (lf 4094124061) (lf 4094124061)) (node (lf 13134604257418382426180) (lf 1130494776270176282) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408183)) (node (node (lf 120956816408716) (lf 8486529180390187106332) (lf 120956816408716) (lf 120956816408716)) (node (lf 14027399365) (lf 9150548936441364922432) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 111063426048074) (lf 62129856929895) (lf 62129856929895)) (lf 3457387)) (node (node (lf 127005875298467) (lf 131948912394280) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933443) (lf 136353804124246) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 936849886958714892) (lf 958565) (lf 958565)) (lf 9329000488)))) (node (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 94565114003500) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295802005) (lf 8043744303011894837332) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161204) (lf 6272640665065582018582) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187979) (lf 119856096428122) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 8855337975369133785142) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329564) (lf 1130500272620437512) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195157) (lf 936849888971980842) (lf 3195157) (lf 3195157))) (node (node (lf 963870386419851410) (lf 7896071240443822080028) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 140750441873584) (lf 119853881704506) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040927463) (lf 1130494776941264932) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 53328528777233) (lf 1026920777309929512) (lf 53328528777233) (lf 53328528777233)) (node (lf 12175328513094792527882) (lf 125357748158536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946257) (lf 828739306377019400) (lf 62129856946257) (lf 62129856946257)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 125351036928011) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430150857) (lf 8412697199984778100822) (lf 14430150857) (lf 14430150857)) (node (lf 2105581) (lf 828755800259641370) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 136348770959466) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 8486466144289054965814) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926440472734) (lf 1130500272888872972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 15570813112) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 9150485866255372320796) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021443) (lf 7896107289032050409536) (lf 55531042021443) (lf 55531042021443)) (node (lf 136905372803301) (lf 1130525563401519142) (lf 136905372803301) (lf 136905372803301)) (lf 3424597)) (node (node (lf 15235063971) (lf 105560230330408) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 981894677043822664) (lf 14966989007) (lf 14966989007)) (node (lf 9445818464107210014928) (lf 855775197792616456) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 1080969471201902603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 981879283881033772) (lf 3154468903) (lf 3154468903)) (node (lf 2040033) (lf 8855446081551400173658) (lf 2040033) (lf 2040033)) (node (lf 3195139) (lf 101166210138144) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 105560230330426) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 127558248546398) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503794371) (lf 8043735284817523802176) (lf 15503794371) (lf 15503794371)) (node (lf 13355938164155175485482) (lf 1130517867491098672) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375461)) (node (node (lf 15369281669) (lf 1008923970718318632) (lf 15369281669) (lf 15369281669)) (node (lf 132505178595529) (lf 119860995244116) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439)) (lf 85769020735499))) (node (node (node (lf 9887580933094851559428) (lf 16107266160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91882494649641645491159056) (lf 963870381587251254) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9224371956933029609626) (lf 1117015860944126048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 127555698196516) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 8855256896282189807644) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 15301640250) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382180388) (lf 138001461231642) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391803)) (node (node (lf 2214846491) (lf 1035913683316555804) (lf 2214846491) (lf 2214846491)) (node (lf 1712329) (lf 981890278997311552) (lf 1712329) (lf 1712329)) (node (lf 62129856897103) (lf 16846225598) (lf 62129856897103) (lf 62129856897103)) (lf 3309935)) (node (node (lf 15436529831) (lf 7084369473998944649260) (lf 15436529831) (lf 15436529831)) (node (lf 14430150867) (lf 14630600794) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7674755338759085572108) (lf 8121147495) (lf 8121147495)) (lf 819749693805658123))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 8855256905078282829868) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430134467) (lf 15033253984) (lf 14430134467) (lf 14430134467)) (node (lf 974903) (lf 101165002129428) (lf 974903) (lf 974903))) (node (node (lf 95118293049477) (lf 1080980466318344203) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 7379562420672666271798) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869909) (lf 9150666050922397696102) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 855780697364103206) (lf 3195149) (lf 3195149))) (node (node (lf 14295474325) (lf 954848888547131420) (lf 14295474325) (lf 14295474325)) (node (lf 12819284126) (lf 981901273039798330) (lf 12819284126) (lf 12819284126)) (node (lf 130307497435301) (lf 137999715434528) (lf 130307497435301) (lf 130307497435301)) (lf 3350935)) (node (node (lf 6375596055) (lf 94561892663336) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 1008911876761583680) (lf 14027399365) (lf 14027399365)) (node (lf 7449960527) (lf 138004280197194) (lf 7449960527) (lf 7449960527)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1026920777309929483) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1540295950055694418) (lf 981901274113589332) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 16712130793) (lf 882806692101259286) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695903) (lf 1035951068926492768) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 123157516910646) (lf 12349489316) (lf 12349489316)) (node (lf 6510338127) (lf 1130525561388253192) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 104465954111536) (lf 3227927) (lf 3227927))) (node (node (lf 1237129) (lf 864776897476165660) (lf 1237129) (lf 1237129)) (node (lf 6644392003) (lf 1117015860944044090) (lf 6644392003) (lf 6644392003)) (node (lf 15504007335) (lf 138001461313572) (lf 15504007335) (lf 15504007335)) (lf 3244363)) (node (node (lf 1335331) (lf 119852807700520) (lf 1335331) (lf 1335331)) (node (lf 119860392116362) (lf 8043735289215570313288) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192107185) (lf 693629111553441800) (lf 132507192107185) (lf 132507192107185)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 900825483422728199) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843415) (lf 9150593984532266614870) (lf 1843415) (lf 1843415)) (node (lf 25636552814) (lf 8781415875692177211418) (lf 25636552814) (lf 25636552814))) (node (node (lf 11879456905) (lf 864776894657396764) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322663) (lf 9150593966940080570422) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 1071964475802632260) (lf 3195173) (lf 3195173))) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 9150485886046581620800) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080992019110461640) (lf 138001461362730) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135)) (node (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 9445818463007429755056) (lf 104465953783816) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 774704907143184412))) (node (node (node (lf 1138699) (lf 14228217940) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 8855446056262632734764) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133398278171) (lf 8855473103149164445786) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 111063023042592) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 1414163272303001642) (lf 963880277192015930) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15504023779) (lf 1130514567211335702) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 1071984269562069086) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280076) (lf 8412697168098940895260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 126457663258818) (lf 8855392024062220468288) (lf 126457663258818) (lf 126457663258818)) (node (lf 7584194661) (lf 138002266783818) (lf 7584194661) (lf 7584194661)) (lf 3539301)) (node (node (lf 56628540153895) (lf 119853881704488) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069898670280) (lf 131955623329876) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056403) (lf 7674593209172499939340) (lf 2056403) (lf 2056403)) (lf 94560953106443)))) (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 58827026571307) (lf 11543199788) (lf 58827026571307) (lf 58827026571307)) (node (lf 1744981) (lf 131956697071716) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 882809990501924884) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907479523466) (lf 117654858416139) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 1130480481410842632) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 936849888703545382) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 1035913683047759900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223011872) (lf 1117009263874179130) (lf 175926223011872) (lf 175926223011872)) (node (lf 1062975421309026468) (lf 16845832224) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473729)) (node (node (lf 12819095703) (lf 1008900880973791272) (lf 12819095703) (lf 12819095703)) (node (lf 128106595131529) (lf 1080969471202246720) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 138004280361054) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424627))) (node (node (node (lf 1409359877) (lf 1080963975456096310) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827031) (lf 8855446078252865290324) (lf 1827031) (lf 1827031)) (node (lf 893021) (lf 747682203089240090) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 1117015862219309152) (lf 2214731789) (lf 2214731789)) (node (lf 12349374612) (lf 131953610063926) (lf 12349374612) (lf 12349374612)) (node (lf 6376087583) (lf 1130485979237498892) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 127555698294832) (lf 3162395) (lf 3162395))) (node (node (lf 1515669) (lf 7822320292945868685340) (lf 1515669) (lf 1515669)) (node (lf 15235326147) (lf 126450951569466) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1130534359360454692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 2886000675) (lf 131948912001064) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 8855392028460266979400) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 747672307484590088) (lf 132507191877809) (lf 132507191877809)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 954868683447631936) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 8043735273822407524396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101239497) (lf 9150621006130030886998) (lf 15101239497) (lf 15101239497)) (node (lf 17249018049) (lf 936849887898239002) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 1026906483658653724) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1116992771199942710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323032608) (lf 1130494775867523092) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260711) (lf 127557308973136) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 136349911810076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182341) (lf 123158187999296) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084331) (lf 138004279935018) (lf 61030211084331) (lf 61030211084331)) (lf 3539291)) (node (node (lf 10773096719422698307588) (lf 868392) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 62127843434569) (lf 9150611991234194735176) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 127556100620296) (lf 974947) (lf 974947)) (lf 864776899690758172))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 8855473077860397006892) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955624935450) (lf 1026943867457142880) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 15570812960) (lf 3449251) (lf 3449251))) (node (node (lf 1243008891726479364) (lf 819740897981153308) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414162721943142426) (lf 109958276907066) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (lf 3260721)) (node (node (lf 121506572181645) (lf 8486511165991677591580) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 8486466149786613104704) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 16846225592) (lf 16175177901) (lf 16175177901)) (lf 3359083)) (node (node (lf 88859811120682653817520134) (lf 123152416636968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080987069898621072) (lf 125358687682646) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1728691) (lf 104465953816588) (lf 1728691) (lf 1728691)) (lf 123151745089547)))) (node (node (node (node (lf 1204357) (lf 900819985864507399) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1008900880973905964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726246480931749908) (lf 16107044970) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 828747003898052630) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 1008926172627337306) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 8043681236124437119030) (lf 1466531) (lf 1466531)) (node (lf 15101305045) (lf 1130493675550572552) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 127556100866086) (lf 3293455) (lf 3293455))) (node (node (lf 12282224791) (lf 7379562406379015110684) (lf 12282224791) (lf 12282224791)) (node (lf 1153027620231119024) (lf 1080981565829988410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1612353544697692198) (lf 138003608223776) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3195205)) (node (node (lf 53328528793629) (lf 1116987273641295912) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 16108085454) (lf 5682227753418909384712) (lf 16108085454) (lf 16108085454)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 119852807700491) (lf 2483134469) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 109962706092076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134423) (lf 1080980466318524500) (lf 14430134423) (lf 14430134423)) (node (lf 2105595) (lf 828753601236353050) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 126453166194790) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759362289686) (lf 8412670160794827784246) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8265145767599913156766) (lf 1130494775330652172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375389) (lf 111063426596938) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 8412616103305648078876) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 1117024657037197370) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 138001461329958) (lf 136905372803303) (lf 136905372803303)) (lf 3342675)) (node (node (lf 11208532131) (lf 963875879145439272) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 9150548940839411433544) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314385) (lf 828752500516749320) (lf 141303419314385) (lf 141303419314385)) (lf 3383707))) (node (node (node (lf 319495) (lf 1026926274868150279) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 8855401020266358947884) (lf 3288719403) (lf 3288719403)) (node (lf 2040021) (lf 8412724223781565628506) (lf 2040021) (lf 2040021)) (node (lf 1157561459784024256) (lf 747687700647411744) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5570256915) (lf 6715389547731715719196) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 954868679756480570) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 1130488178931875862) (lf 15101305041) (lf 15101305041)) (node (lf 3162411) (lf 999906882167226436) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475754) (lf 104465416757296) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3440993)) (node (node (lf 11611185285) (lf 1026937269984591912) (lf 11611185285) (lf 11611185285)) (node (lf 12396716465226540187664) (lf 1080973869248757832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059)) (lf 981870486713761803))) (node (node (node (lf 1663115) (lf 1138794) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 900819985864540214) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245001371) (lf 8855473106447699329120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 828759099465662500) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 14362001466) (lf 4362575917) (lf 4362575917)) (node (lf 13134604257418382426148) (lf 1130496975293464602) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 1026906484061798428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646789) (lf 8265123235300205346880) (lf 1646789) (lf 1646789)) (node (lf 7584211051) (lf 138002266832970) (lf 7584211051) (lf 7584211051)) (lf 3506539)) (node (node (lf 12215181474) (lf 136347495776296) (lf 12215181474) (lf 12215181474)) (node (lf 6107619411) (lf 123159932829786) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 127555697999884) (lf 958549) (lf 958549)) (lf 131950724382760)))) (node (node (node (node (lf 1335435) (lf 963870381587218443) (lf 1335435) (lf 1335435)) (node (lf 11544125578) (lf 1080958476085575724) (lf 11544125578) (lf 11544125578)) (node (lf 121510330671253) (lf 963886875604074580) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161204) (lf 828753600967917590) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 1080983764853276683) (lf 1302673) (lf 1302673)) (node (lf 12416606373) (lf 9150485880549023481910) (lf 12416606373) (lf 12416606373)) (node (lf 1826911) (lf 138001058430984) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 999900283755282474) (lf 3227925) (lf 3227925))) (node (node (lf 10134659209) (lf 8043645193033766928412) (lf 10134659209) (lf 10134659209)) (node (lf 1597507) (lf 1080983764853276730) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1130496975964553252) (lf 131407277777063) (lf 131407277777063)) (lf 3408201)) (node (node (lf 53330676293661) (lf 1080963973643681832) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175328519692063694858) (lf 126457259802696) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856716849) (lf 7674476113383164837896) (lf 62129856716849) (lf 62129856716849)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 7114014731) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711868629) (lf 8855419057754612645974) (lf 16711868629) (lf 16711868629)) (node (lf 2105565) (lf 855777398023864346) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 1117024657037197323) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 1004422578034032798) (lf 138001058463756) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211553) (lf 130854635896942) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 116558702215196) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 8043681241621995257920) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388489) (lf 138004279902246) (lf 132506789388489) (lf 132506789388489)) (lf 3473749)) (node (node (lf 11476983971) (lf 1080969471201902632) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 8855419050058031251528) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107210014896) (lf 7453232278088559411208) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 1116998268757737483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 8855419034664868462636) (lf 7449468971) (lf 7449468971)) (node (lf 2040009) (lf 9150593986731289870426) (lf 2040009) (lf 2040009)) (node (lf 3219847) (lf 882796790993436704) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 1080969471201902650) (lf 1581241) (lf 1581241)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 1044949475913236548) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025429) (lf 8265105201110486532124) (lf 33537051025429) (lf 33537051025429)) (node (lf 15503843529) (lf 8265096213702441074752) (lf 15503843529) (lf 15503843529)) (node (lf 1941613) (lf 1130525564072607792) (lf 1941613) (lf 1941613)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 1026938369496236072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 132506252353743) (lf 123159530176596) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023651) (lf 101164465258508) (lf 2023651) (lf 2023651)) (lf 1080949679992307723))) (node (node (node (lf 9887652990688889487364) (lf 16643981323) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 981884780365168694) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224362949183415074970) (lf 1117018059967381604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 882809991575666724) (lf 3260681) (lf 3260681))) (node (node (lf 1220741) (lf 9150404801462079504412) (lf 1220741) (lf 1220741)) (node (lf 105565935550622) (lf 15435874362) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474425541) (lf 1130514567479771162) (lf 128108474425541) (lf 128108474425541)) (lf 3440955)) (node (node (lf 2214846487) (lf 8855473069064303984668) (lf 2214846487) (lf 2214846487)) (node (lf 15638077641) (lf 8855419045659984740416) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 138004682752110) (lf 7584211023) (lf 7584211023)) (lf 3342703)) (node (node (lf 26940786663461) (lf 7379517379178834346028) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 131956025983066) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 8781559983183671934988) (lf 8121147479) (lf 8121147479)) (lf 94561892663307))))))
set_option maxRecDepth 524288 in
private def p27928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c8048cdd200e05fc6844fc780ce01ac0368cf51a62062c7e3500981763422803c66919ba01547c5900504b6026c34786930cb6198c35e86a71a123ffc02a862d021e0444158842306020c240d284c1096a129469e50058c5a0ed4801cf2b1a713ffe06680d31ffd40063db86fa9fff360467a4ffd814e0c1a7fdc62d1ff301dc1d24ff7817602dc64a4ff582fe060c6784ff3805e016a7f8c7a50d0d3dd67ba82789e03176c31a8f010f153fbe3248fed8c6a3c043da4feb9dea1d727f1cfd11b153e2627b85db1f121d727efc049011107c60378fe300ae063c7e88d4d030a3f7c04d8f770d260c2433183010d9a0ac40f84fe38176342a7efc18f1fa23534235818500de015c65a82250cbe026c05580b70162326c65c8fdf1fc5197e03780570d221a4c32f86630e4a1b340f6801107353fa60368057035e3f6c10b86cb0f4a1b627f3c0571fb53f461e38fd09e5334e46518fdb016e3ca27f2c68f0f461a127f1c071007e02227f0c577165d3f7e31d811f02e53f661dc8fd88cdb026c33686989fbb1a4c04d4fdb835e07b27ecc0711faf18b41d24fd58c6e17a42ee82cf063a0c027e8c62d1f793f1e7ad8fc38046088a7dec439097d3de631683b51e56356a65ac0731ef119a63348fa91f0e3e2c65a8d451f1619a465a863700da3ef418e830106060ac4162817b0326062c7e3466781a6199a4d7c9f5042226ba7e0c05b000a043a1cac043072909ee13d809a9f7b3e2c3348d55196b3ea47c3863b0c5a0af418381f70146029c0bd81930316009c0d381b702ea0ea47de8cb51a1a33e465e8d231a86357c6ad815708d608bc4714cb580aa3f347e08fd11f86089c1158cb49fa3096c6898cc319fe361405d8157076e3dfa7e0c63b02ea18b465c8d1f19ee342c6a48d4d0462055c23588e29f7b063c0518f871f82337a334cfbd036e3f147c586370cd205ec0c9818f03160c7418082b11fa1199e333809a9fa71e4c3534fd180e23eec7e68fc71aa926fe4de8577137d3f1e12d8ce31a1e33ec02a80d30176043c7e386f18d4e1e4c34946678cce1a52334c6371ebd09ee34b827b0cd21bc27e7c55319cd3f36035806d19ed3f2e67c818319c13f2667b818319bd3efe3d186a29f7b3ef42f48fbf03ed3dfe02a8f7e9ee3016c04d8f710cf13f1e6718d6d00aa0edc04d4fc5857a07da7e1c25f00da18b41da855314ba085c36c865f0d22026c05d8cf108d6345a7e0c0231b02009c31680a70326063c1d48ce119b6335c6738ceb044e154c2358a5c9f7b17a47de8fbf857a0a9a4c8c9930b0626427dec0190c7201c47dd824f1ed202327ddc1bf04453ee61ba83549f6f0c240d04fb586263ece15e83008ccf199c354810e9f63096402b809b1eee1a4c184866306021b3415881ea9f5f0c2415883009f5b060c0874f2784ee3c9c0f54fab81a611ac0a14fa98c72094412a8fa780ea06e41114fa58f4a1a427d1c6bd0345363606980551b193d8631b8f609f43068404d8f9f9ee21af27cec62d1f3701cc0a64f99813e0a1a7cbc65b0cf2016a7bfc0d30136363634786910d26196c32f86630d7a1ac435381a3028612840884d8183163d6a1e7c20301763dfc02b81a10d7a1b04361865b0cc6199c34786c90cfa1bbc04d81ed00c2016c13e8513079e00cc6c68f071b013e5602b8203021e07ac354877b0d9d3e4e087805b1f231a8c3d186789f1f0b7c1804f8d8d7e1e9434e4f8b9f160b7c6b84f8b86020b546b84f898f6e1e2a7c3c075043d3e1633486d08ee31eac3b84f838da2026c33486969ef318b47bc4f818d12198c34f80ee9eff05ec316817d02fe34146778f7d80e63de27bdc1af03d53de606f81509eef09dc7bac09b1ee71bac7b8c7a30d1d3dbe02380889edb18b41d98f6b9e5636227b4c09f060d3d9e0db81f69ecb0b5c3154f63836e07e23c3c7bd0b4619c633887869ec3031c7afc31d06053d762fd8ef78c8e3bdc30e4389808a0e227adc62d1eb301cc0a846f9814e0c0a33ac6750df1070e0e081c30be119ce339879e9eaf1c241874f5582320b3a7a9c5fb0c913ce679c86fa9ea318242134f4f852a0aa27a6cf19005119de33b87089e9706e402481de9e93181c3244f47861e0adc7a2c7090de71edc3794f4385c60aa27a0c0fd02e53cfe16f810105511e3e3c785da8e7b1e6c39e4f3d855201340ef4f3b8e9a1d6c38147498f6e1d2279cc7b70f2919be33786f7056d1d0e3db87429e6f0a140544f358c8a16843da87b70f013cce26483ef8f321e6c3ab43e787ce02841f74f318c0e0ad2797c5f707e2104a796c017004a0d4a10ec07503720872795c07707820cc41d44f2984f23c9e36487a30dd53c961b3861306c93c8e3bd86a89e430d9c78fc5190a4217c278ec0a500513c6e31a87610f361eb278cc1bb037a17c278bc3c106c93c561e580a89e270eb41ec4f11865a0cbc15185f0872b0e540324f0f818e0192786c38f00c93c2e3d1872c9e13328c2358ca69e0f0eec1ba84b986520d9a25ac4b9014e12d21c4c0c907120192782c635061a1ea43d5870a9e0707740ea80289e031edc3d34eff8be6187c27b8efd8f2e1d7e3d5875e9df717bc2f0818903160b3277cc48508d93bde3ca8ef58f6e1ed2779c5f31de318043104eef8802100c0144eed8ad209c42d24eeb85220bc4173461d8be61872774c3d31815) (q (ReplayFast.packedGroup 6 0x3edc82cc2a506311a1e0568d93206e062c0bd80a700a601ec82c86890d0e0db43c987a50d4e1a44089809b0846097c6bf852b06d5424e0c6818b1af5424605383b5211e36426c9c0950316364c69b50038c5a400a7b6c3b71eda423e2958598a11b154c3da8d1aa05b18b47958d289b27364c158818b014e028c31681f7004e40b26c9d061056204d40da8d930aa6422e0fe85231a9d364e15881fd0a56148c6c95089840a34b2843cf9319d9421626383da9f830c241464f93814e147c2cc4095831632d404a8ce48d5702d47fb8d0c812b1aac0c5809504063562685c0530d021d4436881eb001a001c7c946ab9a160252340c0530d021aac7e0507b876e3db2685c135036a062c1008d0b1a4e41ec6be4d199a3216ac68d50779e56344a685c201061241da683cd0b047e341a83fc09f016a02b405c8d071a3232cc68a82470b760a2a83bd07f026a06d40c6818b02f6029c05180530c5a344469380b5047e351c839877b0d521b0c08781a1019a41da83fc135036a06340c5817b014e014c31680951a2235ec101820103ca02d46ac8d271afa08fc6a3806d20f60c2483f85971afe420e2a990819e5635da83fc5ab0b7635fc6bc83b720fb131c7cfc09b1f3e069283dc23f1a8e029c04f80a30c5a0a342d58d7f0aa60e946bb5037831640da83cd069195d41d631683b31e56339a04ac18b0146014c3168f5f1a2202d402d86790cf61e8c3d2868f0d0e41d404a825904ba35646a3902120d2088c1128cc1004601ec83bc153029d41d60c58d11016a06346bd817b00a618b47958d7700de0ecc04d4fb782f6027c31c82531a0e3edc143507384ba06bc03686950d9e026c0f985130b0a16647b68d90a0e33f4c3594fa58026026c7d2865ca0df1d4436f4d239a463e9c6a142bf857e1bea11fc1b9047d41b61d48d5a8e331e4c38c506b818641a4698825f1a6e350418985ab051941a60388241043d419e2d585969fcb3f9404d50658d22026a785c09b1e160f52831c09b07b63c2e785868e8d3b00bc02980b502aa017434e80eea01b18b4806810f00e603340a7506180ea3eea82fc0c3050d41760a98157191a32fa11fc075047e088282dcff303413f160db8fc4a0b3014c056807b00ba415e7d08688a0ab034c087505383160c0a817cf5b040e1b543ce4f5b8be640ba2c8c5910c6e18e4829414d80e618ec3168287013e030c0a68f5b01b205e2188c2f704da0c42829c3bb0b794146178830ca09f18e41118252836b06d47ef805905aa32d42f485dd0266403c166504d8f721bf63d586fca097014c05a817f0342043c824cfd30d81411e3bd86dca0871cd4383868ca08333cc81fc0c3048e0a1a7efc1b505aa33ea646c0710186091c7ef4b71a07a1c32336c66d0e692cd60e482ac8c3f187c58ac6350f2e1eac3d446d58f121b52546c12106311ed62d785968ce719cc3a0462187de132a0dac1b50c411bee1898300836b18b40da8b1d1f1e32341718b35205e1e543db87b51ea612ac2518b15088e2c920dac1b516e21bec546502f8bf6187a5b8c1b50df60c046b28c8d0c0e0b8c5c88b71093e3d4c82087b496e318b45be8d7b0956128c5b88447170d408e2f490229de304946994c7d85be0a9a635c7b90e971eac3a5482986fe0faa37dc2df0c4317a48178d64836b0c241788301191a35940da829105d21bec38287b70e2a1e543e08ef105c618823ccc273061918867a4862d18d612ac2518c53088e31f20dac829139e0c241809039191a0bc481f8acf0bf6410c17482eb036a0a4c823870d0f361e64310504780aa0c34187826d04d205fc10b810f208b3f4c36d50438bf60c241808c8d0df641063db87950c3d40fe184830105c635927abc9910df61edc7ab503d8f361e6281dc697013540e667e9037996a339281accb519f540ce3a3875b0f7d1cee3d5873aa06303ec154502f8552403c67d502d875235da815c2231a8d19de18686770df540a630284a50c91409e7fd8d76a04b35dc1da8d7ea04301cc10f501d83160c1a80dc1a7044132d60c48cb4932b01cc31689949ebf01cc316802d005e3304668899581b205ac0a7499185220ba23f3c3bf0b52165a34ec69d0f4a19ea3f2cf8704c618b42f485e50bba18dc31c8f8f1ebe3e2c334825b2036261c4c689930fce1f944c885770b0e14bc4ca8f2b0b864074810901f2047403c1545021827a3fdc7ba501f99ee154c67f501d8bd23d841ca82a6a037098c7af86691f1e34d40ff82031a4a327c6b790191ec3027c7b05019808640561c280649ebf3e3c1318637202a3d7a784cf091925405e09e84af1a0140567c78263014e063c2cc852b1fa9404e12b82591a61400e1d99002a023063c15f8306a01f03646c04f6f813e028c7b74cada01e40446568155196140460b081571995403e6668cf102ba32ca803d007060d3fd67fa8cd702fa3362806c10f01a6033c665500b80ae1a54367809b0b1607ca804c21701363e9436c46d78f461b5a7c7c2d51f1d401e16983028cc718b47958d488cb7015c12d809b0d26198c366868f0cb61bac7ed8f7b05620c04184857b04f93ec603a821f044608940d38fb0a00b1e4c3664ff38d823e863c9867c999f015c1018ff2824b3e2c12d8669200a40247e39007031e32d415f8cf506023424184817d024a048464c8ccf00a605547d050078cd2) (ReplayFast.packedGroup 6 0x28c12c827704fa026c0f682250b3615f40448597198d32f604f80a3011632f2665c193016a02540bd80530406079467c8d5f1ac201ac263809b1aba3de43f38d62997f05ec05a81a102a6069436e863703de0ac418086ab063a064c04a809f0146014c65f80d302ae04442528cc51a5601240454cbf99e634042528111019e0a9466546dd8d5602d404a817b0146014c1008ccd0cf219f43d187930d461b0437681a503421b7467c825904ee0894113821f19ed1b760a9819302f6034c0aa8157022212946af8cc519aa096413b82251edd1aae0f782b1032602d404a817b014e014c37d8cfb1ada01ac06986ab1a4a00c40d48ccd0cf219f43d187930cb21a8c36080130222069418f8423098e35ac1be83648d57025467d806b016a05ec05380a300a608fc82e8d451b1a097404d83b31fae359a0f7c09502f61b743558cf919f60c4c0f746ab82f61b7405a805300d6034c82a904b0d461aa40a981570f461dec0f786790d2a1b3c66686ab062632fa666c053040200c402d4cbf997e32346924681829a02d404a817b00a61a0469b86dd19fa3564069905520961a8c0a981570f4633fc660867900ba32340188d268d03053469b8095016a05ec05380530c7618dc67e8d0b00d6034c68f815302e605d466681a1008e0c6c36087930cc219f4353811108461a0402e801306da0c7c1b24681813e028c0188d27048e02320a6c309029a0ac41808681199a347e67f809519fa034c0858195016a05ec029862d1a5a017433c87a30d46044421184b50982347a696c09f014600ac016808b1981347e04a8cfd016a05ec029805d0cfa1e4c3608d1f0345342e05181a7035e40aa67fc10b012a06541b68d0b19fe35e2685c42f1a1533fe04a8cfd01a6042c0ca80b502f6029c04f805319fe044435187a30d7a347c0d184c107d1347e04f80a31a3b05540ab8cd11982011c0454cff8c5a108c26984b4999b0254158830119fa034c0858195016a05ec029862d02a633fc0d186c10f2619f43538ccd0222108c25a8d0b09a635e2685c36d014e0dbc6b98d0386520d9267fc09505620c0408581950c5a130421784b4999b18ec04a817505620c040858195093e02d4029805d00c200c41018d931ab11a1e0d18423098212d2340c309029a0ac41808d36829b0c2405a809502f6027c029868703de33d403590550d461aa43d1877b0d0a19e434a814d01361a0468e803100b6081469f8d331a6a0a1c83582251a3e32da340c0b5013e028c029868100b600ac0168cb7191a0224699824320251a0604a8cf500d60c2405a809f04d234cc6468287196e08942c2c02d1a3d0536801814c83df02540bd80a7013e028c31686dd0b0a33e40da81ef19e608fc1468d030b5634141d2901e83df02d404a817b014e014c10081a91a161a0413087511a0a1b440f7458582f61b7466680b500a601ac82a86a30d521e8c3bd86790d2a1b3c2c28cbd0d5600b4100805a8dbb02d410182591a151616029817b20aa1aa43bd86cf0d461e8c33c8685199a02d4053858519fe342c02d8261000e00c436e81ef83de144c2cc4cff816a027c0298201050e0a341128f5f19fe098436e85ab1a9e08fc6964f5f80d6028c0d38007044632e468fc15700f533fe035817b0d9e029c0f985130b32402c36ecd51047e34ba2c2c05302f64154354877b0dba1b3c34a806b016a029c04f81af04ba026c0f98513050e1664112821720e616140c98d7e999b02d40bd809f00a6333403590550d461aa43d1877b0cf21a5436786dd19fe080c10086ab20d20a1c146903f044a347c69681af04ba16ac10b809b03e6161469746ab82f6029c69181af04ba026c0f98f790a2616646b146878612025431d81750d0e3334035863b012a05d4029817b199a415435187a30cf21aa43bd86cf19fe080410186a70f261acc06981530d56050c2358d931abe064c6ac4d93a07e34ac0c98d2699ff02d40bd80a700a6342c02d825904ba098400380311a4607bc83485130b323542666c0b5012a05ec6668d0b04b2097467c906919ed333604a820304023332355c09502f6014c31686ab0ef61aa482a89959e5633fa355c0b50cfe26543554ccda08233e24cac6cf0c7602540ba80a7014618b41d28031000e34a466682031329333605a817b014e014c68581ef04c2144c6bb85991f151aae31d809502ea014c02d820304021aac6948995a07e356a355c0a701463f5a343c09502a605ec05380a300a618b467a806b01a6415435387930d66050c34383a51a711a1e235814d9a7a064c69b40958316025469b80a720c2424c1078f6d0299083e036806f0cc50536830818b1a8e062c7af820f1b2640dc0c5817b0146014c316814d029e008c066810f0d521dec34a809b04be07e42958d7e841f016405a8ff7015a083c686414d80b20534355818b029a3edc0a990931b2640dc0bd805301361a3c34989950f461e4c34386bd0d4e08ac0898ccd1a193ede12b8d58829b054c849818b02f6029c029814d041e265404d8d1584be423c6bf49959b2640dc0bd80530d1e1a4c3d187930d7a1a9c0878113019e2654666c4a5034532ce16a82cc932b32cc4ca8ccc841f04d40da80a7016a02e468a8cb31fb24234689414d82a6418409a81b5031605ec029863b0c6e01e405681790d0e0894107822f01361a3c3d186bd029a))) (q (q (ReplayFast.packedGroup 6 0x336a66ac18f1a493316053862d211e41ec8488cc68433345c795815502ae361466a8cc50aa63dbc11282189a5b18b47b54d258c5a35ec795846b1aed347e331846b1a9934662a98d768d0f351c12f8d7e85831aac16086871a0d342e0d08faf20a9336e04a800520c23f3410a8219035634bc2a9902c824b337c6578cdb1ede06ac0924d0780a60442682c0a7013e028c31683a50116330c2358cc49a0300148308095036a407c6824ce18aa60e825c7c2b103ed2b7e7c58d7e937f131c83149af8d56345a377cfb51ad909e67d08730829b00140a68d590cd23e4c6b0414d800a418405380a30c5a18dc31c814d0b2e19a418d89af137e09e41398d7f1a8e35f43778027036e0ea41278d770aa6264a377c6ef000909e60a68005014e165c3348637063626bc4df906119e6025400290611f9a05ec0298cfd1afe15fc04d82791eed26fe053859704e209bc4df8d7e935f18dc00280a7029a165c334831b20c233844d78adf171e08446a349afa0c209b44d78d4699c3001483080a7029a165c3348cf3014e35fc67083b5204d338604a8cfd000a41847e6817b00a63dd404d8279840a1a4c6938ce10f263d9c67286a7056241520a6c00520c218dc31c814d0dba19a42df8cf304f2093c67cc1b70ddf148c0fc42c18dde35ea13cc59b000a418413c82c099ef0014376d0611a8d09e60298031040a016c33e87930dda09e41138d468583001404a82c10322349c00285e90bba06dc65981f6858306541608d2a99eb1a3c04d46dd800a029c847414d800a029c7b6849f0b36025400290611f9a05ec029814d0cd2065467986dd040a3382160c5e9036e07e40fb853105823cf2670ccf51a4d1b768308ce0829b127c04a800520c23f340bd80531f26053436e819519e633866708cf59aca0b047b34cf39f6e351a670cf751a8e089c69346dd893e00147c9814d012a41847e6817b00a633847d9830919e6095c36e809a99e700148308d4e99c300140c790610c6e0c7418082b119c2095c6a24ce1812a00148308fcd02f6014c04d86930f261a9c843905519f505360028095211235bc7b382c1057a0652002c14d031e001469b4cb79f2e1a3a36ecf7304f9161628e8d60800b338405385850b32144c0a6818f196e00140bd8053207234446858d7b00d602d46768cbd04061b72676c62d07664202670c585029a063c67082590dbb356436e8d7c99c305340c78d368b0b05340c78585199b35fc1308d368b0b05340c78d7f029a063c65b85851af5331e7958d848b0b331c0a6818f0b0a33346708d3719e633b410182011a4533ce0c78d0a99db0edc0bd805300d6026c34787a30dd6063c65e80a31a8e356410f82250af609e2670c14d031e025467e4ccd829a063c04a8ce119f916161db8cc7012a18b42c281b519ea3334795901e999b02540bd80a70146014c1119069047e009c0d38cb119e601a40168201013615f665e868f0a261e8c33c857c8b0b0edc663817b00a601ac04d868f0f4619e467085851a1233346834585876e331c0bd805300d6026c670868f0f461a140a6818f00d6028c6a3821f20d208942c28cc099c30edc663817b00a601ac04d86910f4a1c940a6818f014e028c31683a500d60edc6bb846b1997154c1cf4cc7829a063c65fc0b51a21053665b8005012a05ec051805319ae3374675806b0d0241d40a68cdf0446009c0dc8cdb040232fc6778261198e32f405b80ad20f23382663c0a70a2633b41c08366997f001404a8cd7196e33ac05180a70c5a053466f8223004e0ea4673846b19ba06e466d820120ea1a04035817b00a618ec31b85990b2e144c65f8cbd04b233842d78cd919d2136c26389e4997b3e0c0f6414d800a32dc675907519ba1a0404a8cd700d605ec053805304ba053467785990b2e144c65e81ed0da21d4434b809b197f02dc05c8ce10b5e33a265ec20319c21b74676414d800a337412e8cb719d641d404a8cd700d605ec029814d19ce11ac2a98cd9016a026c34887a50e4a0e7a65bc00503261bbe0c88ce48dbb029c83346818146069c0d7822319bd00ae31683b520ed0016002802b1a2107be2a98d46805700143558d170056025467881ef012a33c4035817b013e014c10182011a1e343468386fb06261a02355c1931a211a06158828d20fe097468c83b70ccd15f61b3836d00bd0f3e083842084ef1eac3c685da83df0014316814d1a2611ac4e4414d8c5a3caa092c225042900ae6848005829a1a04002802b024a0ac437d8d34824b00ac0a68681000a064c69e90031ffe3f1c04a8cf5016a05ec053805320aa412c35186a902ae1e8c3bd8cb70d7a1a5483481a5013634c4263825f1a761ed46a0402b8d020534002810b014e34cc7ea81250b32147469f4005832602d404a817b014e028c029862d03de1aac36e8cbd0d821b0c3c9877b0cc219f435386cd0d2a1bbc002805b040607940f18cf91abe01ac069809b00260ecc18f906c800b02d40bd80a700a6000c00281110056080c0f28d5f01360ecc7fd8d5a8057108c05a80a700a601841b6802b1a4609747ed851306d500ae0168007000600ac05a817b014e014c12c827704fa026c0f681530b3615f42cb83ce997b1aac0f780b502f6014c0d281a102a632fc35186a90f461dec33c86eb0d2a1b3c665805b0056000c003802d197a09de0bd80a7013e) (ReplayFast.packedGroup 6 0x336c2cb4cc78c5a0ebc1d68cc699ef0a0c0544009805601ac029862d014a0eac6bd81851e560f246bb8ccd15be026c34786910f461e9434287250736002467b8ccb1a8d33de834821f1982089403f4ce78c5a3cac6bb8053063e0024190805f1ae608046be8d2706f21414028835499b716ac6be4cd5800a0c0c31b90070639330e31684bf0bd217741818307062610c416746f181361bc4088465b8c6e18e42cb85990a3a171a015c02b0c5a0014661865a99a718b4002865a999304d40be8ff51a220b141834cc58e5a0f521d4c0770751330e1e3802a996f32dc2bd8b32996f3f84598497d84b6098469946ef8dde165a41dc36f07a916160298513197a080c2c246ef8b32147c2e346dd8c5a0f1c32dc42f097d065631b86390b2e166428e813f0b8d00ae3168f2b032a00ac05a8d16805700ac0ca8d911b0a0ed46bd86dd1a9a154c32d8d3d0dde19a232dc02b032a364436e8d4d00d604d410a8d5f0406196c80b89ac842b001410a83028dbb01ac002805300ea3eec69e8223060e09840d381b9056234ac10081eb0da21d4434b821901351aae050828c8d333bc469a43a587720e9233ec0770772032c05441958c5a3cac0ca457d8aee15ec7f0813b12f90e6627881de858300b403f4195805611ac6c482c11a92097c83d818500d6014c0ca809b016a344a0cac02b08d636241608d4904be061400280530d261e4c35386cd1aee0c1c18182b10732065469c42c1805611ac6c4907b030a01ac33e82c10af919f605b80ad1ab641a4661457d80a601d47dd82231a72009c0d381b904c234a404d8201006215f21ccc0531ef6080c6b383131ab50b06052802b08d6362483d818500d6014c7dd82231a7206e41308d29013608040188cb680570f24015421982fa345a015c599005614746c74215862635b20a6c09b0d1e1e8c0a64195858a415409c414d8e5a0f5a015c46b00560efc2cb85a91ff6361a015c62d07923fe41e485990b2e00ac0a6846b030a001431d86371aee06546c183030272034c10a8f3709b6344c263883a842b001418382b10c6e18e42e38d5b0a3e095c69c81af1f290536235818500d618b40a685971ff200146bb8d831a920c0c05c83af00ea3eec10f8d390502356c1018fb0829b01ac09a863b014a0eac1e28d771b06352405c8fbb044634e40dc8d2904023ec46ad90691986344c0ba8157118904fe31c8075043e088c05481b9029900ae09d813f042a00ac67580051af60c1c18182b10612412c68b402b8c5a00ac2358215027e04ec00281391aee0c1c18182b10612412c6894215842a35ec8088d6c842b11ac316802b032b35dc8088d66829b031412a402b80ee0f141d24005805602dc05a80051a1a05347da8d0e829b32fc015c005014e18b40158f2b211e340204acf2b1a8e35fc6658d76805700ac04a800520c23f340bd80a700a618b40a681930322049436e81951e56085435887a50d22409404d42158286034c67241958dba05340c9862d032a06ae7959024832b054c0ca86dd014e00140a68193024a0644015809520c23f340bd80530c5a026c34786910f461e9433c87251afe3cac6728d111aee33fc670800900b9065636e80a7000a05340c98125032241843558218829b001483081950dba029c0928f8b04be05347da8d44832b1b74002814d198a00ac04a90611f9a05ec029809b032a3ed40c78f8b012a00148308fcd02f6014c04d86910f4a1c94015862d03563cac10a800f01a633846734215835618b47958095000a41847e6817b00a6026c34987930d4e1a443d287250d1e1e8c33c802b19c6341c211821519c2359a10ac0a700a60c7c004836506da01720d5c00520c235120cac6910f4a1c943588fcd02f618b40ca8143001e351c6bf8f2b19c235da0cac09f0146054c68e8d1082831a6404d413999d611ac673402b800a029c3168195032604940158f2b211e4092092cd150dd900ae01581950322025400290611f9a05ec05380530c5a026c34887a50d621b64795908f024a04e40a0800d01a6086c7e78cee8273065401586930f261a9c34787a30d7a064c24f817b0c5a04fc1604125832633da015c1950322049436e81390056346a09cc00520c21aac04c81390276054c0a680951f9a05ec053805302aa055c1cc83b51ff6339c6698cc3191a3dbc6948225006206ac10a86db0f26198433e86a700260174683831f06da108c1b24399827634b41cc8b008d57198c1da8d50824b06540c9800520c21b74343819503221b7404a800520c23f340bd80530c5a026c34786910f461e9433c86d904323cac355813b02a606440c9814d012a00148308fcd02aa055c0928d7f1a32025400290611f9a014c10d800719fe0172092ccc9195e32340924219812a00148308fcd02f6014c04d86930f261a9c66f90550562422a0cac095000a41847e6817b00a6347c6628cd5032a1b747c5825f01361a3c34987a30f261af4353821919b633ac6858d1699b7086400290611a3e025466a81950dba3e2c12f8cc51f9a05ec316846b1e56344c7bf8ce68433025400290611f9a33140bd80531a3e33540ca86dd1f16097c04d86910f4a1b6431681530276086409d8153012a00148308fcd029a33140bd80531a3e33540ca86dd1f16097c04d86910f4a1b64316846b1e56344c0aa815719a6330c6468f6f044a)) (q (ReplayFast.packedGroup 6 0x7be34a809a836b055c4a5413f800a32840988d648133001464a80bd194900262358d6c800b026409f8005060e0af4811800883571dec3504009813204fc0028307057a002467d4151a0a6407418982ce827f04fc66a8098827f026400480050bd217741818307062640d41674099801200143168cfd00e605440128099074e35da04cc009207233f43168073000a05440668023013204fc0da806f035634dc8308d4719e6154c56f821503de014c0f8809a842b0eac84741f180a61a4c3c986a7171e043a0d5c009207206ac0f7c17f1a2106ae04c8d59001240e467e862d00e600140a880d919a204fc66786790f461a8c347825900de0334029809b02220eac1d98423097e35ea0cac19519dd04fe05a80b71a19026600481b50c5a04fc56f9083013106562a98cde827f0024002863b0c5a33f40398f9d02a203641e480a9018605e2092c3bf0f69026600480050c5a33f46a3802b80e63f0c0a84009801202d405b8d0d0056002405a8cfe805732fc004c00919aa00aa04ac21113cd00ae01580950c5a06aa04ac02b0756423c32d86dd0d3200ac04b809907560014029862d19da34dc6bd8203097e10e42118ce501a6341c35186a90f461dec33c86cf00b63f6c0198513113900ae004802b043e06540928f8b0cd2025409f858500a6016431689a713ce160c10885530aee3cac794413f801206540928669012a3e2c10f8215005601ac09a800500a618b40f7827d027e34c410189e70b06198c0f88fc90cbe026a13ec195042a087c1dd81ee824b065410a8009000a0c1c092827d0fce147c15e8d6e8a3f002410a812504fa1f9c69f427d8dde34ea092c21f0a3e095c0028195060e0ac41818309042a01ac02982031ef61b4436487510f461a5c375809b04fa06142cd81250b2d147e0028195043e085400481ef077e1f9c09f8d4e83df001418382b106060c240298d4b00ea3eec7c382231a7608940d3820304b23c9a0cac21f042a0024015806b00a618b4343819520c233cc04d86910f4a1ac436c87250a3e1bb46bc8adf1e5635dc0f7855319c2003c0088143042e054c112822b1982031404743a580ee0e92376c6ed0329147e10a81951af20efc2cc851f1af9065610a8687043e00ac03580530c5a0654666809b0d221a4c3d287930e4a1b3434c8d791a6e2b7c79582031aee3f6c6708513064222767838d728d33085400480051af2334c09f8d468d0f05f4688465b842a35e210fc0090dba3e3c6aa421580120f3410a83ab07620eb432d8d2c842b0f34004802b0c5a18dc31c88a30b8608543348f8b043e167c4f4858584061a6210fc009114608543348f8b012a01ac09a800500a634cc10f809b030a3f2c7e88d5e843f001402986910d261e943c987250d9a087c6a1807504460c1c69181a7056208040f5421f8c5a3cac6ad802b00d6332a10ac3cd001218dc31c88a30b8600ac36e8687042a001431685851146333436e83cd001218dc31c85c3005601ac0298adf1a6e087c2cf889d040601d42898f75197a089480d42158dba0f3400486370c72228c2e1802b042a1a1e830821f8c5a2b7c6a3859f1e561a1a10ac3c7042a18b401588a3079a002431b86390b861b747958ccd014a01ac0298adf1a6e35dc2cf820318d23dd42a98225043e351a451c3cd00120f2432d46ef87921bba0cac0050c5a0f240ca8585830608547de8ce4832b1b741e4800900d6001469b819504b2351c0d785850b3122762cf82188ddf18dc31c86ee8dbb00246ac46879aee154c63442c58b3e0f5a10cc62d18d2160c6334095999a25f47c54009805600143168009012a0eac10c908f15be0ed416280cb0152161c44e42c59ff6360a10cc3ab07620eb48478d2c824b0f2c1df8d8a812b00240028cc9012a00240028307058a0ac47da821920c21a1c8478ade812b01ac02982190012049404d86910f4a1c94830802b0c5a025410c908f001108660049061000a08641838fb519920ac416283c91f161a1e03580531a8a097c04d86930f261a9c82a8ce28cfb41240d245af8502023210cc219078e085210cc00920c20f24343802b00d6014c316809b0d221e943928094842b06146bd4009800a17a42ee800906060c1c18982cf042a086433e8fd10b5d19f67c5907b076a3f8c33e8fd11b0908661d58cc3198d0856004802b0dba085410c8f8b000a0c0c189862d1ad63cac0658d67015201d444e88978aa6351210cc00506060c4c3da8d6a842b1b740048005060600ac31d862d0c6e0f3466184db042a342469e84c718b6225c79b859718ba15dc7c54215843200141818313005618b42ee8637042a2b7c2cb85ab1e6e18ac7ae88a28dbb1b74004800506060c4c1dd8d6a8dbb001467386dd0431339e00483c91f16001418183131a6a001436e821599fe0014181830919ce085267fc00506060c4c6874ce780d6014c130907c98b334241e6863b0c5a18dc26d8d3d098e316c2c18c588433061410c4009801235e4065802b000a18b467387b515be3cac6bb80a903df18b403a81ef1139339e0048cd3877635e22d7c3ab0c5a165c79585af1b160ecc6c1400980120f1c6694cdb8f4a1c92004c02b00d6014c3168009198e35ec69b81851e5635dc66d8ccd01361a3c34886930f461e943c986790e4a1a9c1cd831f001e339c1b68365084610d40888ce499b7) (ReplayFast.packedGroup 6 0x1dee1d88dfe8eeb0ebc35c476f831e02a23a6c02d06de1d323b6cf4506191dae023808c8ed33efc7d14763807e022a3a6c74d00b91d6e024875a8ec3011c045475b848e02323acc1a300fa1d4e7f886be827300b40ab81388ea309e41ea474d8cf63fc403e4747805a016a3a2c3bb06c91d060888f2308fd1cde1dd83e88b6316dc2d886428e6b027c181472b8496190a394d0010b5d1c9616983068e470ca41a94721804e0d5238ecf1903bd1c5e35c8fa28e2b0444838814289730f2425c471387c2171a383c5670bb51c16194837906ad1bee34c851e8d371a6c077468b81a605f4344868b1fa6197c08781a105620c2417f46f79f0201ea377c0c501191bb631a86b1061d0cbe197832d0be11bae024824b01190b460c286b885930b242f182d08dd306147bf46e580ae32f2371c0b910751b7e1d790848d3b034434e46dd82fe341a160c06905811b6612e8fe880bf014c02f405b80a6016a02ec05300b90186029806089f317d427c44fb8bea13ea0f5c05703d501fe034807e842f01b410b414380d6050a03dc06900f50e76037839c83db015c0f6411180aa0442089c0550225043e02a810e873701bc1cd439f80de0e7a03ec06900f910662fb8418882f17dc20b44158bee105210dc06d0435104e2fb841289fb17d427e44f58bea13d227bc5f509ed1b463cd878e8d9f1e6c3b546cd8f361d12364c79b0e411b1e3cd86f68d871e6c3b045db8f56176a35dc7ab0dc511f63c9847c8d3f1e4c34f46b98f4633d223cc7a308f11ad63d187228d631c5438946af8e2a1c12354c7150dd11a9e38a86ba8d471d6c3ac46a18eb61d3234cc75b0e8d1a5e3ad87408d2b1d6c35c46938f121dd2348c7890ed91a3e3c4876289031edc24046878f6e1dba340c7b70ed10fee38383fa8cd71c1c3bf46698e0e1d4a332c7070e69198e383871c8cc31d443be465f8ef61b0a23dc7a508f519763d287168cb71e9436346358f6618d232cc7b10c69176e3d486348b5f1e9c31a45858f5e18d22bec7ad0c69147e3c885da89031e2c2ed43fb8e6e0fea009c66b002511fe332801288fb1984009447b8cba004a23cc659002504e605a805302710e9e06980551f590e8e24d8f40812301c4048408d80e202321d0c07707450e5603b83a6844301d411043938c5a11ea193c62d08f90c96316847e862718b423c408b80e2022a044c0710111023e038808e829701cc0a5414980e605220a7c073029d0b96316848080130e5c004422380ea088a15fc3311e2d0af60218f0e843303241ca4005800a328a10ac005193907ce0028c9a834f001464741518d82068209cd05b00b504ae32b8642823f1e24372409b816e333a04cc231039d020682386b4801304fc2f485dd001232d40a84009827e01bc31d8081060e3da418080a3014e05ec0c78193001208fc8348f87044605d411282810032165c7c5811f027202640958fde813304fc0408f69060e029c18080091f0e0a042cb80a304460064037817b031e064c11f9069044a047c09c8f8b0132026a08fc005034e324204cc13f01020c1c0c986fb0131002604081f30012047c09f86fb060e18b45618439007e064c7b4806513ce0af47c5813918ca079c62c83931a7504e62f285dd202a14ba08fc1f31fbe04fc040811e801307cc7ef813f01020c1c0c986fb0c7618b40ba8139001208544b44009827e0c1c0c9800882730014784813883e704fc04086fb087207cc10c82bd807e04fc18380a701460c047b485af0b2d086644b8f8a83e704fc04086fb19f6020431d813f02ea07cc37d83070872029c180862d1a8a154c7c5859705020854485821111c508560968cac83e704fc08fc30703261bec0044099801233ea040c0990bba17a4040811f059d04ae316812b196e04ec2be8980823f17a408f82a8825708642bd8c64824b1c1c395409b8aee086204cc43901030ac409f806f0c760c4c15f83031fea064c0928081013208fc8348f8702ea089404d81a681330ac4040813f06260c0c04f80a30c7602640f9803f025608520f9c63b02ea026e0958cad129502661588081027e0c4c1818193013e0afc7fa82bd00de001464c8ca719360ecc12e81af000a0a341438225042e1b6465487a50b761a4404c809a8273001464a8fdf0c7618b40ba8c8f02ae25a2040c125027e0c4c181819301460afc7fa82bd00de18ec09c823f20d23e1c1118175044a00640d3812b201a32b435186a70f461e4c34286b3010233c47d589ae8103089403781f3010232c20f9c06f01a6050c6828081815e02020d3c005192632547848c97191e034c01b8157015e01ec0a18685032b1e8c3574139827e0c4c18182bf1fea028c09880051932326c12e8553034e32aa092c13f06260c0c0c980a7013e0afc7fa82bd04c601bc3168cdd19ae3364645868119d604e41d98287044a065466f812504ba2df410b8b1d05e21b6c36f82e5061a1e4c3a8870b0d9a1ca43d581f307421e343018325064e176a0cac13f057e0c4c181819319ae04e466c863b0c5a41a40ba8caf02ae250a092c06f19be065412e81250b3233a428980bd1f0607ca21cc005193d0af602a805719b9069e0378057000a04946528099075a026c34987930d9a0af40f981a7035e088c64d42bd800a144c2c985ab195109f60db81de843f0014654421582e6022a0f8c04300c9)))) (q (q (ReplayFast.packedGroup 6 0x3616050859888eb11d47ac4d83838607da6bfc055030e40ea6bec3390be1171623b8f2a8b83170431e85c49af705ac66747158306034c0aa87149af303040324d7796e23d6a6b9c13505d135b61fe8d598c2e17c2661c33f1173138427a48b78932136a453c2d51e9d22362b3848b10fb0cfc658473d89161cf23b5c64102ea1dac0b9482f89ce3562415c50b0a120144661481d853203e415647f3868e0d34014423d8ad60bdc0e6826d0479151644082df014a028c41585450fe60c1c2cc857b1d7d151640e882f0a8a0b7c05280a3089a223422e8307097a229c2528eba905f22043e481e705be22042a2882f0a8a007c0fb80a3060e189c74b482f951a359422f854690572a3443e47f58b0614522a2c881151a1fd43e485448fef3a0474685531d291fd600f81f711022a3416f87f5105e1fdc6b688b88feb220454682df10561fcc05287f50b2a15d476a482b91022a3416f80a500ee01d44158ea11d9a165445b85531da920ae4408a8d05be02942ca801f03ee35b476a8575105535b60f38e929acf183c6b2c64f0c55187e2f9848d0c3d220644088349ab314d42844d4f891617dc6a74d2f8a1617b415348819a5e35644404d63839a13f26b0c0e9082904e60be81389ab30b7c3278d589abf183c3154d5d8bde0aa26adc5ff0c3d34be697886d0caa0b7c6acc0a3060e0c6228fc51f1aa31a5c2094d3b8ada190a697cd3b1a5e1f426a7c2910f8d34ee403848d05e617cc6a78d3b196b176c65a4d4f85e617cc77987971a56176a6a5ce071c06055c6e94d499a9218d23e4c07100ea15c43e44a8d80e201d41408a8c9a8f01c4039849b020e05da69bc0a5014601dc0398d37097a0c9a6a2c4e109ed34ae2b288769a470fcc20a4d1d80ee01cc24983ff0649346632081748243048400e80a3023a11344404a8d8ade0942411c6930e011f260ec8252824334bc41a810b0242351c3e447cf9fda191a3e3c2f31a310486090882301460c1c6a582ff8c7e2a32090c81d1046120c32085f31a5e20d4085807100ea0a4430081210f9e0bc415b86f50d8e1bf42ed870d1dd60c34131822d04a21f1a090c0a305fe01c46a581211a39347e68f8d22904704a40918d2f021634ac4118d430f91208e41a81230252351400e80a3023a34dc41a810b1a8e208a6a1c6011a85352e0388d4b1a3f347c704815d1bc1353637e86f49a9701c40398d228cdf19bc3dd4d239a4638d26a4c6af1321351e30082911a85351609d807100e638cc6ec81611c05350e15b861d1a8319d43d04d3f857a0c7269ec6970f3e3bca394c13b0e520ba269dc565105534e6251846c9a6f01dc0398405064934ce016805d20ae0b02698c07100e612640ba4d2f80e201cc696c0fb02e119ce33984149a570a3c15446d18da21eea694c09d0515349e33885849927324c2be4cbf997e104a692c5f30c3d348e70281611bb5347e0aa81571ba9347668e8def02ae398a68ec0731c91346e025808c9a33159410885af20020b9a68bc1c5038e17c268ac06d04ae40ea3bec3290ef9344e03783b30d71090606182410119344630186469a1f0f241b54d0d8b76342e1dd83ea9a13159c6734d0789fa2c5677e861c89f7138427d47e78be63bcc17b8b148ef7168c36bc6710f3919ae635846c827b04f470083b51bf90e7e016807c843711ac1cd413d875a1dea008c66b0dc1002e1da855304be02cc03e86850dae1ad41ce839f001600443f3813d0435196635186589a0b12540bb4d0181ca3d62378c0550de133fe028802899fb13b467dc6150be133d6050859699e702840fc801900c9037e0c480df023933c62178cef878e0daa664c3c11991323e6478ef299db3bd43224ceb8f0e191a674c90705f22b5a673c4df09ed33961f8841499c71d74670cef52051337e319873d87e21cf266ec4df1f11336635187be8e7b40a420a873d0f75335e171831899ab0b8c8184cd38c2214f4325862a99a310141c94ccf81b20522666c5770c8d332e17882ea99930cc41b343598c96190a1a8c35100360d62663c5850ce21692661c32b06a533062f6850e997f1a5c32c4cbd8c9a190a65bc7bf0c9132d63cb8f5a9147158c4514cb18e761d7c27a85d5082532be2558472993b158464e4cad87fe1082655c1d9055932a629f8508994f0b7c1574ca58c2e0b32651c4a50995156e2c286930ab50cb62f5850b0a120144196835299430a541554c9f893e0e4a64ec5770ab1326e32886429933195418c497d8eaa1322237c4a308dd1d5e4be8756992f1a5c64ac79f0c39324e39e8414992317ec30e8c8f8f2a3bd43244c8b868619743974c658ca6190a62cc2730b492e3e27584e900512606246898096fb0ffc189483b890e20ea5b8cb71061d2b7e08382ac958709c411c49e785be0c724d7c12f02e5228e037806d11451dce81e8772930301ac03482f9033e059a4bed03d0c39228e270855a913b1954321489785220bba41dc3f308e11f9e03783b50d711ede194837706c91ed6025808a80f7058403d47b3893205e23d8c18901be05223a9c07b0ea6068a3d7c0e502911eb606380451e191eae0ef829705511ea629285290be11e9e03881768f4b126c32147a3866a0ccc2f8479b80961c8a3c9c32f06a51e461dd83668f1f027c17f478d81861d6a3c5c295054d1e26145877f8ca60c623bec37906cd) (q (ReplayFast.packedGroup 6 0x325c7974ca98ada32a2876c56d2095439e2b68510a113422487350eb97ca159451e50e98032009c1a950e797be12145ee4cfb89ce33ea872cbfd0aca290269cc3f31a71438e603856514854386137877aa1bf09b418650dd87e232fa86dc48b083143661e190d0a1af13942ba8556a1ab028425b47a780e61e9a869c0a105153e362428aa481e303c47c681a2a1a30cac1d050bda17a15942b08a4a8ccf015433350cfa19e31a42b28a5ea19f15842b48a5ca18343042b2856114e5433660c85651499432e2b28561140d1dee3bd8f5aa19314bc863c3c906c9431625281b2a187181432350c1991215a453850bda17a305a85fc48d129542f62b48a48a17712145fe50b9891a12144b450b78ae616fa85ac9770ad623a2859cc01090a302a277c61509de17c2858c4ab0946311a465c485119542be48f8485124142b62b684e70a621422855c6130be142a62b1856511c9429e4a7848d181542961878dfd1e91400e7798b710f2a131480150a3980612344a350a1969e123448c509f89260ffc028804d084142761368f04a137158c5f04f938ade3e4a84cc57304c6170a799cf331eb5425e2b18b15117142562b585daa1270fc46a8c33f198635443b2509187e231020f4c05703d1423e19f8ba0a11b160c3018644a117073477f5089890e122c5fb43c5878a16f2843c4a50c89421626f85fd1dfd41ee2b9907a9bff37fc81350838d321814840c3f1094a109a83fc615059d32fe2fb8cbea0fb14dc315507b84c617026bec3371af941d62b190748aab13942c18554a0f3032c1435077981a15ac52450758aca2912839c50f0a1614fc1a95071a0e224fc2468bdea0e3122c2478944a0db0124045506b833e1bb2834c263049d419e2b18b50a0c7158c601505d8ac6304282dc0c5011541562b18946a097139c298850a87730ee41d050498662411e1e083a0a0833c6c27b503f827624da81dc60509563fba81cccd9099140de05383048eaf1d5c26543a9814e0ea281ac567196940b68268648a05704d40ba50278c0e191a793c4e50bfa3c9a79dcf3b1075409634b8764a0470ce41958508838f071c0dc850a8753088c01383a8a03f3b2c3dd501b8af63d727a8c5331ea1405e3c185a0a02b180c2bd8644a02734242d181ff0a294046065828c97a715dc2c18bd298ef15dc2c18c76a01b10242f8500b89563242803c4a31921400e77a8f489fff158c5c144cf8ca2136a1f7c4cf07de3d6a2aec4e50b0615727fdc33f1e5d3ebe7d78bd69fef067c5b8cb711de53e4e1408f928cb3067c32c4fe989c23fa27fac5fb1a493fa62fd8efe8ee71dcc64e455b8bea156a2ebc60303ce175a7f3c5610ac625e27f1c5771eb93f8682686468ab7158c270855a9fbf32242b38c7e991f181c6474753815e1d4a7edc3c507413e2605a8f888eb302bc3ac442b8bfe10aa78ac0711e293d7e01b8f5e88f7015c23d4cc38ac6330a7ecc0b300f934360658d0c80f700d403d4caf87ee32ba237c48508dd1c4e32887128e9b02cc3a646df817a1b7a7c5c3ad1f153bc60c68ef09faf06347b94f6b806a3daa71ac6531c6913ee2b184fa858302b4160499580d618b403789949fab18b47cd818b027d11d60c684749fa303ec4534d79807e35e2122c2451fa2023400c82209fa30284110802707413f3e1e3842f0f6d3f3635d82389f9707342b58ce69f9306dc0fd4fc78ace13d27e1c5a50dae3d6a7dec5ef059d3e46067802f0dba3e4402e44bb8796064c25d4ce999d20bc417a891a9f770bc417a891c9f67121c7d94fb79d9a3b542a98ea09f6b3ed47db856718193ede60b8fb58ac2158c607442b87e210aa7d9c48f12853ec630b861506d13ebe2bd857717a13eb619f89c288eb039c23a4f1581823c523b1c0c10ec53eae0dc81de9f470ffc1c94f9d8be20cbc7cbc4ef005106ce2fd81b29f2b0ca43a24f938ca6170a7c5c3210735361e28e8d86837f06fc1104f8983061da41d34ef187863bc27c1c64b1f030b8c3154f7f89323dee32880088baf15ec32387bb0d8e1b3c15a85d70a293de60e181f89eef01ac06981831f493dd624383f308251d6601a87588cb319642674f7388ee052a7b6c4d309791bc60bf80bb0de13b2e81e8f5a83d300d403480cf02fe3dac05786890d0a3f4c23e86b903d2043a74fced31d96154c74f44d989b2135c3214c95884e1a6464a4f6b82c23daa23dc06d035e11ea7b5c0af00f91d660b087589ebf08c403f4f5189ce1422356c4b10cd21ab27a3c6710d62168c318830c8cdb19b41ec4f4584223baa79ec57b1a21016e05a805a9e5717fc30e405b81a6016a372c1af0dc93ca612e8fe6801315bc321400580120012691c4871a4533b62b98f5c83671874676879480b7055c02d41b1836606c42404f278c3a12043ca4f1789c2158c27b4f0f89ce142a786c54d0a96139c2874e2f82fe38ba02dc069005a01f434486851f423f4c35c805b03ca043a784c5fb0c893bc623b84ba879f126c1e74e978926190a731c56d0a11358e2b58d629c6b0a0418e4e09890a3fba703c34108f50b6e30882db1ac938162b886429c033d246ffc30d1bfb1ac43e04de1892a190a6eac1d9050d374e10182011ced364e2b881d91b233304153497d911a25f237dc6090df63d426c7c1831e8d363624a81789b171c643934d899e3a0d9a6c3c3c906cd) (ReplayFast.packedGroup 6 0x4d469640959eb61e8435887970dfa2b3c45b82f71332128c04a45cd9eb61e7c35185f3223a45dc26484a321ca32d456d422f81ce05d40a2856d0936120c82c8b59219a274c526826d05ee0c34782870b0bee17346908cbb0dfa2c3c11782e6a0b3126431f8f5d0ae6170c82c809f222106ee6c281baa0e73a9c6f782311cf1417e028850881cf12540ba81451f32039c81880fb0532455a073c1751f32417c24a849b093241e431d863f028a15b414f82a502e23d6479690ad201e16f42808f991eb2039c2f8843308c1417e0a28175050e027c82cc0fb092a05c468082aca01f361414347e581420a1a0f9cf870fca08ac0f94fd980723f620bac653028a15b46c0905f0c86194c0ba8179201e416265ac2f31969417e24a8653028a442c07d82df053205c418c904b83163d6279bc32b0051360616f91629ab3006401390728e4b033c08845e7850209520a2c1450ca61c942b6849b020e190c2f385e9084243fc156850503b2023437780c30b8d1c960a28d5903b201243298071011a027c05080c31e6e1c9418d4d59828a35640b78ca69ab315b43298d790c86179421c850f135e04fc7968d8096eb008c6c0813e8cd719ac6ac48b79eb61e8435882f721be272a335d185221d170617b90de828b0514856856d0b8219ac3288c9b0bd243fc3778cf1116d12fe04f84be88d31bf413b846905d126a60fc8f548cd726a4024866b0b820514856808d01420d9a4d4c1450ada143c2f69112934b0bc4187499985ee3d6c3d086b121be26644d489a718d62692335c5c1028a42b45ba866a9fc30bc44c84d59852a356277bc2f313212dd6205801b011a027c0508b751992454a5bac42f097919ae2e0856d028a42b43354acf8be645f4178899105d632d42a78a048cd7006c01286ef011a027c0618d851eb2170c31f913c8b8317042f681d92225106e24a841a8b8315b40a2914c883710340a3841b21e20c9220dc49522a60e4c1d081471e390f2e8979091185506ee2e383cb0b7d05162b69179209614c40a2865103b245fc82f4145837608948bf917909ce14c42b6904b009601c48c4849b0692107420d8d1b013e028406185c10b8e15cc31b90d102e604d40a28029077a051c2f88cfb0bf2184c77b90b3159e2dd43358b80959f455417986471fc21ee410886fd159d298678183bd22b906ee8bc84e70a6215b4825804b00e2462424d8349083a106c8c5917f1a36027c05080c30b82171c2b9863721a205cc09a814500520ef40a385f119f617e477b8a35144229a48668a612166282417885ca828b008c0dd8f591f3a05148c3518ba31645e28c6c615053617c28c5c56d03b2412a8c4d17908c2184c273804b00e23f44180813f065210b41de85f0a0bf417c2e3515d81ea0aa2567c991159d374e19483bc9b6f45746db8dd31ce5461e1ff9152812b0bac86f809481c70b3c07185f0a30b185c80651838a1617b427484eb055a460607a8028877b0a5c14c802885370a6c1de517f80961bba8beca1b0b06287288ed11d14613c9e2f98f26a2df10148a9515da2de45720a2c4b507fe05121e5c3bf07d10ef614e8028828b12d424a8325028a12f41e583bd0b8131062528c40a2f7127c8a951798f360d242208368a2ef2e1c2c18b84a2eb0bc4324904d05d545ce1a480fd22e13f867f09154a2e320741568297005145be10281ff1b7545b61788b70a2d7041c1575169828a05ca757cdcb1d5e459e1018e929937126464d516583b209527aac6171ea9458e07d82aea2c317bc1654fe185e23f84175515f85c60aba8aece851ba637128aad1551641456e36387ba81bb036c06e85f0a27317ec89c5159893605e28abcf5902e145563358b18a2a712541894f318522079c7984e0184e638028a8c9f103ce31e28a7c40d072545360ec850ea2970cfc78d51498c2614ba8a3c59f0cd945161948368a287121c5fe514187e60fc45b4513fa0860f6289ec0fb02e5440688085aea2771cec6b051398c0a181c55f51379bfa191a335c60509560fdc3358644897f028425f4fed9fda3cf289acc01090e2fa2267c49f099d44ce19f8ba4a2630cfc5cc512f87e60fdc610509d85ee42722abc4e50aad44b62f98d5a8b97128c3038f490f723fbc3a585cb1df13cde3298f3706393e5e30985f109db13b47cb44ef89de00a2895c601211543d601381dea06740cc2144f9d8c263e72845c4e10ac6422a80fd01f2051351617b90f48d37158c6a2447988f21a6a69cc6bb0e1531ae24584a31a7231ac7a45129a0860f52893c6b50d093bf63398f5a9a8b187477e8d44966b1d7c39d8d45166a1052892c33f173537fe2bb8dfea24712ac7a4507d8c96184416b907c966b03a459a5121809a09f288fc1c9054d30fe25184a5187d44762c18a2ea23713842ab4f1b9e3622e288cc23b0d521d9a4bec3d312f9405e44690168c171394305857503ce145283bc3c3096d0aee02b82bb102d41d683a9076a22f409427e5115814212f2889c0fb0559444605383e8a21f101c7814fc384e63f0a886c273144543862b4857b21c126e6138826f1371442e16f9030a21309bc2d15107880e17c2882c5770ef5440e16b8f4ea2031d2423650ff8206077415650fd894a40524c6c273131943ee3f98508a1f315dc81350f7869a143287ac26d1c0143ce31e831ca1e30f0c1d050ef8bfe))) (q (q (ReplayFast.packedGroup 6 0x47ce17c82f1121547c6247893298bb30fc62e5077831a41da18bc281062d45c62b783ea8dcb0974372441f86920d3c20f9170a3df0a6407a8caaa1af158486b4ef78ae2143a040cddf1322085c040814285cf084414882f305cd327e77b8135193e32428f6c2f315f547ae17b9094a3d303d40b9517d83ae04241564d4b8c7e05e267fc6ef00360ee23bac0bd0ee9017e019836f00bd0a7e14f8cfe9a273d8c7b38531233514b61948d4a83d706046894007840645f400381ea8a4f149c29685f0937f06044df437f86fe1d128bec20322f919de1788676892f125c2104f6d83260c1a679c18f02390e761d68321073926fe1d789be870b0e142918cf306cd0efe1df8f6c99ff0cbc67f51e78142019202fc0b900bd004612f82170022163a855c37b21551b9603686e49a970de46c346cb8d96352a8f2c433085a17c2699c0ad1a65196617c86589cfb39f474982011b95478e17c82f1120505960b2823c9ecb18447b250ab808a019279cc48f17c534161fe90aa8fa3120c3e880fb0f4d328616a8ca090db01c40398d0490cf3bcc79c8eea8fa31f44247886690d721b4242886aa3c318b42488642a1873bd486151df89b2171a422c2111089370605183028cb3123432c4db99b72154c6e051dd883a0d5a202c40505c91dee2bb877aa3b7178c15351d98ade0d628ebc6570c220c125afcb5f091a246a8eac48d0916255a857d0af091a12245bb50bba176301a129c25323a7030c04550b9a17225c42448c5aa3a315846925137a26e269282bc2fb091a176a160d0570581473e2b38d24951b2a3444043fb819e061c088401387f6004a0f6c25903d947367f88f6aa29302e48a44f1b8ac63c6a8e5c3e30b8d472630382f50f9d3fae6668feb1e2d408e81183a099a70b5c669506985e23bac186820d20d1471e1788f04838307dc0e082a6a38b073478b51c3885e0afa806c2f320191c8600c8720a383011c04851bf852e0a9a8dec289237715c40ec8f0ea37315c428550b3a16600a26a0c601237235047ad51b983ce455a70dc18302fa061470d51b5830605f46d151ad80a602dc12b81ee9d2f18b474b4f0989463c22819c3f10c0a40a4252903281e3033c0bf80f09b17124424c814a996b0c841ce8d8b068500fe01f8cb4962b2c546614ddf85220b9a365d1b5235a377a162c3b10589073e365865b039d46de24d8420a36b05846ef51618bc24582722c06d00d639128d9c0ad00bd46c61dd836a8cef19dc77551af8bee123c2ed4ddf9bbe05546ec51ad82ba38ca36bc6d70b490a96152831c806300c402e51ab81a6044268bcd17044146a630d854c9f2b0dd47ca51a7805a01728d2c6010bfe2a528d1c0172345375e036806b1bad468e01283548cfb05fc33e810ea34315c4284519f926a128c499519d89ce14cc285519b84fa3d1e14a82d3009a0aa279ec57b1e7a09cc3de8f470f81436619c83250726436428642b980aa015c15c51998c7a093a8cbc56f049d0f5e1d683d6a32b0ef401480f305513bf61f88efca0b30b5414a9059135143c62fe85830c890ce62f58393064a0ce487846d18da219228c9c62d092a0d628c8c2f9061d463e2b98f929a133cf47f58d08a3170b4c7a751898912461e17a85daa30b0b4c3c5431b8502194c18d517f80a22b3a4d4c2d513513b8e1d983af076e3b8a162c0bf0589070e0e181fa9f47124c7d1501787a6159c80b471f8e761c7a8bec0b700bd19be302866f205145e66fe89a49ae70a446b943f9819e0fe4214517781aa033c20a5173816a06847f9cff300b91d5e24587568daf1b5c30e515d851e1202339c6730c39455e14882b4a2ab15ec79e901389be159c3dc87bb0f7a1d7c367867120251dee13785690ef5453e68b822299af193c66b511b8ac6446a45cc56311713c560c98f149ebf02c47af4d0d86fe343203dc0af00f512ce24884b2845f12541174c5f8ae2317a02dc05500b5363e0be8d8e8dd301ac374514d82fe1c928a4c36f0066017284ac5f5212944f62648cd90c9144be2fa85da9e8304d47a0511d809e0d4a889c19f091a132a888c5990b79443e60c85611835441e2518f48a1cb029c2cb50df82360b3a859c29b230932d6060808c83e707cc5a644ff865214220e3c5110a1613a41a94145972a122c5cd4095828a02540ec87c9216613fc0e385cd869e45ca27fc49b0ada02540ec81450b9a42cc27f8cb520f142c61ff84031eb1317e27581d30a1531068588c4118bd413e74482011b8d071e2b682532166413c0e39078a09f15b4129807504aa13fc2dc8cb5209e190a868c4eb196942ce2b682530a1e13ac11150918c2e441a83cc22304a529860ee8a60a0b306dc7aa4cfd852a33f2806c211046912ce2598cd083e7121c5a441a7842a07cc0d34227844e0c327cec3491e6f10042104d598aca2c022e9c5d30c9134b62b28b549a43184c80645cd8b9a13a42854cbb97d2122c6054cb58ada3562567c0771e6d025604a8145133303ec0bc48b789162d2231dc09d050d173628585110bda43fc1a9422f828e453a0bad14906c902560ba849b012a43344e98a4d01ce120c84e8b5881cf17dc5f44095845e077424c849b0c7615b404a90ad0a623cb41a9832d0042374c7ce8460812b15b40738175028a3d7424c8495090618fc2b985c3079a17347e884991922126c24a8483012a) (ReplayFast.packedGroup 6 0x490e0208064a4830aac03246a98d5240328add15b1e913b861d883b7076a3b828f3c37b008a479c194835308820d928dac72509462e6a6eec06900de3772333c06b0ccd42ce0398efb19fa396a848c96b09562592717c12d1c5d4186136827314e5410e2fa85f7186101fe1d683d5208601fa6f6c06d00d201bc6f647138ade1c4a80cceef084138be0988e2e9d5742448594e2f836e0aa414a81f699670a546594e1987ee2d7270ad06104a133f631685f1081b103467e4e0d893205ca67ec40b00510cde19b8cfc9b4324fc4a789411f66356a6b5c2df0629312e17c86ec93f327e44cb827113811e261d8859f07b519f6069867c8eb70f942e146f798e212946254217835e097410b447f88fe05f40c18e1888ff38bc70a447da36a369c0bf8da088f725342468c08870b0e14291802703f10b4603582d0847f062c3d741ab813e029c1f6415d97d2123c4a7412180861eaa058c2fb1421026e706875b20321ec472780d100d63d3c15782a902420a6404d8eab191a08fc7b38df51d3a3a3c0d78057016203bc21a811c81df027c0c787891f3102c601a822503ae0ef418f847d0d1201ec734409b85520abc80c8f4f02421d6c3d88e4f1c1a02c40eb8f67077a3a3c18f80ef013602ec73440ef8eb6383401a8df5248641b204dc057044a0344035815d1bea090c74e81af08f611fc33d81ab013603bc9208dc882bb03440ae86f681630aa480c85e30bde0abc706875b0f62393c0688d6b248e345c6fa8e9d006a0574058822b0ded491e3ad80492486022280cce0d1c5239a415792471bea40640995247819e00d40b080af0d3f03bc34f868900f936366c681708eb73ae41548299055e412c3ad9244a09705c40bc8495209549167a783008eb7490c3ad8f4f063a18fc80ed01d02e5490e04f8f4f060e3ae280cc0c120323b3a920c1530ec536366c681889fbb01b412b8fdca47b032c1f64f1b8ae214fc91e8c5f0fe51c7e608856b14990dc6797871f06e1147e19f851e8edb1db47984d4d932235347984ef98bea3c6a3a5c6fd0e960ba42ec8ef8a47f14d4787465987a619622e9c74f0d421abc3df85d2a47b14245c781db0a2143ee62f90fa8e0b014428287048e8f02b43a3506b891a41aa2e9c5d322d148ee57d848d120948e6057807ea46f067c8c85235833e2692688cef51a2148ce75c8ea70b3e3afa5afcb5f091e122c490523197ca15845f3522f8a9e085a916c19f226d48ae19c850e9fff1bf46b94b879ffe2e1a65bc5e30bd217bc8a740e181c233ca0a4c14906492fae072814e8d332fac229844108ae48ac8038698992b17fc1fb84a119291a665fa84a107ee18142138699196d48ae605900b17d92fae220845506ca0afc1e3845317d62df45fb4beb8882115415f8365078e115c9158b7d08823d6c3ca8ef520522faa915cb7d180146ce1e98bf6a35b180c3fa43bf83260efa089c17f0225421e3029086a01b15948064fa980da46b220dc02308353a5e3298e969e97090c7a541a79f52069a8d3c0ad234d465e14091969efb00b48d945e78ade179a5bec49316f9375e0348dd6831306247be5229818a1ed22e5c4850b95356e2fb8d5a8a3f17dc28f40e3853a038a8e5c56f20f10aee02a82ba9eef01547bb405b82fe016a20dc0170835456607e9158a2d30bc41745077892a45a279bc3291e6d2ece5f584a517ed1c965d984a517711ab6356872488ef11dc83b4f4d809a3d328d5c18323550d56025832b06a93ef62f08fbc9f73177c2f685e51cad0fbe1948fb886170c2c1f7513d894a44f23d2c56f0f49321e2528c868eaf183426f862183ce145a214c653050a15b429f91ca87f312947f741518c423caa01dc3f10bfe122c30e87570f2e1e543cf873b0e861a8c6728f2f08520fe4264803b02fe03bc05e869f02a1489e29d8d668cdf0a443374c87833e321a4bec48b12f9324e2fb8c929bfb18148288dfd0c914406244813b2201489619d882e8e530a44394522385f215f2644c33b2159321e7a48dfd23210c5e3298316990b158488241cf839e321c2c18c88839f15dc2bd8c84806f07fc0d48231006e073a910c2d5232a03fc7a747f589ca1fd290fc5f50bee2eaa804c06d2011477602791dc9ef33de4167521d8ada142a90dcf690515486616b878a807f00fc099466b852a19aa90bc3011d4d48561488276a427072463e5211a0b24612890d1210f15483e7fa8f5b19221e8426286b11349155e2c18556a41b064425e520b87220f9a25dc4bb133116b60bf81a28977125424c84ba8b4f16b42d38642a297158c8a548d9a416236c17888d8a4170bdc1798900945b0bec17c8a2ca4130bec17a8a20829305240a7818d06253eb67d689cca40f1e8c1b25205820603d42764fad9f5a271a10dc3b3043505de026804902ed435e10890d6a0b70a54277ccfd09dd3a5e2b78e969d532e3c0ec8ef69cb703640a54e59808e416a72bc7a306d1107e0ec8641083e330666082ac9b8b0ef409f85f09b633714755836f1d5136b66d68e571b62080472d4e57840a07fc6d74dad9cb236b41018e568ed715bc3b552038046005c0ef520185ea34928ffc6530ade0a042e351fd877a0ab287bc4e70a6a43da7a3cf4723090aae14a82d501fe0aaa8fdc5d1091e324a8fcc2d50f153d5614a82d51ea947de14a84e70cd643b28fad1850e69)) (q (ReplayFast.packedGroup 6 0x24f417a82751782205c2d7848d0841205e77a90011e92127c36c899088d3128c70442bb825200bc0838af30576126c5e78bdb0ace17d454f860708d20ffc8db817902e60d5409a8b7d1322127c81646e5a14a3d5c24f86d9826a3e8a234cbc10882448c242842188a62f1a15dc2f1007e2d1a094c02f007e04a213ac13b09123522094ca910c0209d45718129005e18743cb87a10dfa1ac44c881350842324424f8fa3057624ec09d8bbe857717cc2b3901b23121e6415d442188a6108213ac275005e04a457181070c02126c234861c84eb00bc0948ae30db22a742b3803f1eb61e843588f5d0b0215fc6488a871032205c0a9900b241e41440c082750e2d1b66083849b153213ce7ad84698f2e3ffc0b94129805e04a401f91e2825300bc0948ae305e211a401f8b4488d3041c24d8f5b19223f8c3ca849f1dea11a45de83ff16fa46dc1aa817888d3441c2558bc508762ed2094c02f14ee0bc401f8a86805f2e9401781291eb61e5c2348b951746159c9308ff488d32eac49b9267235d0aee14885fb1eba3bcc5b887970f2a1e8464781810dfa1bcc35883b71bbe0ad482880bb0dc9057e76586fe805f2b8c017812902be3d6c3ca8ef50f2e1bf424a8a9113223d2409a849f072617bc885415f95c6054c094815f153a2d140d8cf5b1eba32441488b710f2e1e841db8d430dfa1ac44c88ddf061a097c05d86e882bf3d6c7f1901b0f2e1e543d086fd0de61ac42fd8b391522377c186915704e609c436c412982522bcc5e78bb102be15341a891331d89057e17882df168d04a6094815f175e3f8c5d6415f974618c47ad87970c6632c47f1908e82532f347f18bca805f06c40178af3127a0bd4094402f805e06c4394921f057618040af82911a4a3d6c3cb86fd13222a5c2b38baf08d22efa0afcaed239e2bc2017c1b1005e0bd4496402f836213cc300861d0f2e1cec0178ae512062ba469180e902be0b7c1548beb0a9a3942279ca7705ea23ca23cd13b0f7106c65d281b108f111a62348c9088f30aec30089330c3911a630e87970e763dd4243846909e63fd215dd21f153a2a645499034836318cc318802f03622ec45e78bdb153e2f041f982bb0f721d7c39d913309fa105c0e480e9194d0aee3038ccd17b106c67ad87951dea2eec3cb86330c622a4457181b1174e44c465841b18c023d6c3ca8ef503622ebc6668bac8363487c7ad87970f2a18043798291056a350c15d873b0c6618c40a98cb122ee0fcc6918341067a06c4431847897772f342fd8ccd17952a5e81f8bba8e53358479b892e8253487c5d88bcf17b62a7c5798bc1127a35842b38728805f0c042a6802f08463af40948131025e39bc7168dcf1c2602d47c84a9584e20c32549ca93090e2a5a499c797243e499c2ed92651729062657282f1167500be2a6802f23c6487c0c48a951e6e499c499402f81f600ba891cbc120762eda805ca9f1aee2a1a79bc48f09122e9a499c5af0bb63bd43cb91a51782448c5db4189927a24cc8058930805f054c1808461098212643d981731af206246e78e131c5a39bc05a802f02fe3cda54aca9f152e402c54a4f218f463c828d1d1a320312f0e16a8bc2a2371d74343911a994304046504bc382023d3a210d1e3168624dc5e1819f24d9100e496848d173510062108467080610040eb81d10051478e8f1926315a5462648b8ad323122cfa933d267173946968d2861ca4df2bb41788b429447288c56982f7141949b65e78b4316e22a62935c5ef240d49a6061808ea4cf158c2b38bd6a4cb121c5cc526385e20bd448b5261891e24b292fc48f091624d292ec5ff07e2349430e87970e7648542798f2ea4b732fc2e88d24a4b30a5490351f18ad6158c51d4d61890e47c23b3cd6122051aa67e581cd04da1aa43b34a2385e60bc4511525785e6349292ac1010841494e5d89133179d46060819180a4a30fc4649524f83b215c46974c9985be3262925c6550639491e1f8921488cf119c1564adf820e2b7c2f791b6a04b194c69d41e58522079415a4fc7867e137c7fd90251f8d32b62498caca2ff04d47f044678bde1082009c4670025089e17b82271dd5436e3008d249fe73bcc3d086b1246d34f669e90da9e7f123c7974f379fe6068a724c48f1df935760838d5d236d325624790ee976719441f085c2966b158c59a40df85e60bd4476403fa496325479f82990bde491c0808ca705be00fc210805100523e743d5403f85be04046538455007e3d3c79f844101c2493431f831c807f11040808f3f0bde114c06f829905be491c653803f22fe10848db8493029e124c25a84931d7639245d984ab094604ec4af403fa49600fa34cc5050a9900fe22081011e7e114c14c82df0d323cdc01f8493029e12d475b8e491d7611ac5d9524b992a110422a8f3f08ae0a649238101194e0b7c0eb81d900523cdc92783170a9a492a927c63f05be3d3c65380e1063a493615e8132a4970b7c75e4c9580421a6241ac0510f55037e2298f3f0bde037c57d8457160a0404210849308822bdc64a8af887332b8c1e98b0281bf115c58282df0202329c7a780df03b20cec53c860115fa425c58040df8202329c02888351e7e0a6492380df00520d2457e40df8202329c9238051073100fe08082df1e9e126c220817302f2037c01f524993f60bec4775247852e3cfa501cd411405) (ReplayFast.packedGroup 6 0xbd40585035920e0bcc4704fbb9f760bec1798910a0170bd446b4fbb943a0bd447446e19f761b848054ad78c662c542e88d50945b27f451382f315ad27f617b82f1142123c647882fb13f924865168920a05b28a417d891c966b138459a500b9f762b622e6cd470b992cd61f8915d16692b768028a3105e62b72802c2f705e22872801ca2705f6246a7ffc2f705f2237a493cfff14620bec4934fff85ee0be44744f919f222b5417a89189f472c341788b6690fb18743cb86330c62425c43e8ab905e22d227c8c2f905e224127a0c36307790c960a483a1014e333c1924e19a1123fd2579ce1915e52ea65d5848095730cfc57a448197522892208c5f309c2425c208848094a72d9c55c8c3714a62ba45864959985a12344ac4a959fc62a5279cc485091a259a79bc923091a2e0a794c7b919993bbe5ad91af123938667f18d1495d738645ad4a9596aa2a545244a19a17e301a4c3caeb118a0bec4c348e591ca243417d8a1891cb0bcc17a88e49d972db46728b609cdf287c48982f311d5287e17a82fb143d39465a882f9128d206640c89c6968b041c56f91b703ba2d12716c5831eb9384e45d88a3116538261fb84ab2201381e0ee90f69b9f0d741de4b3b9676251a658cfb3196212245ee4d739ae623226d0c485128935ce24489c89ac33ce44a44d159296123c5f24cb18c663682579caf317cd09d617a8274985f32c44ad848d185d32c6245848f12e530261a590e697c304041564a0b8ade282c8cb4baf9e36076450d884781e60ab21f1c3e3108d2af65d78be08bfb17f455e4af18aca304a50dc5ed052e0a64487c7f319510c9e1938c0291cf243c47382f51435243e17d82f3121d230657888c705ee2302517ca2f11ce0bdc4924a2f85f20bec5174c05847e062c5f5cccf05512f3620d8f02978f2a9c2458aa082070a9c157810307792f068c083bd055129d653a82f705e227ea53aca7505e627f25dfc8f5091a2a9a5ddcb49091e24625dcc63320052ebe247894696cb2d945134bab9de61e843588f5d20f60c325b2cad705ce2d925d4cad505ce2d525d3d0a921692e5607f83bc971b2a8424788f496fb271c24788c8957b17fc3008abc9557304c5558a4716a62ba457f4b719416093a5a3cb8d0aca28ba5a2c1d51ddd2d0e51b85651741004630d8010968303148364b3b89122fe2541cae91605281e50382f315052bce247894c95e30bec17c898895db3e542de4aeb85ea0bcc4604ae98422219a276c4ed0a5d2b9e0978318953f07d41654a9d809201340bc4a9989ce0ca48644a97881a0c4a46cc8d918092a4e5f3848b18112a1e0129220859315c48b241c78a22142c0e385ed009e32aa08bc2d905fa045c164461f980a18bc30f8948941741b41284933807e118246cc48b17c5218e2b18c1289af236426b884985ea0bec50543c3804e006c0ef43259f460f0c0a4c3ff0926052406c8324908f0a142e348198916272a394c09f22291b8617c8908834f00140d343dd87ba0f8c05446db86763cba352d121055113ce19490c689af0be446c44b38ca2190426b85bc8077129401d442581d2229a210c26d20a1101e247848712cd0c9e2458be085df407c5b641b1881a416a0cdc2f9235d060e2038f96826f0cec0e48ade82430bd488384a302761d2c3dc402f974a0046090803f15221804090810b005e166c7ad87970f2a1bf4379892d15c60a4464782f51eba350c15a89911bbe04dc0c1819b0022497c2468ba8802306bc1db81870c0217cc90081890ac6085c00886db09be3f4c90a84250221066e37e82f51bbe2eac8d7854f1795060e7ad87970dfa0bd46ef8991027604d414887950de6180415a8c8f1eba0edc6a18187093e13040c1819b0922334415f832683370bd430085f30e522e9c900818924ba158c10b84b10cd21b820c1c2f517562a5c8d7862d0922157c44e412182160484548845323c63d6c648819b0f2e1e543d086fd102e1ac44c8919f02762cfc91a8bb88253401479441218216478c5488601025218743cb87950f421bf439d86f30d6232447ae83b703360a444c88ddf1a860ae415a806b0306034c0d7825d02420bbc5b881b1061a48d40aa815b0de233945d442ef8c0218743cb85f3122e2d7c59d9201212a497491782bba08a46aa0cdd1e315a6240c7fb8aea82532a4430091e31eb632447ae87970f2a1e841db86fd0de61ac457182911322377c6a182b9056a060c0d7825d024204a45b881b1061a066c0ad8d1524024254837922e825304d42f98917167604ec2478b3f24ba12cc59e41219eb61e843588c911eba0edc3cb8bab126e2d0c8d78b71061a153c116819b2011042e017812915222b8c1488d43021603ec16f8ca71c6a0484099418985e64252094ca9103120aec09482ef0522126c77987970dfa3d048b442ef9682407c2208b3c857706242298aeb203e11045734189952218040a98ae302520aec0c482ef1682323c30e901f093e128c3cb8b3d167e1bf424a8d7319a10bbe0a981b083130a4430086310c6606241788849108e2d04647861d1a86407c24f84a309521e5c3ca8b3d167e1bf439d86f3092a33448bb82b5026a0bbc0d781110d4a32c419e8e06857749bc0d88b4282532b8c0178301152204a424c8651144604fc0044129893203ec279402f805e04a45e78bdb153e2bcc2fa85670576))))) (q (q (q (ReplayFast.packedGroup 6 0x11ea3facd1d10d5084e0a88213215a14c47ca8baa8f5b040440e44818202107c300861d0f3a19c43cb86fd0c36357424d8455135e025409a8fe109011b5e0cf916c8c43315c244896c826f04dc0808f910c0218743ca8ef508ce428c692906320522fba233c6010ac6425c34d90db067607242418466826f18040a8813703e60544300813717de180430e87970dfa18847f081350745188624d8d470202180430e87951dea100419d909720522c8a28bc6010c3a1e743488be30a2e1fd22f0ca831495145e5f181e7138d13566bc87ad04a9120657d8b03141e0e64776430b86161b5a0f9cafd15d229120a8c60103e60544883848108a618743cb84d51466145c2f08849235d17865b38a270ef626d228bc929217e231a243c487123d1356300861d03b215c448c84d509ce143c19d8b49091e32545b986e123a113563ce869115ae2dcc87b89b6869b07643e48d93054e0d1c1a683bc8903180426a8151220e116c30e87970dfa07cc28b90ad21da14c419d81d503b207dc54c85e116ca18842408a288c431cec7ba86fd1e5e3cfc24188db1202327c48f45178c0218743ce86910f2e249456c86211452159428b46218c0218743ca87430f3a1a44310848f15d634942158a2e95d710ac5a34ad98c0218743cb873b1ef6213c56b8b5b16de123c20a8f2701d20a3c6554ad783b21e7434887970e761804310848f1e7e246e672833b01d2246c77b4925918e2c2c492492189c21d7c13b8f17051e447a48ecce91a49213e8a08aea89ab114c0a8c1f30c0217cc30e87970f3a1e543cf86910e8605444278b5f09aa2dac48e8d250aca28cc46d8a27192a10ac19d90ad168d24768019083124113560f986010c3a05444278b5f0f3a1a4426a86e1123a47445b9491d83b243b45b78b0b136d1b6e19d8ea889ab05440f98601109e2d7c26a86db20de349236dc1d916be18743cb873b123a32ac2f68ce90db63bda48ecb5f0c3a1e5c39d80e919ca33a226ac1510ae207640f986010c3a1e5c4278b5f0f2a1d0c3ce86910e7643b426a8621192a339419d80e90a1e246e2f68caa8c432d8c31089b4909f0404850884f103a3492427c41f211d207626b841f883e1f240ec881d19563e741a783bc82a318040a8884f0c3a1e5c3af891b167a2db46618b5a923707cc4278b5f0c02054430e87950e862b5c6928563170e42045b0484f8c0207cc080891b1f22213a48dd0af195a0cec84b8f36909f419c692415182a207cc30085f30c3a1e5c3ce869108aa246c4278b7316d607642b889b7247e43da427cb5f0c0218743ce86910f2e1cec427907b0e762d7c26b884f8f9207644278cab0bda0a6478d484f81d203fc0798ce5109d246e5af860105de423c0b142ef8f922eba0b1c4d71a4905460f986010be618743cb845516be05442ed856305de2e1a0a8cb4b0c0211545af891b0c3a1e5c39d891d17063b2c0b184a502a124765af86010c3a1e5c3ca85f3166a33a248dc61d0f2a1e5c2f9891d12462cd448d44d5923a246c215892489030b9c56c41f38c023384883845301f6126422d861d0f2e1bf40bc861b012a34c4890906f03e612043168499012a15c40ec8cab0c86021c8fe902d1e1a17bc26a832b22a507ce0f98d24a20f180488391150c3a1e5c3af8b5119862ce2890cce109321804319861d0f2e1cec890912301f605e4716849923de32ac0438ea90bde17a414b833b159e381420984d522a64502891c4530c36116c04a8fe316cd44866708453222a2b5e56b8b50a22b116c670510799c2114c5a450fb8f9207648f78cab0bda3c6e14b87f31ded213e2b8884f171e3c6c87d8b67136a14d43058b6299c333845a74ad796922b5c59c4ce18c0218743ca8ce1169544066728b4a826f1a6c09b9096a1ef182c5b74f7b8c5a12447bd4a518b8229424c9c993044e26b241acd5d106942fe3bd88da9a0b139c68250b5915626043ef4d5d9aba351c1a48a609617079c8d64a2d86920ef2310c4e50c41041629f809481ef041407b8b8e9423426c58582f121b5080e1018ea6906b45ac08388351ab9066e5be81cd11be066c51e43238ade0a0c01eccb7049d004e30090971de61e5c2f984e104ee0c8c3ca85630026104483690da80273bcc3cb87711146180484b869b007a13842b18a2d21b6004c40c81cd142128ce2b28561146542a62b09222a11f1594512507b9a4a47442b28a32a0df15845ab506d85e20bdc5074e2d944a2c561798ad48c3f2c5459c42138c0238b430f40139de61e5437987970dfa18042f982911fc2219c10992150572035c009442b87e218042154bf39de61e5c39d860123a23cbc5f9502d8f9215c428585ed20ad3bbe2b28a008fcf1f9c7fa82f11425238617c82f711c1145e8168eee885713947938517056610aa82bd0ff230541163e491ef1e3523be17c82f111dd235e17c82f711ad2dae514891d16d6410e2b290569b43356450e4d4d9b42250a40ec81d1d523bdc2f6917c8f130bc46a6475b8ca21d6a05fc0bf0f11344e1408d128b9b17345a2cd471689302629f8c089f37062c7cd441b804a106a6eec06b1bb90b0e2f9904281c30b0c070503f8bea15f27b8c0531ee10c2e319830a8b9317248fd425989163492003c259000d1dd60c08774a06b064c8eb49a9852a26a220fc7c9083d3aa63e48ea894c3298408140b1a06a) (q (ReplayFast.packedGroup 6 0x287411e89ac87474014300907507463494215cbe50916301a1d1d075200a03ec300861d0f421ac43cb86fd0d76436c85d8cad22b20cec1d180791a0e04d44c98fe1047a287220bc61d207a40fa1adc601002618743d086b10f2a1bcc77a87970dfa24441488fe11dd626947ae8f4920a20adc12b80bb076e1ba210bc0130c02084c30e87970f421bf435882170ae207648348b00842f004c10b82130c0218743cb86fd1296105c7da8ff3180e3dec1ad8bfc882f084c0098217082e252c17c8d151fe9105e4a584530c0218743d086b1246e301a1adc5e116010aee64b830a84b31d7c39d84f50baa105a10bc0130426180430e879701f61bf410b8e0d026a3f84580421784b2108c00982130c0218743cb87950de61bf41128b0105223f8477591571a860aec10b42598c0218743ca8ef50026301c8148bf08427004c5aa41e59af236ea0cdc0e901fe03cc36d841882c7348c7ba80e90676330209bc48f090d042e3d78bea81af3d742a78dde802704dc22381370c02058c77987a10d62035c00984d7088241c4692856521c648dc46f401381ae058c77987a10d6204dc220801320da11ec0b180d7026e11040098ef30f2a1bcc211856521c643ac85e8a0f13160a44798810b1556322469e410b9de61e5c37e856521d6283c7f0916d06b6350c1f9871481af058c77987a10d621e5c37e80d7021615c40ec9069120a3fcc57d410b81ae058c77987a10d621804085819b20e23494831923720a9066e77987a10d6204042338947246e300a085cf9101af04dc0b18ef30f421ac43cb873b0dfa186c22080fb01ae15c40ec81f3195641a42f68ef706762bd47ba8af881af058c09b84410216066c77987a10d621e5437987970dfa108c3008213180621bc4e68afd04b20a447f0916d191e07941ad830d094e350c06b86f08427158c84b8259089644920cdd09b17be2ee486d410b826e058c300810b05e22bf20b1c163211e04dc30084410426066c5a442139c5a058e0b181d904264284300842b1a4a26cc83790ed16a6350456a442b9f22084e09b81630c02186c22081d901f60ab42f6861d1dee1e5c19d81f30e762d247ba8b4c83e7076407d82ad0bd243ec2b884950c86025432b419b84b22d3a0b1cb51026e1104300844b0c3e2d22085c4410c3621f4225810a82a3040420f413782a21204109819b02c604dc24786010c3a1e8435881f31fc6170446941f39fc623aa09bc21302c604dc7f18a5282c7066c0b1848103e604dc32884830c5e186c658862d1a75066e109848102a2066c85e85168337058c1098481026e0544300861d0f2a1d0c3ce86910f2e1cec0cd85170aca28fc797842b067642b452345178c023ffc692419ba1d623846924163890204dc0b1862f042618040a8861d0f2e2af40cd869a82c7084c240860120ea058a109c481026e0544109851715e6180430e87970dfa15c43d086b103b241a439d903d0dc217cc1858b1721522422370c6012462247228bc151042607640f981370dc243b4300861d0f2e1bf42b887a10d620764834873b0a2e0c2c57b421383e6084c3708481026e2bca370c4830ca200242a8c301027d084e24081f3026e18040a8861d0f2e1e541098fb51a4a0be42a886e11fc625e2370c5f3166a25022a8c6011f6a3494240813719d1084e300861d0f2e1bf47bd82131ca2436c82a855117f2178609d8fe0890305440f980fb0f6634c430d848108b6025436b8fe30bc11b5e0ec91ef010e47f41948ea889030544300861d0f2e1bf40f980fb093205cc09a8fe1026e186c2408afc8aa3158c57e4481a12e2ae422d802e86170764185435b8c0217cc1ad42138c0218743ca87970be6158c86d8ce9166a1b820f9c13702a218040f9821320e2154426b84811a49154683886010c3a1e8435887950e861e7434887970e761bf40ec857120d215448e88af715ea2c0c876842b15fd15460ec8ce90dc20c2e48d8f2e842707cc09b860102a218743d086b104260c2c240847ba1b6386440c841b08f6180430e87970dfa186c3e880950a7e286c87f8ba9171e0e1c65444818c0218743cb85f30aca43ac51f8a0f07e20d6e433855124290c2e10981510c6218cc3f382f705e2180430e87951dea40a450b421381f607cc09b860102a218743d086b10f2e1bf430d81d921f615c465590690bda143c19d809504260c2c317881915263f0c1cc8afa861718046928bf32461084e30e87970e7618c4319821307320c2c58b8f2f1f45084e5848f2f162107ce09b81510c02084c83a801320e2058a009d07503e603ec300861d0f2e17cc270869b03920ab4147801304ee0fc44fe90db103244ac51e4213826e0544300821320e20d6c72890db15fa418c36b905486b7158c7c88d24842704dc30081510c3a1e5c37e85f301f60d6c1098afd1fc2219c09a81730906436c5088551248e2fba109c0fb0c0218743d086b10f2e1bf43ca8563212e1a6c6928e190392206483b886d055a0a3c208821308f71e6454942138ade084c8348ab915c90d6e0a882f115fa054409b860105e218cc30e87950f2e17cc57a8b3515ed084e14b85e30bde15bc8e58087077a084c127835b19ed084e316914e826f114c0a88601026e12043d68101083e084c692856521c6237c36b8a0e84270544300861d026e12043d68101083e1e843588213152a) (ReplayFast.packedGroup 6 0x3ca20adc15b127509de0ac82df0b2616944b7895512be25cc63b84e50c1217dc1f88d710d963ca413b8627051e395a2d2c59302b20b7c2f085a50aee3afa2f0c59302b2193c16f85fd1ffa16942f085771da63b441e984a51261178691e831c8b4b258c25285e082b3335c30f815905be183c3278c051eda3ff42cb85a5025a0c7421c923d057e481c3db926b196e0b9474f86d7236a15dc6e68ec706de3b4236bcc45095631720acccd705be183c6028f6d1ffa165c0ac86d7055204b421c92068daf17bc65b82bf05ca3a7c251872482b33ff42cb8f6d05be3014307864f0b4a04b418e843904c648f415f836506660b948a78e9f187e15841e981588b4b0b7c2d246cb85be3b5230fc64f05be187c2f182a90d672b9c34dcffd06d5187e32782df0c56151c32782df063a0aec2d28d930ae2076413f87610bff43a483c45fd9eda335a2f0c8fd12c625fc489895b05220fc427285f70df505660ac8e6882b725e44b1895b185e424a0accd691c9e05640ad8cc68b93393c0ab8df48b4b193c66b8219063916161b78e648a2f17d48a543f98a2e0fe227ac0e909e9145e22f8c1889eb00fc61c848f19250fe65aa8201183108661578c05191a1b2a100c457089a193c16f82011ace359422e85e3055203a418e841f06e20864927841686e32ed45d6873d1789086632782df063a098c22e83708403113422e822d040208645e28939176a2f5c90f8bcb0ace181457782f507f111ee1f88cdf1925119e116835b188630b463a8fc718dd0866100845d089a193c16f821908ce462a10cc20108ba08b422682df08f60aa415782990392086404d8c1707a6310c6168c6f0ace121e19f91171ff508660d5821909030474099447b88ba113432782df08cf03a418e826306e2107e63d8c510e7a30da1b8c2df06e20e8e2268fb506b50dc661683a318dd0d6e1e985a50f061e0477a9029183e223462442018c4e14cc1ad820117ae2a6c5e885d713890d6e16f918523160a540ea812303f20b3a100c45d05be0804905809b06b6305a100c533089a193c16f831d040215c420b42018a660b7c0fe812d089a0dc45668c8313ea079c1008dbb06de451474543718c9e0b7c18e845d045a113423389ef13b227841e9841f06e20cec6c8446788ba0d6c100c64f05be0c7429981fd025a1174226841f07ce39ec6e482011d1d107e29981d9082f0a2c050836a880f234417a89ac86170c2c63743a3867e0f9c1a88ec306b70f4c603432386b60bd44b8832312d10d6e5928b1d0647128c4be430b8bee1614347833f09ea175465f42bb863a486c18c40fd891e158407e423d91be1224520422795f212244824213969a122448c41f3880e308c2448956833712244a24163919a12244f241298c5e1554846839722f503f62e48d24802703f40098aac81fb03f422381290336004c5c681628253058c241812901fa03ec0bc8d310dae084c0098a89140207cc557421382c6066c09480fd0026186c22d80951719058e00981290336084c0b1823d1dde2a846ad8aa282c7089c0b1830b154617fc15d430b9566119c896422783b243b42fe8aa10c3a1e5c39d830b1545084e09480fd0026186c24c80fb02f234c422d80950dae432c53a8ff483e709c4642419b88a603f20b1c561155d04a600980fd0252114c5c68013155203ec07e80130252114c544848302e604d4270862f0bf6187477f87970f2a072437e82ad051e10448b48a7a81fb004c1d1816309062f1c5df835b0fea03f4113416380260e8c20b82130c363fd47ad855f0ac23bbc3cb8aaf1542076439d819b055a43440b185ed0646472c5528ef703e61ed2109cf5b0026107c109446795160be447b441f8f2e1cec20b83a30026186c53a857103b2107c1788a7b02c607cc53f441f80262a2220bc4170746004c0a88eef1fe9105e1d18013082e054411e4417802603f420f8a748747004c0948bc7177e110407e8aa30bfe0d6c656833b212e2aa21adcf8d154d08f646b88f0842723bc54441298426004c0948ff48427004c54482f114f104a62b18aa88027084c09480130c022d5430e87970dfa08f42298d14847b120c07d8b01042f45fc0b94129802604a450c8216845b2564245848f12e1085e10b80130252249c300823d0c3a1e5c3d086fd0d62436c6d090e31dd60c3c186819f045a23a211ec1290026085c5188d2d047904a6009812901f6084c24187a7085642ec113c5cd1f3a2f32109c21700262b7410986010c3a1e8435887970dfa436c6d08eeb061a08b45244213842e004c56e8601146234b46924129842e004c1138129042641d41d1845308ce123c1ad43a38026085c113823d924e436a113c1290c02084c30e87970dfa004c24c80fb02e604d47f08b290426180430e87970dfa03ec094849902e604d47f087b300f21aec10b8013047904a630082130c3a1e84358821700260e8c094897714d631bc0cf831113e504a649386010c3a1e8435887950de61e5c37e847b082e42e4231848105223f847759157061e0adc6c7815b01a623a40a182270b821acc8428128890324442468b2488f715ac5d38ff714c9105e4938601082d0e8e30082130c3a1e8435887970dfa085c00980fb200a0e8c5948a6b1fc23bac1868135045a349424181728747085c00983a30425119e300861d0f421ac452889d8847b))) (q (q (ReplayFast.packedGroup 6 0x2d402d80971c36393c09ec3db0e623e848d391491be1016e05a851f0d821b147d08665234e017409e803307b63b0a005c03d0502013412480f31a2616ec2d585b301fa0afc0028c650016042c02d81b585be194c18c826108c1042e67982fe80b703f401e85ab0b76344c140804d049216cc15f800518ca323410e82df0b360c2402bcded08c21304268810b00ae016c23e821f036a37346ce8ee1045906d66cc8db51b663b84059866c80b70c2c1ab81b506de3b047138ec71c960ed402d41b584b217244a5410b8216154c6d78d9b036a36a2085ce8b06de3a3a005cc8d054600f4140821d05be166c08b810b02460ac415f8ded06120b3c30a836b07561184260800b05160c8c1abc5851cd10c8e185832306de389c02d8e4a8647393c71485c91f110c2e6f8836f1be90a2e02b847d043e0a2c1168da31b4e36cc0598666851711f46cc8d971b2a367c05e86668017002c6d78d9b1b4a36a4057867c801711fc2d0800b1cbe0dbc730400b815a00b428f86c10d8a3f4c332828b074e055c70e8e231c4a002c710428b9c723c4c71d42498a0a0922130cfd50316362c632422d815e3e7a10fc25d04c2370a07ec2df007a194c29b80fd230a1acc157420185be38d207ec03d05be194c18e803d0a7a03f416f82010c4e09fc90181bd0efd080601e853d0a6e03f402681df004e0da207ec2df1c6a00f601e82df01fa492c15e80c702eb490c15740fd807a118416f85fc807b05d48c28c7d194e03fc100803d1102374a01ec20102ea329c074918501fa087c01e8939176a2eb454d848f07e21834339828b17b1087e0ba8c7d0bda46e4116403d98fa0a5c2f185e9194e461410f85030079080616f81750616461410081e108c10c2e0ba8ca701d231f42f6918501fa3bdc116854d043e0a2e22e8370845b05d463e82970bc60b7c8c280fd1aca34547da81f71cfa27dc4ec84071f5a496a10fc5ef0a9a335c11f82df0c9e0c741318cd701fa1174074841f1eda0afc172821f0ace0e8c637421f845a0d6c6168c6f06460c2a0bac17505be087c100846124960a2c05087b6849343d41ab421f82ea07641a8420181fa08020bac2df01fa05d41fc861b08c2492c64c85e101d2087c14580cb04ee24e45da8e491759087e16f83f90c3611849258175043e17cc07e81d904923ed444e84d90922105c5778939176a2ef4233c2f51c11105e16f827687f30b7c07e83f9082e260c6298c3908c2430453883f119320bec27a85e0882f05d416f864f1ace105c18e43f9839203f40ec83f913062f646298c3918fe3f7c247848687f307640ba82df01fa193c22e8d671aca178c7a180e9063a098c1b8841f1f6a119a0bac2df01fa05d48d48d931a2a42f47dd8ff484ff0b7c8c582952336048c16741bd99e649320bac0fd06120fe201ed0790096474c01e879282b3148490340fd82b20b7c07e86cb05be186c15e827e81fb06f416f8175055e03a415382970f1605640fb8e7d09fe493c07e44ff82b205d40de82df055e03fc15382970f16186c18484ff03ee39f4230835123a63eb464c8e711bf6374411f81391ca913fe16f827fa49611820dec2df02ea1e2c0ac91a9037a492c32a827f057503f64c38b7d09fe267c4cd80fd118506f630d846082eb05d40ec82df02b2186c23081bd03c3195415d41bd82ea076416f81590c36118464c85e101e6492c14581e103ba02840ea81bd06d507860ba82df02b2186c2308c9903b2492c145809f03c20c1a27fc601217a261c69241e182ea076416f81590c3611849258c990516032c85e854b03ba1784079809d171e048c151865503aa072430a82cf19fa078425f84db090613fc4c38ff489ff492c131902e82eb05648d482df0c3611849258c99191a178402684ff03be09f4013817506d113fe16f861b08c2492c8d4821f044a09241a884d91b9637dc13b8d32837b02748ca8b8f037a18e427f41bd8c2a18220bac1df0516009c0de80a119ea05d2365c78b00830abc020868180ca027c06383071ad5187e3d18f1d240d182614a92590f463c722ffc5210f4517f632784e59a7e13922f0c2a90b4b038409945a19bce0dbc6f245539b7236fa28fc0b5034913ee0278051055d139609682ae88f33b9c75285531dc909de7678dcb06de3b1212cced11d92154c74e42198d021ce20acc15908ba326416f924b04ee09645db893d176215dc30283f10432123c23c864684b3056413b856108ba326416f924b04c6096427d84e512c913ee22e8c9905be492c10c80e902ba2fa413f8bf507e215849048c9284b3098c16184fb04b225944bd83f10aee181432389210f71096610c848f01d209646a88415189a1ce42bb90c284b315842e883f1189a0cfc12c8f2889f7158461084e58aee1814675427788ba326416f924b17b6261462a8c3b04320fc424780e9082a1cfc39c868f023e4004302827719020b7c925826304fe29cc27291850392403459b44e594e62b441738b3684ff0b7c6c9857103b209fc3da85fe84ef0cfc13b84fb051e484a0acc15908c109de270851e82b3193c16f8159230a462c14a86111eca048c0adccf9059d056616f815904ee359c2998fe702b6139447c895512be25b430385f707e2248479444e589ca0f4c2bb85a10f023bd48438951202e2582272c8f3126224bc481921f126e181c1f884e1242a) (ReplayFast.packedGroup 6 0x14365268c151832274c5ac86a91609141604f90d489ff23b40e6897a89f70be483544f585863c145ac447fa0c22e4c830847e846b0bdc11a8d390b8113b607980ff005108de137823689cb446c78b431d891628f2024c08d1a36012218cd10b01f60b7c6538299063a0c643c6904a8093012456f44db874e2b8448a906b164d121e92482f3201511fe1378a3487fb278c86e89da827731cc4bd8acb18c600fc09d83fd171511f629a91ba8853381c6e741b5836a0bec17a8a0e880f0a042b7800503b210a429f82c90f6a14421dccab1160a253c60a8b59077230020fdc1fb1f9246fa1fec19f1ead0c9620389e2861743041858c5324a230e2185d0c1061629341fe83251869107e51081cd1659105e0ea83c4880f49444ed440598e625ec0cf8b8a87fb09bc2ba85a30f061e143b886cf21ae182c54243ab875627421fcc4d711da28d48358a68878b2e3c48743b982761e221dacf390c410eae2b4898a874f0e9c49582f515c10c962b485f70b5e1a1c9288c4f1632435c629426184c2494a0a4c3251afa05221d3c2f905e224520e1c5cf03850e9613190b6874736143ad4371a0ba306213fc013182108b6116827f14690d8e5ec858317a909fe116827e86b71254680435780262e445478a3505ce2b82191c57718310bfe19182fe869f0d3c51642db85b62c12191c2f305ee2b82185cc3b24a2315217fca2105e228d216dcb59156229347a28c1884a718b46f042298452094c640428ba0da38b213fc2f911d9094e2b38c1a849f094c127426184c209fc61842859a56201a13fc33f1821098619f8be884b32114408424d9dd22e92124c39305ca19041dc83c5074108b617d82f7125508a62b38c10843f31e42528c4e83ef12345fb41c38bea410209ec2291d05010602085690ace2912020cc0f0ad6292a002c2df000900f62b6850e800b00f40028041230a042e7178f54808300f402080430d010106020803c8207040c0e881d7178100f601e910b02160a8c0e1410b9b0200f207ec33f17bd00f601e8447000900f616f84390079037e06f92091229026e15187a2807b001401e918520b2001401e82951eaa016e216852680af164c07e403d800a11340e1803d027a016c01f800500ae013415180f3021634a410f809a821700140e88d8908661e8a02bc54b05be0a9c08585450bda015c28684fb1ba504f609e81c385be001421a8132827b00f402d80050386139c0fb804d054607540ec8d29027907de00282df054e070c01f80ff06c644741de8d931101070e01f805b0a9a00bc1a8805b07ce105a085c2a71cfa0a5c0fb409ba1a60f0c1b3403d80b60f9c16f810b055e00f42a58fc91d5e026c4e1403d800a0b7c08582a9055e016c01f803d03ba07644408f40807b0f9c2a683510079042e01f805b05be042c2a581c31f923abc02b924f1102016c01f810b05be03fc0e1854b1f923abc02b82a301e6001410fcb8f23c9070e2a582df054e17bc2f181c31d5e015c8798d2e80af0f9c1a8802f1f5a015c76f410b85be001407980ff02160a8c10f8075013a22048798b70843f10b47cb410b81fe0a9c14b810b232a01d4038824d1101042e1b180048137015c04d405b8ca6001410f8281050a042c8c2918b1e8e0a5430b805b0f2608b430b9185242247dc13f422d803e077c85689a880b7185c14a83fd1ada03e478c805b03be02942b685011a0a0fa4888410b8ca60b7c18c8ffd043e0a04440828505be02a4077810b249a0aba085c2df0efe087c1428281110202a401f92690ca60b7c00283090326062c8248405093a34ec63285a706a216cc219842d01fe03cc6c184ed06ce0f0c73e810a843f194c4f341bd995607642f691b8836b251c4a588df129e44ac47a41838a32479209ecd21030600a202bc9cb07a62742002c05705be17f416f8057000a24cc92582bd22c5015e002813d0c9e015a09ec0051266195402b413987760fb202bc0fb00ad001601f800481fb3b54044cbd31f5d00f613b802e80170b848ed8d64800b00f416f80050d960b7c3298d3e800b002c16f803d01fa001407f9185054e0a5c2f6921d0ca60c2471a831d06320a140fb823f011239f41a8810b9f5a39c472a8dfb02723742002c03d000a03f6329805785be178418c40058216343c01e8653054a015c00582df1c6a0c6407e8005021612cc67884da800b16d426c862d074a0012085c03d00160b7c71a8653054a0c6402b80fd05460134085813d057e431c29480050f4504f625985bd09b615b41e381df004e0d92085c5b509b20afc00240fd850a0a8c0268f671ec609f416382fd215a1e4c88e8591004202a202bc461007a194c16f800b1ace0b6c34d831880170b7c01e865309ca0b7c01e8653063a0b7c00582af054e0a648c285e9007a16cc632810b01fe0a1414080891f0e0a5c0fb85bb0b562a348ca80fd0ca6166c184846115ce12440da8ffd1ff2015c017853106d5015e194805680170b7c01e865300160c7204bd1b10bfe0dfa005c2df007a194c0058f4f05520a640de8318801700f4329800b05be301418c400b8246002a02dc04d1e3217c47a684e903bd002e01e828100160134124821d1a2632342dd85ab0b6603f416f859b0612118415f84c1000a3194268849100b62e8451b8ae3125a2e64108813b1b55016e02d8e691cce02e41d6813c80b7)) (q (ReplayFast.packedGroup 6 0x2242b981b31eba2f520d9c0890ae606cc7ae8bce836702242c98573172e181426f860b06c606cc8628eff095647c42b18bbd1ef62f121b1c54517b102262a4808905aa3b52044cb970c0a0d8c30e87970ebe02245e4860d17a102265cb860506c618743cb875f0112160c4e28bcb1f9628ec80f8c91178a12ac7bd8bbc8a8b160c2b185448c57072407346218c1e186629b8f828c1b3c5c305c1c923f1182613985770f0e43e2300ca5f04da27a21ebc4a51bf907fe48a89651bfa24aa0f6c0b500c106a61eb8321191500de0d4803703fe07b22ffcfd10bfb091c00941f787e207da128c56f050209448cb8b411f25109e1f88603094a421c3dd86cd084d17ae0e689a08bcf147468740a7814e027c2dd88288bc30eb437145cf806601748a480b51cc1172604f828c846b09b411a4529813e1eba12cccab03b217b477b40758c7601d43fd8861102214a412c88bc82373d3c02681d5023619aa2dac5330c55073e8d8836b1a1e073a2c2c1d90f1509767a785850f1506be0d7825d201103de1a580f70a1116ce2b89078823717ac2f284e90c2e0a6c08d802889d715c427581d30a1d16ae89690c50b3a3cca27fc61709fd169e2b48d272211168625284c919b240522c8c57b1e69163622580048b1748140e88cfc8b0b184483e8123099915d622f8004899b0a542664553894a18147f745158ace196227fc29d21bd0e566be8394863b0c74521424d849a306a0fbc5f519b9066e6a6819b03ed06c631681b088f312d423c44cd9ec60b3a1e6cd0911b10ba6329831884f7195418c424781ce09ec05b80fb0632352c31f8247203a35aa13dc4f1016e039c07d82df06321eac31f8a9c84132cbc1798a6c840f31f45ca8ca682c7058c24688ca816f004c27a81c9016e18c42a985f50bf63d6c77f879709c20ba205bc4f50392154c05b8585038502de18484ff044a13c427a81c90aa618bc2b18567139e3ed42fd887510e6301c556894b0aea1874431879d0f3e079c26f86d50d221a8c28a8207041215cc2c5858d016e3e4c13d83cd0952065c26644ff8aa613d40e484f120ea161427f81c28b0b13d40e48fe9143115d6140856f03a2001429c91ff1682088c128455386ae004a27fc4f5039217ec27f8eff05f61384524454599ce34443ae40f181e20ada1d2c55f0c621e543d08ef50d62191c1d2830c8a1b067c6bb44ff8bf6252c464908b11bd13d68fc80e70025136e51e848f11bd066e242819a88cb076481644438bde42ca21ec2f1241d107e05e89be880b0a0450543fd8c0a44f2073cd8102760ff47da8f5b0f2e039c2f9803f05be329c63e829706ae093c8798263080a44141744405a0e217cc202424f849e41e2202c94d230e2c0a1fec0e719da0a04329856f0b8636042f38e59194d0fe614087128387070c69240e7a30a039a1a7c25b228d06d60da89cc81cf220430d8ca701f6039a192c62d1a3a0ffc8c6430b959e2a5a08dc11b1ef101fe059807e85d328644a591871601093e023824e85b734b451240f78bd603dc8db42d985b2492a160c2c10e8d0a860cf8b3884c30014009424f8446093a09dc13b04c2001416f834c84c347e4009413b82763f448b182df002504ee8fc813a843f19448f041cf8fca170a09dc0ff0c36039a07fc8810025039e07380ff027506d62b5898a8277004c09d8005036a073c1b0821e839f283c17d8904836b06d42fd90751a4a073c1308b8d08762efa130c5fb1a4a120c7ad87970dfa2644648813508ca127c6688fb3047a422c21e8c26839f110c91d41b59eb61e542fd88e5036a41d4692413b930e04ec01f8b7c836b2cec57e8abd102e2aa209dcf5b0f2e273484a898a81ff039c0098441039e04ec0da80ff043e3fd45c68d411ac1087e2438d4111cd03fe00280ff217906d62fd861d0f3a1a443cb80e7002611040e7813b0be605240da85db090e3eec58588e6839f00142148c7c836b0014221907082933564507413b96fa261c0028ff5075603fe50d8c7c81cf06d4073813b01fe052406f82c30e3e057458286350cea001489c8297194e0d5c27689d315623cc47f7835d043d0526180814908b6057406f82c30e3e18d4357828f06a209840e78eb507fa13fc1508e0f083e0ba40aa8e6a827700fc07381b501fe0a3c09d8453214d04ee38f913901be114c16d85f515962cb45c5813b080a1b9216dc6351fde136c357849f18821b6417440e7836a037c07f834f02ba039c0028ca70852286c07490c106160c92073c1b5069e43340ae80e701be18d435782da869f03fc2f685ef069e143c320925486af116c00241b586ae004c27a83f90bf606d227ac00508b641c21fcc0ff05320a5c2f68013000a0b7c3f98a1b0a1e0aee31e82ba8773413c73c4357807e004a156cd41140103fe42380fe84ff061c35640ff81fe0ab45f0827f18fa0d5c180814908b60d44130812f1d690d5e180815d01be43b4144847f2182355c31a86af1e0a0d5a13fcc7d002506d683a8d25036a261a0e7c35104c239fa0a4c14916b103fe07f8c7d04fe004c286414982ba1c7c26b82c307f103fe63e861907720ab40a483010026073c86880ff0a210526316814887f3274c1fc826d09e9073e144859308fe073c75843b998fa004c1dc89d28a5309b474c447f88fe27e228fc9890aca26f228cc2cf0246229a288cb8f19f9) (ReplayFast.packedGroup 6 0x5160bf8e8901c2387a03fc16100fd036e2318f8b1d1903366dd804f234e07b46f180c31d5d02661bc8e9280ff0264705405f9cb638da000c001014234d4749842f07020564677400180be0002031c381086610b4790405f9d22003474784c71cb90006748800100be3a3419880631bc6030c03f40639d22000402f8e8d0662018c6dd80c700ff3a1412d8fdb1d29018e0068e8f075e013c0558751009e469a02fc00d1d1e0ebc02780630e621cbc7d0871919b63fc402f8e850186031c0d88de280bf013c0068e8f1a6a096c12b8e891d2a3a0402f8de31ebe39cc0dc80db1d1614b4028807f1b760334088c1451cb9036e7c58fd908c611ac0a98f9b1c6d0336050809d06520dec01483671e4a149406e407fa2ce3df202fc0c11b763a4c74a804f001a3a3c2968e8b0066017c190839d068608142724063809e003474780ab07a900060068e8f1d220ebc0008de30182030c74280631b7639740068e8f009e02ac02987310e5a3e843ba800300b9018e027800d1d1e02ac1ed80bf0b363a540668e92800300347478e91075e013c05580690002387c02a81871e15000672e8069001a3a3c74883af009e036c21181110eea014c0008dbb018e3a140318e8d00fe05de1128231045639cc10e8e8080c7014c6dd8063057d0446027800d1d1e02ac66240db9d220604034800d1d1e0ebc02780ab1e16013c0298dbb00c610d4432404f9d260284027851d0b31013e0068e8f0156028404e8d351d2a036c74881111d161df419487b70a26060c21184351c3e061c0bb8e850186378c72e84c70342382c0278f40834305843b4914c82ef027c04e81771bc6012c14d83071d1105de0068e8f1d2a167c12d8e91076202ac05080691afe19842c78cb707421fda088c0db1d22003474783b101560dbc6dd80c701823a146f18e5d0b3e01ec263913e81b7003474783b106da02ac7e791c31d163a341b7806f1b76031c06081271cba3a146f18e1f00f6096c02a817f1fc9032e0938e1e80f73dac0968e0a801b01ec74a80cb1d0a03246dd80c51bc600343a391670b520336050851d0b29026e20e8329223902660a981571c6e03647b9400d801a3a340d0809a801b032c74280c51bc639740648dbb00f63a5406681771c160df40918e1f0cf6196c33c8fbf005a028404e8d3506620afc6648d871e4a108c21687a91d5e044406d800d1e9a026473941a19cba01ec74a80cd015603146f180c91b7605dc705867f0cbe19e4029809f03d6074c0d0815302ae333c71b41d381963a140648dbb018a378c1348267058105de8e6867a819b06040bf8e911d12387c21883be80f701ec04dce9109a610bc394407b81963a1412d80c91b76014c0628de3005a01a472e80ab076e060483286b91fe21af47b8809b1c16058403d826d0341026e72e8181018a378c03480c9076e02ac0658e8504b63a4c1c88177013a34d402681231c3e074c211842d08661bc478c80cd013600a20e9cd3506fe46c419982a31e3d06c68d38dba82ef01a46dd802d1b6e3dc20a2cf6b1c1504a63258d5e82071ac43cc40878206051440c81291976021c1368f5b0f421ac4828858a8253021c0818145103209b43198177039248645e3830d0e161bf40944177810e040c0a2881904da10ac2c5900d023e1c3c828412982060514043842b1e8a162a081c1291526040c043881904de321421541298206186c844862d010e120c812832702ee1e5c3af8819238a10aa081ccbb20e2193c18c40fd85c2489c0024087810e0c740d88bc709064224316907101fa193c702832723b22a4c2158d370c0e15dc40c82e1000a040c794922708161dc446c9013025106c624190890c5a03f43278e05064e47641e68a9281fb32ec07e908920e2120c3178d37036646147a3918b064e07240e880f5210a06c446c40fd848e06cc193408781fa021a0bbcf5b1975021e04380131975021e043831c81fb3f448384087a11217a440c8a9301fa0c9c2b88177178e021c7a885d711b1021e0bb8bc701fa0c9c19c862d090641c47028d3710322a4c0e981db0fe6021c00d832f0616188c31290351d79076e8388633098608ba0e9c0fd064e18b424181d31c09021e043835283a717b40ec81d282ef03f4193848320e234dc14a817683a715c4314850a810f021c0ed85b282ef184419c8177028e074c29d8510867313ac62f854121d1074e0e981db0a2105de308840d03a605dc19c8cfc881b18442b8862d0caa48ac3c9854118be103486c4655803214ee04385b281fb2a4c07e83cd890634dc83892190a7607241e6458b95f6122c57a453b8c2248648818295009a162a07ec819152618cc5e380fd0987127c7008145916e2d3a07ecbc715262064180865511b213c42618edd0a7605141f383511db63b5c1e980fc89872f1c54988190c0e18bc32c87bd0ce2130c21585770b4609cc5a746599526333421544c38c5e122c2618c591691195630391548bd30c74838848323b217a466a46399e0604ea318c1d92371069e09f81a71f8a10e2306c5410009100624d81070801071e0ec81c6880f0014822840681ef025429f80f688d3181c234460b9f4e46122dac4a52072421a10dc3210436449c03e44bb9e2a12ea2c9c0050601158e30785b48a8b181c8ad82b48957139c299860f1ece43221b1d179205106ce0ec813a8113)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2018ce5d00ba3a3c05e8e910302131c03c81a302a61d8c6dd8e8f008e3a2c8a4867900c200c203cc0471d161b0435e8fa100c245246dd8383057d01ce1b682be80c33efc21780591d2101761e0800106fa0afc22383e8806b00347058035019e387c0688e3700f236343d840359d1e003470580b3006a1a7a02cc00d1c16108c21a83fb1c3d011e1959046805b000401690ab1d263a3c0168099057e3a346dd80b90982011c789872f1fe201643cd8de280b300340884047805a1c141948099218e3a548a28351027614cc1914039801a382c0c8818d1c3e397471b81550b5900b62608e8f1d1600b401c80311b7500e60bd8e8b09823a3c0068e0b07060afc746806f075a397409380bd0eb2387c6f180550ec6054c2d687170d7e1b1466d8665073a0f642bc859b21ca3a52018c00f1d1a017c15f402d9d1613047478e5d006200b46dd403187060afc0658e8b1d1e3a341d6806f017a13040068e0b000201540bf87591bc601c43b181530b5a1c5c35f86c519b61994054839d07b20f242bc8e94805b003c746845b057d003e8a482790bc1003601c80590002003c0968dbb008e378c01680ad00d2014c0188e8f09a60eec72e8e910302017474683b3064201ec71b8073001a1c9c0928fa10d1a01f40a0400d9d1a00341cd846300c2396a03ec7472472099474980a9014e3a1203dc15704350176007803900b900c601c812d1b7600c41d783ad1d22470c746405d888e0afa02cc09b1d15011e000800d0ec100e622d800e8063003c260807a801b003c26081530072378c0b58e5d1c6e05f40188e8b008e3a3c05e81a30d823e848a4800c808f00c474580391bc639740b58e3702fa003c24c81530982000469a812d1b7600cc05a81a30d823e8402e8e9306da16c468540318072378c023800f000202740008031215636ea018c0391bc639740b58e3702fa003c26081531d1e02f40d186c11f4212640008d3500b201f40f680311ce61bac64d8cbd0f1a3abc1bc869880fb0ca41b6841d223900e60a980391d1604b46dd8e5d010a38dc03980ab1d1e01f41b6832914c24772055c0391d16003c69a841d070e13641a885031d2502761ba8f95077611141f7809507d5021603c800f093240aa03fce9504b63a1201cc00f0246387c096803902a613046dd874d1d1e39740bf87531d2634340bb8e8480fb02f48d3867b1fe20e7a03dd1490d061994371406183163a22007c00f00bf0e04749404f9b763e848d380611bc63abc3c68e7c801f3974007809b1d16017c027807d1d263a3c29b844d2361017e02f800517360a84496405f825a36ec007809b1d16054c02f8e8f00f61d346f1407b809e054c0008d3502d605bc71b807b00d605f45d1812d017a00046dd8053006645248b986790cfe0c2432f81a307a21ae4135828d1d0901ee3b5835880bf000439b400f81363a2c0808461025a39746dd800f0b3601ec04d8e8b0002013c02f407b806602d4000805d0d06199402f842f0dbe3a42007c09b1d1604040968dbb0066397405a81231c3e1184211808701d201f402e86790cf63efc32e81130dba003c06a807b09e20d1420a83e70d2e3a3c3cf8ef3049901f604d8e8b0002013c09c8e8e80f71534749405f8e6e3a3a027c36f001b04b46dd400180be378c0608dbb00a6030c742807b1d2239740c0800d1d1e131c03f83af0002013c055809f010a3a0403e82431b6e07b433c867f0d06197c3328d01034a1b7c71b826b05a102160298181098e0ebc03682571f523f7420f865f1f42069413981ec80fb0214000405f80f63a4472e8181001a3a3c26383af009e02ac1ea87330cbe068c03e8e0b1cba01fc04f815302ae017a03ec00d1d1e01ec7488e5d098e0ebc02780ab006a0584894807c810b0714110407f88c601fc0428e37013a378c0ab8e5c813b01ec00085ef08c602141c986411c6e01fc0a98e5d02aa382c8e082a3052e093a042c00100fe054c294407f9cba01fc6f1800d1d1e01ec74883af009e02ac2638181013a3a2c04280a108461eda04ed1291fb101fe0068e8f00f63a441d7800101563974263807f1d1206040708423010b12c433486c5034501fe0068e8f00f63a4472e84c701863a140608dbb009e02ac0508e1f0b5a1b043628fa10cca173c06680bf1d161df428e8e9480f70004027800d015610bc72e81451f9e3a2c03d8dbb0b9e19e433f81950cbe021471b8143085e12fc03f8de31cba021471b81551c16011c0008fcf1d1601ec027800d1b76173c33c86b51d1e02742318f8b1d1a0cc41de40859f9e3a2c027800d00f636ec2e786790d6a02140008e8f013e03940a58fd701b501fe7e78e8b009e003403d8dbb0b9e19e435a80851cba0004747809f02ae01fc71b8e8d01ca052c2318f8a80f7021403d8e5c810b3f3c745804f001a3a3c0a980c7010a38dc0a98fcf1d1600042178e5d028a013c00680ab1b76173c33c867f032a197c0a1c1a309821414744846301c2050c0698e1e810b054c7e78e8b000210bc72e8145009e003474780ab02b236ec02985cf0e9a3e846f180c3010a3a1481085c51d023a341d68fdc82b3054c7e78e8b009e003474780c7818e03047428de31fb21a3433282c51d2a12ec744407b8182378c0ac842f000202ac04f8e8901c208fc70f8e370d1601ea0acc001013e054c0ab87af1c6d) (ReplayFast.packedGroup 6 0x67c60541139d6a371c1b78eb90b6e3af2032c4391ec2019202bc54300ad04464e088d5033e27c2087c9c111aa13ec4f8410988120a7427f84390a4d04165ce8567122e2b4c2338b3e81ff3f4400940fd9aa63c1207cc9c3174609bc88640f783b20a9a05ac0fd0a6646f203fc2f10dd901ce05a80f7091a054c07c807316720f4c03f8b5480e703f403940f988be03de17a80ff020a042407c8c1501ee0bd424684a50c0a043c3aa87b9099219142ce800c821f1cec8d78f2f0abe4892084c2f501fe12342cd84c1049a0ff2082c2f501fe1234252859b0982304411480e10eaa00345f48455049a132207fc48d094a16aa07cc57b21fa1eec81e8f2b084e117c07bc45517d101ce302807301ee2e7c2bd922d000a2ce207bc073091a0f4c1fe4073929201cc49640ef9a8e1002072c2f70ad61aec0b2912e81c317d438340db83a2095203dc56500f5035602f8464809f0b5c027407387a618142528072805b42b41bb802c81a30a9c067c11b09ce19aa047c2f90a190126024808e81830bdc06040cd8f9203fa065c18b1a01031e3fa808681870e3c26a40c18ad22b0a05fc1dd082d02f61718d5c810b377c323820d0ae60942016c5330ada42b40428349005902d60cf836281670b5c12e40afa2a22b1a056cce517bd02ae2b680f681530d1c41740a78b820bdc7e6870a80b307ec02c409d98be026e12781bc813314cc8dd409185c6458a042c4ab1e1d01fe2bb85b480f303e40848417181101ce2d0862f0b21018613991c6808715b410f804280bf14f408240458bee1f3a021c045008614c422d856d088e0dac050805f00e5010e03c845b008a14c4664853d008615b432885c30eb601843c8801b020a022c0d384d880f3116c02284470bcd017e0028dd4808b116c2b6865108ba111c22980850bba177c28480451e5a01e40978005038e0b5464d801323be02441318f990606053c68f805e80f3493c22d808500fe114c2b685dd0bc60cb467d865100f236141ab828723bd01e622d80850bba15b422984470ca216f425983df07ca01e203fc45308ba111c22d856d010a177c2848357002644d41e5833b012a071c11690cd00fd021604c8f8f08a6116c2b680850a123cb404c804506a6008428590e9027e0a7a04cc56d010a114c22d850b065a111c0218099027e17c415181330ada14247968651038e0a548ef80ef023902662b680850a12114c22d804506a620ac285832d088e117402181c7012a02440d385f11e221692042c45b0bca0014229856d09ce19440e391df0c86403c2594045a0be142a021c45b0ada0214021850b21ce17942f685df008a114c3c94043810a116c2b68651057a010c2e383e500c9021622d856d0a6202140f882bd074502160968131055d01fe65f8be880fb0014181407b842208d203bc5651fe901d62ef8f8080c31e44783806080e745147dc850e80c30cd4287405fa12207fa02ec2031b8d003630284a5001901660f3800080ab270489b89b080a7370403a404f88be3d3c226804f025a10e2027c78b03a2075c7a780f3052a184430f404b8ace44bc01cc70b0f3100d60fd800080631834005402d9ea246740288722803b021c782400f85be009400e8023232900362fb8fee8003397401c80351bc6013c000805303c9000601680391d1e131c05e80311d1a0ecc0c0806f001a1c5c0a98039006a378c0078e8b00021ed2006c039006a378c0078e8b0096013c0388001001a387c02a8e9504b601747424055865212e41e490c70c2614943b784371b89003601c802d1d1e131c05e818100020154742805f0b36017474a800d1fa61b047e081a4801b0034705800f1d16013c02c405d807200d46f1800f1d16012c12f805c80bf003470580cf001e3a2c01c802d1d1e131c05e80311d1a0ecc0c083d90e621ccc7e9865f229a043c0d2842305620c243db90371d11015601680391d1e131c05e80311d1a0ecc0c0806f069e015474a4059a29a108c2794055801e3a2c2968e92801f013c01c80351bc600b474784c700623a3400781e4809f00b401c8e8f098e00c4746804f1d16003c1c18dba809f0db401c80351bc600b474784c7017a0604000838d0716013c360805f034500e61be8073005a06040188e8d001a382c03080551bc602bc7b587590d121a142508fd303d6453401c405580e600c4746802d0766060403780011a6a01ec21a80591c3e3c8c02a807703dd01860188e8d00c23a2c0068e0b005a0ecc03e8de300623a341d9800d1c16000469a807b084610d470f827f09821cda03ec3211ed6449c1cd407b8e8a006c1dd807b0e6e0fac64d808a80f745c4377407989b2190c1f6864b08c101de05a81e480e7000474983bb105216ec2d4807e80c3003403083890265018621a8f9480bf054c3da402d805a3a4202ec2411d0100d60068e0b02c200d2016c05f0002003402e842f1f9e0f1c1b2833300c2125c0164061885e0f1c1b2801b001a0004032920d026501761e384d306fa0fa2023c537025100c672e80311bc60034705816100ba00d201cc0531c3e049c6dd4031878200c42178031001a00e46dd8763008e13442e28172808f00e46dd87630062003423b8173092a12dc0c98e88807301cc0188e5d001a382c01c84c108ee1a7471b403980ba3a3c0238e8b229219fc32f80311cba02f403b80010072)) (q (ReplayFast.packedGroup 6 0xe04980a7007200ac035806d0006117440689810d6e400466587fe8007029c00180c1033e03c43f740c18006029c17c802b00d601a4060898102ce1fbc24784510fd9030634a87112322029a001c0a705f201ac034806d04da000c06082390c5e059c34a87110621000e1368003014e00ac036819f019603c433b8afa81e3117401540cb88ba2092060c11f0e1e0c42001c0a705f201a4036800304e2032c06040038006072490c802a8007029c17c802b000601a403680f113a209b411986e70d2a117485a40f18056029c17c806900da334c83e887101e215ac26f911909ed03c6034806d0fe209b411980cb823e1c3c18640a78282000c3e680390f8a01a403687c304da032c31780a68197000c0a087cd00721f1409087d30bee1f0c13682f71e0a15943ee403981ea00e407880cb17be048622b802a8197050420781648073032c078806b00de01b409087770d42051401c8143091220ec657814b05f2156c437414b80560504426843f10a1050e07888688073010c07881210eee1a840a287790d5e050401c814a824300ac078806b00de01b40908145193a050c021889f08a220ec443414580d601bc44d883b195e221421d888e828701ac03788a3113220ec2288882824300ac037806d024221d464e855d1c26188443841218e9e1abc0a0806b00da0584015806f00da157409040cb819600ac07880030fae01ac037883b195e1f4c21f87d481eb03c4001806b00de03d43eb846f01971d3c35780ca81eb050407a82f505f220c2090c09910e103d624680f100560504035806f00d203d4429846f0e9e1a9c0b480e922062054090883081eb0504078898102c61ada078c14100d601b407880f5028620fc42d88bb19961c0c34a89811ef622a20a1c0f101ea0504035806d028a05540a1883082ab01ac0bb414b80d601b44208ccb10b9051607880f500de01b438087030d261a54451855d10e200ac0a0809910b222cc4c08f7b114903d6015800300de01b43ee87df01961c0434988a30aba1f64438853d237503c601c88748197000c0a0806b00da1f2c66587cc807300e4049c141109500e6037806d193a1de4357806b02ad00ae04988bf0282217c00187e305f2210c01586fd00721fe2049c0030fc6050442f8093115a260435b90010195024e0a0885f0126228402188b500da3dec3fc880f039a15ac11a409381261d3c35780cb8056210a049c0030fc61224035806f107611c444483f708762242015c14110be01ac0368cca800721fc0a0845d00060b5c00180cb00d601bc0348df302aa3932001c8330056032c07a83010aa201ac037806900da332c3578e531d4637e46ba87c102da05ac7088e6d00063b6432484750bf2345a001c06b00da332c35787c10e061a84037849f000620942379029104245bc40f4003893e01ac0368ccb0d5e1f0438186a10e02047c37f86c702a601bc3038003101a11bc814880b22de2022001c29105e2024c001806900da03040a28087098a103c07841458c6a1f1c2af8359117503d6035806f100220c442a881505e6264438186af0d421f042378f492052214c24f916f10a1032e015806b0196127c07a8145100220c440a82f3132241347a4414581ea0c040ac80cb1de2127c015806b00de01a4036814b028a332c8ba87010e0617443038ddb023e1a842398245018220848c9882c829701ac036814b0ffd03d60ac80cb1de218444ca806700d601a488180f505ae0a5490c8dd91afa3c0c7a5415981963bc4035806d02b20c0471f415980d601b416e8e3c82ab05ac88140cb819605640b5815522060b8c180806d1d3505660aa806900da37ac0be830082ab00ac7c340cb80563e1c035806d1c86032c036806b1c8e055445485770b0638fc455887120fa0c020aac06b00da375c0158cff02aa3902065c06b00da390c01585731bae01ac0368cff1c82032c0aac4c71c61032e035806f00da215457d880d1152332c2b288230ab100ae0aa802b00d201bc6ee90531bf100ae01581551bae01a40368cb902b205ec18080cb0c220e520bdc15502f500ae0ac817f060600ac0aa806b00d2376a0bfc159075105f6034806d05ba37a20bdc06900da37aa0acc62d092a47640ac415582b215bc8c98155132a192c3d2808702ca058c39c886900d601bc23784a30d421efc0bd884d1e920fcc3b3881482f701ac037846f0e9e1abc0bbc06d02ad0596035806f00da215444a8afb17be3cec665416380d601b4800816310a6332c41b41638e9201ac037846e82ab0554325815882c320fc665885a82b301ac037806d109621ec43a8c9d0ef21abc0abcccb106505560b5816d029e1cac8af402b875200aa0a7c99516ea088c107414b8ffa181c8ba41459062204c6a287e882870bd417541418aea21fa09cc4cd025f048c7a7412586063d8c165411d8bfa2f0c0928247230a462c0e480e9010e04742b585fb1eb63fd477f879705e6175439d84151fa2241a092c12505ee2c52094c56b1fe904962fd80870ad6349208ec153016e15ac08e82fb039204947fa411d82a60bec2b5822509e2070c0948087007e0472094c0b705f615ac0e181259942021a08ec2fb0ad602dc0e1908507863d6c24680870ad61e5c3d0875f0d6213dc26e812501ca42bc08e8b8481cb03941884125810e058c4f6811da13e0c9208dc94f16b2) (ReplayFast.packedGroup 6 0x1400a80128023012c5d280150021012e0028b39174a270c0d980691746010c04a8f5b0f421ac42e0804a80d3270c7ad81030f41015601c805480cb2d2409b884f0825015662f81d9037a142c27484ec805b15d4059802d00aa14f47cc830505c63af2016c53d0c9615b42df8f65089a00b4021845f03750156325803900ea00e4318403d8146029425e403983b200e2001c187000500e629f801502a2434401c85b90446466201cc53d0a7e02540a890d1007a00e414187b50b6500e62b8803d080e14f4061853102763054301853f012a010c0fe82c90f6a48a43c785c30ae601546d680651cea00e47434065982a02bc0f38a8f033e23fa02ac11100a900f601e84e909d61f24276825880332dc411180190116036a02dc64d05c6158a02bc28105b1006e1b6801a80a31cd409f404d85a638d201cc2051b79000e00187408067000c7d240278006053200fc535003e0d7c27383771cc6165a00fc0070c2a14d4273852f20920ddc29a84e7234214240df863d1f6e158c60c40078a6a007c2b984e706be0d74295837d00023b3c1b684f105620ddc1c185091d8a372c2af83a1006602e476681a906423d6c1a1879d0e36198c3388f850d06001c2d1401f89ce04ec29a836d09e2185476a852f1c5e0d7c1ae837d1b963b3c1d8837723423b140df83a100663edc65a8ecc802b0b5414a82a7002a06dc0fc80390a4600567aa82950072005400f802720fe1854165818f00f9007e00f8f4e809728e446e92351419007e00a810108c1005614a8611002a0b2c00280f1059d005601c8629002a1e2c7178439003616145ce85f503a20a54154804d0c2200e44e18005003e028c7b180470a362e8c7558cfd0be22e5c77d8051049634648f18105009611742014051803600543c58e2f0872007c0518295055201340e880391ec6146c7558b970c2233f400280470b922e8c2c28b9d0bea270c70a8643090605bc8f18056803f184414a8005025e0c0c16640158c220a540028015051241f415380051f320a5409240158036001402d801b00a22e744e18065039a184401c82951cee056c028801b000a007c39a86f9002a1dba032c01b146d016e12e80f8803f014430882950d4a0b2a00ac005003e00540388dc1100618ec0ef907280a3006c0028cd3051203e40288dc11d4d014600d800519a603e41448d55019e00146698289003603e414a82a70072184400d829503ba07542808cfd08ba12d48da8eac80730a5416a82a70072014416a82950a31014616a8e2f087201440db8039052a0014154804d01e6048c1668dc109da0ccc82d405780960412028c03905aa04e201cc03905aa0a5415486150c22185c16a801b1386001409681011d5e1184028828903b2015a028c6150c22185c00d8043011100e616a82c71d79009e2a480430a95006e002801b06523ec48f3802700720b546598dc109da04ca01cc0270036479c1948fb1052a0b5408c81150872187c02882aa804f006c01383291f620a5400282d50232340c8a286f9153d009e194802706523ec400286f91965009e1b3836503ea3d5200dc05b066a006c14a8021004e019409f8eab004a0ccc277836b014200e48d887a30c22001416a827701ba152407b856d0226073a032c05b066a0ccc00d80250042009c14a800505aa019475584ef0df20daa02dc2d501a201a43c8874501c610e414a805a80d33ec43c8874501c610e403480051b82042414a907f086e03d47a682a681eb001492240e3819200e2068cfb101a200e4050836706ca038c034810b23e901a614a8ca500d20b2a071cf61027d034614a8005087209dc07180f5023e0a542a4836906ce0294068411f9f620a5483e8369086a10b47bc40e384ee10e4071811f0a8e0da41b380a5019f033c90c411f84ee10e414a800501eb3c7c291916120fe03c60c7830281c709dc21c8fb1052a00142a5854d09ce33ec29180f701c645841448dc11b6218e423f40dd8c2214842a540d99ece0702060c0c10511032e04f903106b62662060c45703b215c48b182af0672093a053cbf517d21cf460540978eae08647fd40938bea17dc55b4017802e003a037c60116fd01b64dc898d145501ae0f3803585c600d2034c4370a4d019e8c58f68809f275422c8575160e013c2248c1c809f2d745ef804f149e09b41eb40638776018c04b403983e24902015c48d032e12a426540298aca155a001c0290f2e000a014c06b0dfa05dc01480039eb6000a014c84b00061e5c014802b10f600e412382d31c6a024a01cc0050ee21bf4037806d107a00e441382d31162182c2ae8ea10a7221c2015c0030f2e00ac0028f47036646148c581d510f6019c1e2853f01b20874722402b800606cc37e8833005600e43fe402b80d601b417982ed0522206a014c84b00521e5c00182470dfa00ac413883d007301ac03688968057000c0d988050f2e1aec2b4802b039200e43f5402b81ce000a014c84b0f2e1d7c01585670126053c033806b00de01a47a382d3052a46148c581d10392339c27b887109ba18542f880291c9a37cc0b584428053185406e83370051024e278806b00d201b47a382d3230a462c7d58de91c7a35ec0b58f6e80571e5c35d8003005606cc8c281c9100a01a40368569007208ec17987e8805700ac458403980d201b411b402b800601bc03687731eb5))) (q (q (ReplayFast.packedGroup 6 0x21e401940359eb61e843588c1716aa0bc43cc89ce805f0194035802f230a462c074803503a23d1c14a84f11f6a3d6c3cb875f039213dc26e873b182e21dc80d8c130c2a33f4691800280d701945f38fe317c90196032806b169200d4025856f00da2f7c32883e1009e2bd2036c06500d62d247e8893f1eb61e84358923515e901ae7e8804b1eb61e5477a806b00da023c2259029128101b6035848b00ca012c7ad87970e7601b2035c06523f23d6c3cb8fd100961cec0358bbb00db229c22580e9220101ae7ad87970ebe072478b894b1eb61e5c3af81c9006a012c78b856f00d619441f0804f160101ae247804b1eb61e5c39d88a7089603a46728bec80cb039c329803505020a948c5404f9eb61e84358905121323d7201ac04f149200bc01a40598626000a027c11d0083116c02540358bfe00d4260811d141e17fc01a84c1023a237c2ff803509823d6c3d086b1246a04745124035809e00d4020806511b62eec02c40658082237c7ad87a10d6217047ad8797118a2df40c440419eb61e84358879700ca01040728b7d23d5010626d806500963d6c3cb828b09e217cc2ed8a0f0abe3d6c3d086b11eba41442b9826317660102032cb49091e289402cc28b0251013e08e8a42806b113c02540319fea324424184ce80530ac402c8c148047008c8d1401d88aa012a007c2951e8e4614169827d20fd000e001800f0009000e0018b4c801f117c014400380622fe401482e300060c240078301012200b406081d9003a3a9a018c0031fa22a9401a803117fd00d62b389c90c122ff2018c9c9056200c428981e7006a00a2018cbfb0c4200a66008029001e004a017cf5b0f2e1d7c3158f16805300a4600800f048d00a65fc804f00d630047ad87970ee21bf4018802f14be31a410882e7000a00a4562806518cd01ae6008f5b207a00c42f9859b219e3f8c52e82f30afa00fc8a18c2680cb0b4c003404f97f200c4600804f163a269c3bd8a14809f2fe40018b1f1072025450d910a806306cc600402f85d2000a007cfd1000700bc22f800280170e8c00c4003801e30041718457000a0054008800b0006308c5a48953006217d4023845d185214545ef403193aa2ad40358c24800727244a18011009e0b8c0028031091e01940368003089a2da404b8b7b008e2b6c22e8b7f00e62dda001c607091e0cfc85291910e161c343af873b0d8e3fec20c841301d603b42ea85d907ea13e415b82b90396000a036c01515490196008804f067e115c002803100da113403287391dea00145b4845d20522dda036c48f0022067c28b845d18b5013e22b8005001600c44b38b7903e6013c0cf845d18ad013e0028b79002a2b042fb8c4b23221c2c38486fd1dea409c58d80931bbd0076036806e801700740a8801d0f9215c4007800b009e0154636404f809e0054005801d005a02644e88c6700d62b12027c01d069a0b8c005801d001e0bbc636400b80160054002801d001e00c460089c9154a2d3404c827315f21db45fd402f801e3002005c02f003a003c018847d009e002c2248c2b182a17dc7f6400b809e0224005404f8ac22ff2005c01d03b2003c4a98c2b009e15040058b488113007423e834d005e003c01885f70bb61e0c045854113d630542bd85a304e60222045c57103b2027200ec00f1802117c00e404f809e307455a8c8708b22f7a017cfb317b9007600e800f17fe00bc600405b8602355a017c005169a0014036801d051227240178f3d17f500be008853300b60f9c8d98eb2803b003c0168c00801f00742fd800f047a35cc7d982270c3a1e84358842117ba00fc109400f801e00c47fa400f803a433c025801d005e13d40ee828503aa0f14007801d011600ba00ec0a3002a116c00e40a3836600c405b8ac116363d740af8ddf01262cec7fa40938a9e318200ec1b3012602dc5608c57003a001480f844b1879024e049803117ee14344a1409380622f0c0438ff500e22d32045c1b3008627247ad87a10d62250c0458a2b246e296a045c5c11699022616f8b8080fb117c00a4031a3e6022c17a8adb006215d4590403181160bd40188b1b23e62b6c04480b7230a01f458e408ba3e600c448f89670aea25ac05b8f5b230a1e5c0e4875f1e2e25a2018d1f3011606cc0ec809305ea247c018896a81272b6c0188b208117022447182f51429022617982fb121501f67ad87970ebe072478b8b1b0366285203bc2f300ed01c68c281d900e101d61698015062e0bf47ae83dd231d01c61698e351f6900be5fc856b1481007615880128023004422e8015000a2ce4044802f126a0be400e8075138601c45d182731bfe2f12038c621002100be03a801100e20224045807d005e270c0308afa805f00bc043408b802217d42fb8b9d017a2f7a044c9c300ea00441718047174609cc0448309242e01d400882e3008e0bc418490110b920c141cc8eb8811301f403a801108ae0b8c4e18087008e2e8c13980fd1e0a02d490f401d81122e8c03e80750116028c4e182730022026422b80930039028e1788a76811702245d189ff04e20bdc03e830900220a2422b82e3010e03f2044c0110c4201d203ecb4300ea01f4008860f173a159c30c8ba280fb02640084075973e005400889c30a2601ac00a8a9080e318845d14069839a01ea017c457002300440028a23002a2e940d9802e8097) (ReplayFast.packedGroup 6 0x1fc37a9001095e12b405d82b5035e3baa003c007005103c60038c10814f001c05340ed800e043a075c007023502be00380ae80a7001c02940e7800e3052072c0070bd5038e003837081bf001c1d340dd800e08b206dc0072181035e00382fe81a3001c06f40cf800e11fa066c00702b9031e003871e8187001c88740c1800e433205ec007214d02e600387e0816f001c45740b5800e224a059c007111502c60038c20815b001c55f40a5800e2c62051c007188d02760038ae08133001c5c44097800e2fa2049c0071561023e0038a4c8117001c5fa4089800e2d62042c007183501e60038c0a80ef001c4a74075800e23b2039c007151d01c60038aba80df001c4f8406b800e2952032c00714d1015e0038a34809f001c582404d800e2882025c007150901060038b0e807b001c504403b800e24aa01ac007122900ce00389b08063001c4e9402f800e2962015c00713c5009e0038996804b001c4b24021800e276a00fc00712b900760038c1880370ffc001401983aa4884009c025017e0f0a005c0b90065001e009803f001606cc00e800b0032033400980070036012c09d81d51f76007c417863d0631007e00b87f2803b002c00380410096021c0098ff5003a42f200dcfe300320104043801b1eb63fd43cb86fd0292035c777401b800e004c184804100362bec00f8a1f161a012c01d8361162d007e005804115f63d6c3cb80070032021c00985f30ada098432990ed0a6242b41af821d0676408c00f8253016243bc1b089092086284a00fcf5b0f2a3bd400184a31e1215cc1b084788037002c00380190026006c130801d8ca642b4298856d1eba15cc1b08aec80370bcc7ad87951dea001c0208a67009640a41b08a56800f006402080870026002c003813b03923f2400d8261080e14fc10e801d1eb61e5c3ce87950ee21a4477a801f0042009c2b28ff505e6160c2aa90f116163c248628397093e29f4243916f0005009e04380271ab22a047fa81e7027a40ba013cd41155900860108a051a822872010cf5b0f3a1a441568b0b13f5007e523808715e23fd41798afe803b17ec57d90e3003a31d403b8a62803b495c501401b810e17cc7ad87970036176c0d9801d15f60bcc5328fe314cd00767ad879d0d22007400f8fe321c2292200fca07003e3504599401f9616281a00ec209003a2cc46198a071a9e29ba00ec77b148d006e0d990bc80333f4400581b3008200647ad8797010e17cc00d90bd0bb5006e7dd8fe31cdd00660098041001615b4329804b02760a54169918b0a7e007c2258d6f1ec6190c08b910b002e333c09180bf1f7a1274010803d0491004e02080130abe006c02580351fe9004e00581b30096004c31f8483003a14fc01380191fe9009e7ad82db0bf60e9200ec00b090606cc85e8ff50037002c00cc1b30515004e07f800b0276075403281b30096010400c801b09ae012c09d81d50366004c7fa8285150e02fa00dc0c7009d006630d8657217a190c31684d703363fd2005c01d001601ac01788e520ea3fd40178abc8017002c0178c0c8017002c7f1802f181d002e00c806b0ade006c130801307f20a0429c800a8037006402b8019005e012c1f0803115f900660178c0300de01ac00c801309ea0c6c7b48fa70809006600c806f0b36009c026801a804f112c025401b9eb61e84358879f0d4600bc00d8b13246a2d2a00dc02b091a00bc25290c51946444c26485890b0e067442b801b004d0066037856f1eb61e74348806b000e00bc0388261002623ec3298281161625d429c83e3003101c60359055005e01ac3ed806f121a01c47fa80751ca101c601791d5076a10f474b892280df01bc0358fe3005e3d6c4bc8797091a17cc7da9187165501be7ad87951dea17ec0178ccd18e101ae07f806b04f6012c0378fd1005e3d6c3ca8ef515923d2422586f680df03fc13d804b005e3f8c6378f5b0f2a3bd4017902908963122036c3192216360431b863f0bde178c54e871c806300bc0188b5080d73f441748012800f007403689a300d623240d9800705e6262a003c13b0366012c00384c1010e01bc7fa8285017e106c803800280df06cc00384c1010e0eac7fa406b805e054c035898705ea06cc4d5406b9346054c00384c1010e00bc03589d100de17ec7ad8ff50f2e1e543d086fd1dea1ac491a89bb036a01c4042899c80df001c03589d11eb61e843589235000e13040438ff5009604ec0d9806503aa0a141e280170a3d01ae003859b0982021c7fa802f139a06cc1d54007800e004c003804b002e01b409d81b303ba075406683c513a201ac4c78569007e021c8f68ff480d7005c1e282df03c1001e0178fd100d600fc8c580e9000e233c4eb858d091e3bf44ef400780d6462c0749185007e3d6c3cb873b05aa012c0ea800713520d5c4ee8087015901ae035806d805e2732035cfd1009606cc46089cb089e010c1d58b7d1fe9013e043807906964062018c65105e2013c2af803080cb077409d403588aa021a017c01d0bfa01942788fb51eb61e5c3af802f006a13dc0e484f4806b1384580402f80d601947ad87951dea40f427885f31f6a00bc2fd803500da15f4178806e80db3d6c3cb875f11720cf41a08f170bf61e5477a8411035a0a4c036806f999a2d5a036cf5b0f421ac43ca8ef51ea626948288f5d1fc60edc05d818104b6)) (q (ReplayFast.packedGroup 6 0x3be2005c00b001b005c006400b8016004600a8019001e001c220808b00ee01e464380928017001c00d8019001e03c422083cf0676005489c804f003e18bc01880110c92127c005835522b100463dc87bb0f821d7c36486b109fa00441029050803f003c1788153044a001c07884411df2022c03c803101261294814836307ae19bc148810d0f72066413485450dfa078c040401988a6001a00bc007106a110422981071a8e126c4d781790092027c39480832162008c1e781030e422b3c005401388aa001a007c0090111003600680090112031c05e80f10bea4274004800708a603b2006c0c7001203c42fa800700ae01d427d845300c9002e00d8058801300fc003c009000e16348c5835701d2029a003c093002e00c404b804f0c0e001c007800d0026034407880e10dea0a4415a81e300720b0c6a482b701a60ae43dc8f49030a409c2bf85810afa1b0c06684e3011e0384369826f039a358c1058cc70682002a00bc01901ce002400680070b360014440842905be005c1538f03057602a200cc0070af6013c003800f001a180c00c85d7007a01c417985f70b4d0066027800f001a00e4013802105e60112009c009001a0b7c0368d8101f60c640ee8d4b011a1e340338314801f02f4004827b010d003600e8007012e0024006918503b203c48c580e903923c5c3b28697001e021c7f585d10829003e0038577001200348c281d901e200e40e48f170ebe1e0c2d1826305b100360498007001a076407881c90c0e3fac00e400d8126001c009800f001209ec0068039017a01dc8e4804e801f003400c8087001200e402791c9001d006600380138b3603fc00e400f9b0201da006c5f7012d001e0428039001a007c012800f055e03a4003802100de03e4015400780120014100918511020a9c50d80f1051e009489c800706ba081a003c03901ce001c03880ad007a03940fb400f810a003400f8009000a08040078881002600640ea81dd23290066042801f004a021c004820100720b0c00c802700de00ac2a982f300650066042800d003e00240078f6700020b0c07880252272080400c806b005e00f4032903307e2129415980f70da100660078f67000203c4012801901ce02bc0038fcb19c602b200cc0250012001429c82c30402021c01c806d043a034400e8ea104222bec2a980a4801f0094004918b01d2021c100802917be019403780a300320fc4078800f082900a601280870012080401c802900d602c400c82c30aa60bcc020400f8e7e1a3c7e580e70246003a014c009231603a4012803901f2022a00cc009000a0804012918b01d2006401c80b3016e03e405a40258b1a002200fc3570011003616f80098112013c00480bd001900267e8804f0112024c006808705e2002407d8e0d026a3f8437e870b021e0c32006c00900720182004c04f003e3f4400f80150012003402582c3007202f406f80292076112c0124029801a012c1618009003e037c01c80bd08ce00a407a8447016100a61f984251925007e006804b001200d406f82c3007203c4112802900e209d400f402987e6024c05e829104ea181c01d80b91e0213840144035801a002402582c3007200d4026809900e60454234404d8072040403c80fb02e604d403f4035860204fc7bf4009801a012c16180f100720024043803516920bc407a85af020240047e880fb042e01c2025c56f00a900d62fb800d0012021c01c803506820cf408a85db00961c2c0448079246a045a025c0890b5e40042ed87b90dea002478286ed017601e4018809304d2181c14891571e923f8415b81e3094e3dda01ac01d001a002404381151df10026055865101fa0022006c0890072012c06e80bd001a0b0c018808f0bb61c2c210804e801b025c0258031007200d402180bd01ba17dc31a86af00f601cc00a8099001a112c5a54035808602f406e85f70bb61c2c01a804d00ca48d403a4035817a176c3858421062200d40cf8afa809700e408080d7009601a42b6804300a6025402f80871436415c05f91e9013604d408885f718d6352457d4069858600e402580d7006201a42ed86350e161abc03d85c1011d01ee04e805705ce0072025c04b006217dc16180b300d601045a480710ada017c14a9057003a072403d404b81ae012c034c031010e010c0478089009e03c4034801c809703047e8804a818300e42ed870b022600c42108118807300e4060409b81e647a201cc55f0186038c01c8c5f03b2035404d405580a6015208bcfd100ed04462e58bde81ef138400e40cd89ee0334047407f890a128c17880f70e96174403f4101822e1264080849b0906013c08d8111012e00c404785f72139046e5a480990bee11a408ccfd100e5044624d84830222018604b8085006217dc03041118202126424d811700f2035416184690221045e027811585e20222089cfd1007904467e88092821f02140448273006103fe2bb808480b303fc02c410b9c2e11ac7154109890a01e2008c373002104161b780108207118c7ac400385ca000a080c495000503fe249800281fb124400140ab8c5a000a031c37d00c500b601680aa80a71f2402940f9891611ea006c48b001903de2e9846c819b073401840bd819a114c05e40eb800a03aa07acbdf169213ec00f40f3828e000a03fc7b90c9100a6148860705e2176c2d78fef238e) (ReplayFast.packedGroup 4 0x382e3000e01f4003845f01b2001c005800d008e164c0018005001e000400880091d6a004c02e86ab1a050026003800b001a011c2c980031b8e10e400481051d723af403181ab05320a8c2404011800e000402380031b8e001400483b900263ad40828eb9077640441f680c50021004e003804713a200241f380051d7a179c3db86ab246500466f78ea7006e39e2007c513001e003600185931b8e002c8a291b1001a3ad2007c45f000d00360828eb880171134003400988ba001a001c009000603240054003800e35e4001809101f607c406581708007000c005c1f102e9000e003844d000e002c096845d000e1ca409386271af2001402880a1013e0e1415f920706ca179c2f787af063e000c00a800506023aec75b8ee308d6376c000810b1c0607a4719400b802a00141808ebc80130b8c003c00700160544005800f008601e400384410012129404540098016003c021800d000e11045e1913908aa19243e087bf0d621a8c075800b001e010c006800901ba02f418784cb0131003e00880db0012033c0074011800e002414480cf1786016a007c00d0012037405e8f0501110036003800b0012014c24d802d106a17345a280cf0512114c0988507042a04aa005c013001a001c00c800b0212003c078801101de013c00e833b05e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27928 : (runProg 6 (evenMask 217) (s27928,get4 s27928 0) p27928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5211 u38 38) u102 102),Z973,Z973⟩,⟨(R u121 Z2117 121),(R (R Z5730 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7030,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4548 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1223,(R (R Z5427 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4966 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2590,Z6284,Z2590,Z2590⟩,Z3594⟩,⟨⟨(R u7 Z714 7),(R Z5051 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z5630,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u63 Z2834 63),Z6628,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2187 u122 122),Z5759,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7221,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1317 90),(R (R Z5454 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2402,(R Z5996 u31 31),Z2402,Z2402⟩,⟨Z3417,(R (R Z7650 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z575 76),Z4984,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1666 1),(R Z5564 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2647 99),Z6357,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3654⟩,⟨⟨(R Z779 u12 12),(R Z5100 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1897,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1897,Z1897⟩,⟨(R (R Z2899 u52 52) u64 64),Z6748,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4411 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5260 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5794,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3207 126),Z7338,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4904 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2454,(R Z6068 u31 31),Z2454,Z2454⟩,⟨Z3471,(R Z7742 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R Z5003 u38 38) u102 102),Z620,Z620⟩,⟨Z1732,Z5591,Z1732,Z1732⟩,⟨Z2706,Z6448,Z2706,Z2706⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R Z5125 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5685,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2927,Z6817,Z2927,Z2927⟩,Z3886⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4464,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2289 108),(R Z5824 u117 117),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3321,(R Z7418 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),(R Z5519 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7834,Z3525,Z3525⟩⟩,⟨⟨Z663,Z5023,Z663,Z663⟩,⟨(R u99 Z1799 99),Z5611,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u62 Z2774 62),(R Z6528 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3778⟩,⟨⟨Z917,(R (R Z5161 u84 84) u117 117),Z917,Z917⟩,⟨Z2073,(R (R Z5711 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u121 Z2956 121),(R (R Z6937 u31 31) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4219,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5220,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2125 121),(R (R Z5735 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z7073 u31 31) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,Z4583,Z294,Z294⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5432 u38 38) u102 102),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u62 Z2358 62),(R Z5869 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,(R (R Z7588 u28 28) u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z486 90),(R Z4970 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1606,(R Z5544 u93 93),Z1606,Z1606⟩,⟨(R Z2607 u122 122),(R Z6300 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R Z5060 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1857,Z5636,Z1857,Z1857⟩,⟨(R u63 Z2840 63),Z6672,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4355 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1078,Z5238,Z1078,Z1078⟩,⟨(R Z2212 u44 44),Z5765,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),(R Z7252 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4659 u117 117),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5458 u38 38) u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u63 Z2411 63),(R Z6024 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,(R Z7689 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4988,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5573 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2656 99),Z6380,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3668⟩,⟨⟨(R u1 Z814 1),(R (R Z5108 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),Z5665,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2910,Z6766,Z2910,Z2910⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4423,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1115,Z1115⟩,⟨(R u108 Z2276 108),(R Z5803 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7353 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,Z5496,Z1388,Z1388⟩,⟨(R (R Z2475 u44 44) u64 64),Z6104,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,(R Z7754 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5007 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,(R (R Z5598 u38 38) u102 102),Z1746,Z1746⟩,⟨(R Z2716 u84 84),Z6472,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3733⟩,⟨⟨Z864,(R (R (R Z5140 u38 38) u84 84) u102 102),Z864,Z864⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5693,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2933 57),(R Z6843 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4523 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,Z5296,Z1187,Z1187⟩,⟨Z2308,(R Z5832 u117 117),Z2308,Z2308⟩,⟨Z3326,(R (R Z7448 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4933 u117 117),Z440,Z440⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5524 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 Z2541 121),Z6216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨Z677,(R Z5032 u117 117),Z677,Z677⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5617,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u62 Z2787 62),(R Z6549 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3784⟩,⟨⟨Z928,(R Z5169 u84 84),Z928,Z928⟩,⟨(R Z2078 u102 102),(R (R Z5715 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2960 121),(R Z6972 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5225 u93 93),Z1032,Z1032⟩,⟨Z2141,(R (R Z5741 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u121 Z3048 121),(R Z7139 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4615,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z5443 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z5964,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4975 u93 93) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5552 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2612 u122 122),(R (R Z6316 u31 31) u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1861 108),(R Z5648 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2857,Z6708,Z2857,Z2857⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4371 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨(R u108 Z2222 108),Z5777,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 Z3192 62),(R Z7295 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4679 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5462 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2423,Z6040,Z2423,Z2423⟩,⟨Z3443,(R Z7704 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4993,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5578 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2693,Z6404,Z2693,Z2693⟩,Z3691⟩,⟨⟨(R u1 Z825 1),(R (R Z5113 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,(R Z6782 u80 80),Z2916,Z2916⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4435,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5273 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2280 108),(R Z5811 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3304 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4917 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z5506,Z1392,Z1392⟩,⟨(R u108 Z2481 108),(R Z6136 u31 31),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3505,(R Z7762 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),Z5012,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1759 u102 102),(R (R Z5602 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2726,Z6492,Z2726,Z2726⟩,Z3756⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2038,(R Z5698 u117 117),Z2038,Z2038⟩,⟨(R u57 Z2940 57),(R Z6861 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4535 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R Z5308 u117 117),Z1197,Z1197⟩,⟨(R Z2320 u61 61),Z5840,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,(R (R Z7466 u52 52) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z462 u12 12),Z4953,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5529 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2560,(R Z6236 u80 80),Z2560,Z2560⟩,Z3550⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5038 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R Z5621 u117 117),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨(R u126 Z2816 126),(R Z6568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3803⟩,⟨⟨Z942,(R Z5176 u84 84),Z942,Z942⟩,⟨(R u57 Z2086 57),(R (R (R Z5721 u38 38) u102 102) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6993 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5229 u93 93),Z1047,Z1047⟩,⟨(R Z2162 u44 44),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3069 u127 127),(R Z7189 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4627,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5448,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z2390 126),Z5980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,(R Z7634 u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4980 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5557 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u99 Z2642 99),(R (R Z6344 u52 52) u80 80),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3635⟩,⟨⟨Z768,(R (R Z5088 u84 84) u93 93),Z768,Z768⟩,⟨Z1885,(R (R Z5655 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6716 u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,Z5251,Z1100,Z1100⟩,⟨(R u99 Z2233 99),(R Z5784 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3197 126),Z7326,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4700,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5470,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2450 u127 127),Z6056,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3456,(R (R Z7736 u28 28) u31 31),Z3456,Z3456⟩⟩,⟨⟨Z606,(R Z4998 u117 117),Z606,Z606⟩,⟨(R u65 Z1704 65),(R (R Z5587 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2698,Z6428,Z2698,Z2698⟩,Z3707⟩,⟨⟨(R u65 Z843 65),(R Z5119 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2922,Z6806,Z2922,Z2922⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5283,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2285 108),Z5818,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3317,(R Z7400 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4923 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R Z5512 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2497 108),(R Z6176 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3519,(R Z7784 u31 31),Z3519,Z3519⟩⟩,⟨⟨Z655,(R Z5017 u117 117),Z655,Z655⟩,⟨(R Z1764 u102 102),(R (R Z5606 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2743 u61 61),(R Z6500 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3762⟩,⟨⟨(R u90 Z908 90),(R (R Z5153 u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2054 u38 38),(R Z5703 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4099⟩⟩,⟨⟨⟨Z247,(R (R Z4541 u38 38) u102 102),Z247,Z247⟩,⟨Z1205,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1205,Z1205⟩,⟨Z2342,Z5845,Z2342,Z2342⟩,⟨Z3351,(R (R Z7522 u28 28) u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z476 90),Z4959,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2584 u52 52),Z6252,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3579⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5044,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 Z1847 99),Z5626,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2829,(R Z6584 u31 31),Z2829,Z2829⟩,Z3809⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5190 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2099 57),(R (R Z5726 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z7003 u31 31),Z3018,Z3018⟩,(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4208,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨(R u121 Z2119 121),(R (R Z5732 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7058 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z284,Z4567,Z284,Z284⟩,⟨Z1224,(R Z5428 u93 93),Z1224,Z1224⟩,⟨Z2348,(R Z5863 u117 117),Z2348,Z2348⟩,⟨Z3359,(R Z7576 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z483 90),(R Z4967 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2598,(R Z6288 u52 52),Z2598,Z2598⟩,Z3595⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5632,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u63 Z2836 63),Z6656,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5235,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨Z3102,Z7222,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1322 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 Z2404 63),Z6008,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,(R Z7654 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4985,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u1 Z1668 1),(R Z5566 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u99 Z2649 99),Z6360,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3661⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5660 u38 38) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6749 u80 80),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4415 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5261 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u108 Z2273 108),(R Z5798 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7340,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4906 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5484 u117 117),Z1379,Z1379⟩,⟨Z2456,Z6080,Z2456,Z2456⟩,⟨Z3472,(R Z7743 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z621,(R (R Z5004 u38 38) u102 102),Z621,Z621⟩,⟨(R Z1735 u38 38),Z5592,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2713,Z6452,Z2713,Z2713⟩,Z3716⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z5687,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2928,Z6828,Z2928,Z2928⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4471 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3322,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),Z4929,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2515 57),(R Z6196 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,Z7836,Z3528,Z3528⟩⟩,⟨⟨Z664,Z5026,Z664,Z664⟩,⟨(R u99 Z1805 99),Z5612,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u62 Z2777 62),Z6532,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩,⟨⟨Z919,(R Z5163 u84 84),Z919,Z919⟩,⟨Z2075,(R (R Z5712 u38 38) u102 102),Z2075,Z2075⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4223,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5222 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R (R Z5736 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4584,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5433,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u62 Z2360 62),Z5886,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4971 u93 93),Z493,Z493⟩,⟨Z1620,(R Z5545 u93 93),Z1620,Z1620⟩,⟨(R Z2608 u122 122),(R Z6304 u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1858 108),Z5641,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2842 63),Z6680,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3833⟩⟩,⟨⟨⟨Z35,(R Z4356 u117 117),Z35,Z35⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R (R Z2213 u35 35) u44 44),Z5766,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R Z3119 u122 122),(R Z7254 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z334,Z4663,Z334,Z334⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5459 u38 38) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u63 Z2413 63),Z6028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,(R Z7692 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z586 76),Z4989,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z5574 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2658 99),Z6392,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R (R Z5109 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨Z2911,Z6767,Z2911,Z2911⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4427 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R Z5265 u38 38) u102 102),Z1121,Z1121⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5804,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3301 126),(R Z7354 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4913 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R (R Z2477 u44 44) u64 64),Z6108,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3500,(R Z7756 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z647,(R (R (R Z5008 u38 38) u102 102) u117 117),Z647,Z647⟩,⟨Z1752,(R (R Z5599 u38 38) u102 102),Z1752,Z1752⟩,⟨(R Z2717 u84 84),Z6476,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3735⟩,⟨⟨Z868,(R (R (R Z5141 u38 38) u84 84) u102 102),Z868,Z868⟩,⟨(R u71 Z2023 71),(R Z5694 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4524 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,(R Z5299 u117 117),Z1191,Z1191⟩,⟨Z2310,(R Z5833 u117 117),Z2310,Z2310⟩,⟨Z3327,(R (R Z7453 u31 31) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z447,Z4934,Z447,Z447⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5525 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u121 Z2542 121),Z6224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩,⟨⟨Z683,Z5034,Z683,Z683⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5618,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u62 Z2790 62),(R Z6552 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3787⟩,⟨⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨(R Z2079 u102 102),(R (R Z5717 u38 38) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2961 121),(R Z6973 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4315 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,(R Z5226 u93 93),Z1041,Z1041⟩,⟨(R Z2157 u44 44),(R (R (R Z5743 u38 38) u102 102) u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3058 121),(R (R Z7143 u31 31) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4616,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1254 57),Z5444,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2380 126),Z5968,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R (R Z7595 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z518 u12 12),(R Z4976 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1637,(R Z5553 u93 93),Z1637,Z1637⟩,⟨Z2613,(R Z6328 u80 80),Z2613,Z2613⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1862 108),Z5650,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6712 u52 52),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1097,Z5244,Z1097,Z1097⟩,⟨(R u108 (R u99 Z2223 99) 108),Z5780,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u62 Z3193 62),(R (R Z7297 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,Z5464,Z1355,Z1355⟩,⟨Z2428,(R Z6044 u80 80),Z2428,Z2428⟩,⟨Z3445,(R Z7725 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4994,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5581 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2694,Z6408,Z2694,Z2694⟩,Z3692⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1992 7),Z5672,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2917,(R Z6788 u80 80),Z2917,Z2917⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),Z5274,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5812 u117 117),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u126 Z3305 126),(R Z7364 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4918 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),(R Z5509 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2485 108),Z6148,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3509,(R Z7767 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨(R Z1760 u102 102),(R (R Z5603 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2735,(R Z6493 u28 28),Z2735,Z2735⟩,Z3757⟩,⟨⟨Z897,(R (R (R Z5146 u38 38) u84 84) u102 102),Z897,Z897⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨(R u57 Z2941 57),(R Z6891 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4537 u38 38) u102 102) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,Z5310,Z1200,Z1200⟩,⟨(R Z2321 u61 61),Z5841,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,(R Z7491 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4954,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1509 62),(R Z5530 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2566,Z6240,Z2566,Z2566⟩,Z3572⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5039,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z5622,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2825,(R Z6572 u31 31),Z2825,Z2825⟩,Z3805⟩,⟨⟨Z943,(R (R Z5179 u84 84) u117 117),Z943,Z943⟩,⟨(R u57 Z2089 57),(R (R Z5722 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4327 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5230 u93 93),Z1049,Z1049⟩,⟨(R u108 Z2164 108),(R (R Z5750 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,(R Z7199 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4635 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5450 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z5984,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,(R (R Z7643 u28 28) u31 31),Z3412,Z3412⟩⟩,⟨⟨Z535,Z4981,Z535,Z535⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5560 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2643,(R Z6348 u80 80),Z2643,Z2643⟩,Z3639⟩,⟨⟨Z772,(R Z5092 u84 84),Z772,Z772⟩,⟨(R Z1893 u38 38),(R (R Z5656 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2878,Z6718,Z2878,Z2878⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4396 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R Z5254 u117 117),Z1101,Z1101⟩,⟨(R u108 Z2269 108),Z5786,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3198 126),Z7327,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4711 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1367 u31 31),Z5471,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2451 u127 127),Z6057,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3458,(R (R Z7738 u28 28) u31 31),Z3458,Z3458⟩⟩,⟨⟨Z609,Z4999,Z609,Z609⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨Z2700,Z6432,Z2700,Z2700⟩,Z3708⟩,⟨⟨(R u65 Z845 65),(R Z5121 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5681,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2923,(R Z6808 u28 28),Z2923,Z2923⟩,Z3883⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4455 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5819 u117 117),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3318,(R Z7412 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4924,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z5513 u93 93),Z1427,Z1427⟩,⟨(R Z2504 u80 80),Z6180,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3521,(R Z7788 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z656,Z5018,Z656,Z656⟩,⟨(R u99 Z1792 99),Z5608,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2744 u61 61),Z6512,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3763⟩,⟨⟨Z909,(R Z5155 u84 84),Z909,Z909⟩,⟨Z2055,Z5705,Z2055,Z2055⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6923 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4100⟩⟩,⟨⟨⟨Z268,(R (R Z4543 u38 38) u102 102),Z268,Z268⟩,⟨Z1206,(R Z5421 u93 93),Z1206,Z1206⟩,⟨Z2344,(R Z5847 u117 117),Z2344,Z2344⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4960,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1520 62),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2585,(R Z6256 u28 28),Z2585,Z2585⟩,Z3589⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨(R u99 Z1848 99),Z5627,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u63 Z2830 63),(R Z6592 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3823⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5208 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2105,(R (R Z5727 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7014 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4211 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R Z5218 u117 117),Z982,Z982⟩,⟨(R u121 Z2121 121),(R (R Z5733 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7059 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z287,(R Z4575 u117 117),Z287,Z287⟩,⟨Z1228,(R Z5429 u93 93),Z1228,Z1228⟩,⟨(R u62 Z2351 62),(R Z5864 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,(R (R (R Z4968 u38 38) u93 93) u102 102),Z484,Z484⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5540 u38 38) u93 93) u102 102),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2602,Z6292,Z2602,Z2602⟩,Z3596⟩,⟨⟨(R u7 Z720 7),Z5054,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1854 99),Z5633,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2837,Z6664,Z2837,Z2837⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4343,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5236 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2202,Z5763,Z2202,Z2202⟩,⟨Z3104,Z7226,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z326 71),Z4651,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1328 90),(R (R Z5456 u38 38) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u63 Z2407 63),Z6012,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,(R Z7685 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z580 76),Z4986,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1677 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2651 99),(R Z6364 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3663⟩,⟨⟨(R Z783 u12 12),(R (R Z5105 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5661 u38 38) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6751,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R (R Z5262 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u108 Z2274 108),Z5799,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7341 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4907 u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z5485,Z1384,Z1384⟩,⟨Z2458,Z6092,Z2458,Z2458⟩,⟨Z3475,(R (R Z7746 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨Z629,(R (R Z5005 u38 38) u102 102),Z629,Z629⟩,⟨Z1736,Z5595,Z1736,Z1736⟩,⟨(R Z2714 u84 84),(R Z6456 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3719⟩,⟨⟨(R u65 Z854 65),(R (R Z5134 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),(R Z5689 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2929,(R Z6829 u28 28),Z2929,Z2929⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4477,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1183,(R Z5294 u117 117),Z1183,Z1183⟩,⟨Z2299,(R Z5828 u117 117),Z2299,Z2299⟩,⟨Z3323,(R (R Z7445 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z5522 u93 93),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6200 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7840 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z667,Z5027,Z667,Z667⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5613 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u62 Z2781 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3782⟩,⟨⟨Z922,(R Z5165 u84 84),Z922,Z922⟩,⟨Z2076,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2076,Z2076⟩,⟨(R u121 Z2958 121),Z6963,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5223 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7132 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4604,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5439 u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u62 Z2364 62),(R Z5918 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z509,(R Z4973 u93 93),Z509,Z509⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5548 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2610 u122 122),(R Z6308 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R Z5065 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1859 108),(R Z5643 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2843 63),Z6688,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4359,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1080,Z5240,Z1080,Z1080⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5770 u117 117),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7263 u31 31) u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4667,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5460 u38 38) u102 102) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u63 Z2415 63),Z6032,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,(R Z7694 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z4991 u38 38) u102 102),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2659 99),(R Z6396 u52 52),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3689⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1981 7),(R Z5668 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,(R Z6779 u80 80),Z2913,Z2913⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4431,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R (R Z5266 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5805,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3302 126),(R Z7356 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨Z1390,(R Z5503 u117 117),Z1390,Z1390⟩,⟨(R Z2478 u64 64),(R Z6112 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3501,(R (R Z7757 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5009 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1754,(R (R Z5600 u38 38) u102 102),Z1754,Z1754⟩,⟨(R Z2718 u84 84),Z6484,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3739⟩,⟨⟨Z877,(R (R (R Z5142 u38 38) u84 84) u102 102),Z877,Z877⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨(R u57 Z2937 57),(R Z6847 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4528 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z5303 u117 117),Z1193,Z1193⟩,⟨(R Z2318 u61 61),Z5835,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,(R (R Z7455 u31 31) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z458,Z4935,Z458,Z458⟩,⟨(R Z1472 u61 61),(R Z5526 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2547 121),(R Z6228 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩,⟨⟨Z687,Z5036,Z687,Z687⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R Z6560 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3789⟩,⟨⟨Z940,(R Z5173 u84 84),Z940,Z940⟩,⟨Z2081,(R (R Z5718 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5227 u93 93),Z1044,Z1044⟩,⟨(R Z2159 u44 44),(R (R Z5745 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3059 121),Z7175,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4623,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5445,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u126 Z2384 126),(R Z5972 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),(R Z4977 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5555 u93 93) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),(R Z6332 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3620⟩,⟨⟨(R Z754 u80 80),(R Z5070 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1863,(R (R Z5653 u38 38) u102 102),Z1863,Z1863⟩,⟨(R (R Z2874 u87 87) u117 117),Z6714,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,Z5245,Z1098,Z1098⟩,⟨(R u108 (R u99 Z2224 99) 108),Z5781,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7298 u31 31) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5465,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2448 u127 127),Z6048,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3446,(R (R Z7733 u28 28) u31 31),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4995,Z599,Z599⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2695,(R Z6412 u28 28),Z2695,Z2695⟩,Z3696⟩,⟨⟨(R u1 Z828 1),(R Z5117 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1993 7),(R Z5676 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R Z6792 u80 80),Z2920,Z2920⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5275,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5814,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3306 126),(R Z7375 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4919 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u108 Z2486 108),Z6160,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3512,(R (R Z7768 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨(R Z1761 u102 102),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2740 u61 61),(R Z6496 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3759⟩,⟨⟨(R u90 Z899 90),(R Z5149 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2052 u38 38),Z5700,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),(R Z6892 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4087⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R Z5418 u93 93),Z1202,Z1202⟩,⟨Z2334,(R Z5843 u117 117),Z2334,Z2334⟩,⟨Z3339,(R Z7492 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4955 u38 38) u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2581 u52 52),Z6244,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3574⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5042,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 Z1845 99),Z5623,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2826,(R Z6577 u31 31),Z2826,Z2826⟩,Z3806⟩,⟨⟨Z958,(R (R Z5187 u84 84) u117 117),Z958,Z958⟩,⟨(R u57 Z2091 57),(R (R Z5723 u38 38) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4328 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u108 Z2177 108),Z5753,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7215,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5451,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2396 u102 102),Z5988,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3413,(R Z7647 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z545 u67 67),Z4982,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5562 u93 93) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u99 Z2645 99),Z6352,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3641⟩,⟨⟨Z773,(R Z5096 u84 84),Z773,Z773⟩,⟨(R Z1894 u38 38),(R (R Z5657 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2881,(R Z6721 u28 28),Z2881,Z2881⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4399 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R Z5258 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u108 Z2270 108),Z5790,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3201 126),(R Z7333 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4716 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨(R Z2452 u127 127),Z6060,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3469,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z615,Z5000,Z615,Z615⟩,⟨Z1720,Z5589,Z1720,Z1720⟩,⟨Z2703,Z6440,Z2703,Z2703⟩,Z3710⟩,⟨⟨(R u65 Z847 65),(R (R Z5123 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z5683 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2925,(R Z6809 u31 31),Z2925,Z2925⟩,Z3884⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4459,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5288 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5820,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3319,(R (R Z7413 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4925,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),(R (R Z5517 u93 93) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3522,(R (R Z7794 u31 31) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u99 Z1794 99),Z5609,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2745 u61 61),Z6516,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3775⟩,⟨⟨(R u90 Z910 90),(R Z5158 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2062,(R (R Z5709 u38 38) u102 102),Z2062,Z2062⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4544 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1207,(R Z5422 u93 93),Z1207,Z1207⟩,⟨Z2345,(R Z5848 u117 117),Z2345,Z2345⟩,⟨Z3353,(R (R Z7529 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),Z4963,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1585,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1585,Z1585⟩,⟨(R Z2586 u52 52),(R Z6260 u31 31),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R Z5047 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5628 u117 117),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2831,(R (R Z6596 u31 31) u52 52),Z2831,Z2831⟩,Z3824⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5209,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2112 121),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z7022,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4212 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5219,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2123 121),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7072 u28 28) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z290,Z4579,Z290,Z290⟩,⟨(R (R Z1229 u84 84) u87 87),Z5431,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 Z2354 62),Z5866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,(R Z7579 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z485 90),(R Z4969 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5543 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2605,(R Z6296 u80 80),Z2605,Z2605⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R (R Z5059 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1855 108),(R Z5634 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u63 Z2839 63),(R Z6668 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4347,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5764 u117 117),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u108 Z3105 108),(R Z7249 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4656,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5457 u38 38) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u63 Z2409 63),Z6020,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R (R Z7688 u28 28) u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4987 u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u1 Z1678 1),(R Z5570 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2655 99),(R Z6368 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3665⟩,⟨⟨Z811,(R (R Z5107 u84 84) u93 93),Z811,Z811⟩,⟨(R (R Z1922 u102 102) u117 117),Z5664,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2908,(R Z6764 u80 80),Z2908,Z2908⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4421,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5263 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5800,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7342,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4908 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1385,Z5492,Z1385,Z1385⟩,⟨Z2463,Z6100,Z2463,Z2463⟩,⟨Z3489,(R Z7747 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z632,(R (R Z5006 u38 38) u102 102),Z632,Z632⟩,⟨Z1741,Z5596,Z1741,Z1741⟩,⟨(R Z2715 u84 84),(R Z6460 u31 31),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5691,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2930,(R (R Z6839 u28 28) u31 31),Z2930,Z2930⟩,Z4056⟩⟩,⟨⟨⟨Z194,(R (R Z4516 u38 38) u102 102),Z194,Z194⟩,⟨Z1184,Z5295,Z1184,Z1184⟩,⟨Z2302,Z5829,Z2302,Z2302⟩,⟨Z3324,(R (R Z7447 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5523 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u121 Z2535 121),Z6212,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,(R Z7852 u52 52),Z3533,Z3533⟩⟩,⟨⟨Z676,Z5030,Z676,Z676⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5614,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u62 Z2783 62),(R Z6548 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3783⟩,⟨⟨Z926,(R (R Z5168 u84 84) u117 117),Z926,Z926⟩,⟨(R Z2077 u102 102),(R (R Z5714 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2959 121),Z6966,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1027,Z1027⟩,⟨Z2136,(R (R Z5740 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z7137 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4607 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨(R u62 Z2367 62),Z5956,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,(R Z7592 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z514 u12 12),(R Z4974 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5549 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2611 u122 122),(R (R Z6312 u28 28) u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R Z5066 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1860,(R Z5647 u117 117),Z1860,Z1860⟩,⟨Z2848,(R Z6704 u52 52),Z2848,Z2848⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4360,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨(R u108 (R u99 Z2220 99) 108),Z5771,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u62 Z3191 62),(R Z7294 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4668,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5461 u38 38) u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 Z2417 63),Z6036,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3441,(R (R Z7695 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4992,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u65 Z1695 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,Z6400,Z2661,Z2661⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R (R Z5112 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5669,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R Z6780 u80 80),Z2914,Z2914⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),Z5269,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2279 108),Z5809,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3303 126),(R Z7357 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4915 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5504 u117 117),Z1391,Z1391⟩,⟨(R (R Z2480 u44 44) u64 64),Z6120,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3503,(R (R Z7761 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5010 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1758,(R (R Z5601 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2723,(R Z6488 u52 52),Z2723,Z2723⟩,Z3741⟩,⟨⟨(R Z885 u26 26),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2036,Z5696,Z2036,Z2036⟩,⟨(R u57 Z2939 57),(R (R Z6854 u31 31) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4531 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,Z5304,Z1195,Z1195⟩,⟨(R Z2319 u61 61),(R Z5839 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4952 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5528 u93 93) u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3548⟩,⟨⟨Z696,Z5037,Z696,Z696⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u126 Z2813 126),(R (R Z6564 u28 28) u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3801⟩,⟨⟨Z941,(R (R Z5174 u84 84) u117 117),Z941,Z941⟩,⟨(R Z2082 u102 102),(R (R Z5719 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2963 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5228 u93 93),Z1046,Z1046⟩,⟨Z2161,(R (R (R Z5747 u38 38) u102 102) u117 117),Z2161,Z2161⟩,⟨(R u121 Z3060 121),(R Z7178 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4624,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5446,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 Z2386 126),Z5976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R (R Z7603 u31 31) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z525 76),Z4979,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1654 u94 94),(R Z5556 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6340 u80 80),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3633⟩,⟨⟨Z762,(R Z5071 u84 84),Z762,Z762⟩,⟨Z1871,(R (R Z5654 u38 38) u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6715,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4391 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,(R (R Z5247 u38 38) u102 102),Z1099,Z1099⟩,⟨(R u99 Z2230 99),(R Z5783 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3195 126),(R Z7322 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4696 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5467,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2449,Z6052,Z2449,Z2449⟩,⟨Z3451,(R (R Z7735 u28 28) u31 31),Z3451,Z3451⟩⟩,⟨⟨Z605,Z4996,Z605,Z605⟩,⟨(R u65 Z1703 65),(R Z5584 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,(R Z6416 u31 31),Z2697,Z2697⟩,Z3706⟩,⟨⟨(R u65 Z840 65),(R Z5118 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z5678,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2921,(R Z6796 u28 28),Z2921,Z2921⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5282,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5817,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3315 u127 127),(R Z7398 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4922,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),(R Z5511 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2491 108),Z6172,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3517,(R Z7773 u31 31),Z3517,Z3517⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨Z1762,(R (R Z5605 u38 38) u102 102),Z1762,Z1762⟩,⟨(R Z2741 u61 61),(R Z6497 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3760⟩,⟨⟨(R u90 Z907 90),(R Z5151 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2053 u38 38),(R Z5702 u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5419 u93 93),Z1203,Z1203⟩,⟨Z2336,Z5844,Z2336,Z2336⟩,⟨Z3341,(R Z7512 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R u62 Z1515 62),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2582 u52 52),Z6248,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3575⟩,⟨⟨(R Z703 u94 94),(R Z5043 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5625,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u63 Z2827 63),(R Z6580 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3808⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5188 u84 84) u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5725 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4335,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5232 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2180,(R Z5757 u117 117),Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7217 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4639,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1316 90),Z5452,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2401,(R Z5992 u28 28),Z2401,Z2401⟩,⟨Z3415,(R Z7649 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z574 76),Z4983,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1659,(R Z5563 u93 93),Z1659,Z1659⟩,⟨Z2646,Z6356,Z2646,Z2646⟩,Z3653⟩,⟨⟨Z774,(R Z5099 u84 84),Z774,Z774⟩,⟨(R Z1895 u38 38),(R (R Z5658 u38 38) u102 102),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2888,Z6726,Z2888,Z2888⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4407 u93 93) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5259 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u108 Z2271 108),Z5793,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3202 126),(R Z7334 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4723,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R Z2453 u127 127),(R Z6064 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3470,(R (R Z7740 u28 28) u31 31),Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z5002 u38 38) u102 102),Z618,Z618⟩,⟨Z1726,Z5590,Z1726,Z1726⟩,⟨Z2704,(R Z6444 u52 52),Z2704,Z2704⟩,Z3712⟩,⟨⟨(R u65 Z849 65),(R Z5124 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z5684,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2926,Z6812,Z2926,Z2926⟩,Z3885⟩⟩,⟨⟨⟨Z164,Z4463,Z164,Z164⟩,⟨(R u7 Z1145 7),Z5289,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5821,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3320,(R Z7415 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4926 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5518 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7810 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z658,Z5022,Z658,Z658⟩,⟨(R u99 Z1797 99),Z5610,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2772,Z6524,Z2772,Z2772⟩,Z3776⟩,⟨⟨(R Z913 u84 84),(R Z5159 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2064,(R (R Z5710 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u121 Z2955 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4111⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4547 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1222,(R Z5423 u93 93),Z1222,Z1222⟩,⟨Z2346,(R Z5858 u117 117),Z2346,Z2346⟩,⟨Z3355,(R Z7531 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4964,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2589,Z6272,Z2589,Z2589⟩,Z3593⟩,⟨⟨(R u7 Z710 7),Z5048,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1850 99),Z5629,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u63 Z2833 63),(R Z6600 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3825⟩,⟨⟨Z971,Z5210,Z971,Z971⟩,⟨(R u121 Z2115 121),(R (R Z5729 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7026,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4199 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27928 ok27928)
