import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 7010528444612839030810) (lf 57349)) (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 8855446081551400173658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401054597152) (lf 855785093397463048) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 3342673) (lf 6494019617145101828134) (lf 352267)) (node (lf 10994520702000933650442) (lf 8855392004271011168284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114362699792580) (lf 76973666402316) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500738633) (lf 7453178237092054122508) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3359103) (lf 111063023157322) (lf 11879587985)) (node (lf 1369155862660481040) (lf 9150539922645040398388) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1712209) (lf 134702523793446) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 6125012668180596998164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102814874558611) (lf 1144013270459334708) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 8412634141893413404744) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901717) (lf 5534653800828964536328) (lf 8120901717) (lf 8120901717)) (node (lf 16376496316) (lf 6272631657866327261206) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1138823) (lf 3211569) (lf 828759099197227040) (lf 1138823)) (node (lf 55528894275619) (lf 1117018059967332363) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 8855473108646722584676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 7674737322161552801800) (lf 1859747) (lf 1859747))) (node (node (lf 112711552868493) (lf 3539291) (lf 999890383721447462) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 7822230229749414133804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198019) (lf 1103496267847827476) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248810) (lf 738667311682322444) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7748434236364146507923) (lf 837755301926486044) (lf 936856481612562500) (lf 7748434236364146507923)) (node (lf 1466419) (lf 918844280247222326) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 134702523875376) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 6272631656766815633428) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305635348) (lf 136347495350283) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 9150566955237920948296) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120967257) (lf 666607518621007880) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 8191120063133374562326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 87967910264864) (lf 1409392645)) (node (lf 99517413499013) (lf 7379472334386467536924) (lf 99517413499013) (lf 99517413499013)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3309929) (lf 882798991359115306) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8265096202707324796972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1103475377529241626) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897103) (lf 792710507210866700) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 954862087049461892) (lf 954857688331354156) (lf 111057654448202) (lf 954862087049461892)) (node (lf 103916265447589) (lf 1026943867054456886) (lf 103916265447589) (lf 103916265447589)) (node (lf 696403) (lf 134705074077790) (lf 696403) (lf 696403)) (node (lf 2007269) (lf 7010555462912068419604) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 1116994971498381370) (lf 4228128799) (lf 4228128799)) (node (lf 12819243169) (lf 9372062992111659581512) (lf 12819243169) (lf 12819243169)) (node (lf 1826911) (lf 5903651732698609958920) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 855766399552307222) (lf 3293449) (lf 3293449)))) (node (node (node (lf 73735) (lf 3408201) (lf 7010555471708161441828) (lf 73735)) (node (lf 12416508041) (lf 7379535384781250838556) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852101) (lf 1103464381473275916) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3375481) (lf 999895880608448560) (lf 2214731789)) (node (lf 11879702699) (lf 7379535397975390371892) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 134700912672800) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 999876089399148556) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959253) (lf 918833285130780683) (lf 5972959253) (lf 5972959253)) (node (lf 2039993) (lf 8412616119798322495546) (lf 2039993) (lf 2039993)) (node (lf 12544308436063486509076) (lf 1103503967784779846) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 7674755343157132083220) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966841503) (lf 1117004867103031372) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 738665111585325064) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 6051252716781923729434) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3326247) (lf 891813891624452122) (lf 286727)) (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 9371972930014716657754) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709957996704) (lf 936849886690279432) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 3473749) (lf 882806693175001126) (lf 1400971)) (node (lf 11611234467) (lf 8412724189696705167388) (lf 11611234467) (lf 11611234467)) (node (lf 114362699792520) (lf 1103466581033435156) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860044872) (lf 6272613637970259607564) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1204243) (lf 3473791) (lf 122058139484248) (lf 1204243)) (node (lf 16174686383) (lf 9150566944242804670516) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 1103496269055787046) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 7305604288900155785236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073901723) (lf 112159246352438) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 9371864833728054919240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794713) (lf 6272523563778688778248) (lf 794713) (lf 794713)) (node (lf 1720444884563640382) (lf 738672808166719510) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1204363) (lf 3375413) (lf 909828290536620064) (lf 1204363)) (node (lf 11611185315) (lf 1080990363735162982) (lf 11611185315) (lf 11611185315)) (node (lf 8412670170696942895236) (lf 9372026978707803340900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 909801897425715208) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 3440993) (lf 7305703380186586021930) (lf 112711552966797)) (node (lf 97318390292645) (lf 1116987273641377836) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1103469879702585366) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 828755799320117260) (lf 1974509) (lf 1974509))) (node (node (lf 5704687637) (lf 954848892238331932) (lf 1071964470836527172) (lf 5704687637)) (node (lf 12550840499) (lf 1026930672914726966) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 1103492971191943216) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 6272640663966070390804) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 900822189384204346) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 8855446071655795523656) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 6124994647185017716744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 792716003695263766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 6494019616045590200356) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1103486371437723656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 3309935) (lf 93465468403754) (lf 1302667)) (node (lf 8707709974640019669132) (lf 9371900847131911159852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 999883787524096026) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 909828289194442764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 450583) (lf 1035922481355735084) (lf 122052770775128) (lf 450583)) (node (lf 9002857885867424759972) (lf 1080989262411497526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 679955) (lf 134702925807678) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 855785094202769428) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596059) (lf 954873081225707592) (lf 6375596059) (lf 6375596059)) (node (lf 12416589985) (lf 9150539935839179931724) (lf 12416589985) (lf 12416589985)) (node (lf 6510338127) (lf 693629115311538184) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122439) (lf 3195211) (lf 8191147092427720228900) (lf 1122439)) (node (lf 12416589961) (lf 8043681221830785957916) (lf 12416589961) (lf 12416589961)) (node (lf 48933166948361) (lf 1103473177566429196) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 7674521151578461880332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473609) (lf 3473785) (lf 999903583229689918) (lf 3288473609)) (node (lf 11745452199) (lf 8043681235024925491252) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 134702523777060) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 5903633724897170210836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056276323024904) (lf 954862086377865268) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 32439015923739) (lf 9371846811632964010042) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098995421161226388) (lf 134703731114058) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264583272) (lf 1071938082557329428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214830097) (lf 1117009263874179079) (lf 2214830097) (lf 2214830097)) (node (lf 14161600707) (lf 9371954912317672259668) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 7010510420318724866056) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375389) (lf 828750302701420570) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 882790196339834906) (lf 286739)) (node (lf 11476983971) (lf 1117015862219309152) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217674757) (lf 3408215) (lf 101166210547750) (lf 42334217674757)) (node (lf 12550758563) (lf 9371954881531346681884) (lf 12550758563) (lf 12550758563)) (node (lf 50032947060803) (lf 1103475377126588436) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040960171) (lf 7453205258689818394636) (lf 16040960171) (lf 16040960171))) (node (node (lf 10403094675) (lf 123154362793995) (lf 130854232637544) (lf 10403094675)) (node (lf 16174686381) (lf 9150611980239078457396) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461164236816) (lf 1103512761730449446) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958515) (lf 6125039689778361270292) (lf 958515) (lf 958515))) (node (node (lf 8043618172539944263818) (lf 119856096297014) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 8486457146985404858440) (lf 12685107357) (lf 12685107357)) (node (lf 53332287332425) (lf 630578720528236552) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 747680007421476886) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3506485) (lf 101165808025632) (lf 1597587)) (node (lf 125905692565667) (lf 1117024657037197319) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302198343) (lf 9372063008604333998182) (lf 5302198343) (lf 5302198343)) (node (lf 13134604255219358924836) (lf 74773770731528) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 7527046286980976582794) (lf 3391845) (lf 8191147095726255112234) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 7527172396562072010796) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1103478675795738646) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 765688908372852748) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283283) (lf 1116978478555529244) (lf 8781587036667273412678) (lf 117110136283283)) (node (lf 12550824083) (lf 1144024264971190326) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 134701986414640) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 828755799856988180) (lf 1859763) (lf 1859763))) (node (node (lf 720662262378037388) (lf 1008908580441292858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 8855464086054305038408) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066955) (lf 7010438362724686807048) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 909828289865531414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7305676355290286866468) (lf 13221568645)) (node (lf 15503515811) (lf 8412526031313100505116) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 1103496267042521096) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 666609716570521612) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 3457393) (lf 936849889374634032) (lf 1433735)) (node (lf 3288719399) (lf 8855464070661142249516) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 1103478676466827296) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194287) (lf 1071957875780075532) (lf 16175194287) (lf 16175194287))) (node (node (lf 10604437638) (lf 1116987273641295883) (lf 10604437638) (lf 10604437638)) (node (lf 34638307680295) (lf 1117019159478976566) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569923) (lf 1103496271069052996) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 101165002588180) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829783) (lf 1026930675532202056) (lf 10805829783) (lf 10805829783)) (node (lf 104465954111648) (lf 8486529206778466173004) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087631) (lf 7010483398720960593928) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 936831191771381782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3391821) (lf 909828290805055524) (lf 1122313)) (node (lf 101166211170440) (lf 8855337961075482624028) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874249) (lf 134702523580428) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 8781325796003048243212) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3219847) (lf 936856486981271620) (lf 5436219409)) (node (lf 16040452263) (lf 8855337974269622157364) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1103492970386636836) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 7010438369321756573716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 1008905281906409524) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 9150593969139103825978) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973270551) (lf 134704133898320) (lf 5973270551) (lf 5973270551)) (node (lf 136905708437688) (lf 7305604289999667413014) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123705863954589) (lf 1144030862645379156) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 9371972926716181774420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 6494019600652427411464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 6493992588950267789338) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 84669375381530) (lf 1138821)) (node (lf 15235113123) (lf 1035953267949748324) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 9371981940512506298464) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892579) (lf 7674728314962298044424) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 855775194571587622) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 9150666010240467468316) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 1103486372243030036) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 828752500785184780) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013723795) (lf 774704907143184412) (lf 891820484265033796) (lf 12013723795)) (node (lf 1450129) (lf 9150666023434607001652) (lf 1450129) (lf 1450129)) (node (lf 123709085573321) (lf 1103496269324222506) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 7010483405318030360596) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 126452897726518) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 8265123239698251857992) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 5903624711100845686792) (lf 5973385289) (lf 5973385289)) (node (lf 140204243271870) (lf 6494019608349008805910) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 872488965) (lf 3424567) (lf 891800694129475616) (lf 872488965)) (node (lf 15369347237) (lf 1144046255808168048) (lf 15369347237) (lf 15369347237)) (node (lf 113812943986883) (lf 1103464381204840456) (lf 113812943986883) (lf 113812943986883)) (node (lf 1099008066820260004) (lf 5682263784414951669772) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647199) (lf 3539301) (lf 936849888971980842) (lf 647199)) (node (lf 103915728511117) (lf 9150485875051465343020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920055308) (lf 936831193717538838) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 828759097855049740) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283269) (lf 94567328563244) (lf 999907975907491910) (lf 117110136283269)) (node (lf 1387172460461703188) (lf 1026940568519524406) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8855446076609906966672) (lf 134703731900490) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958565) (lf 765693306419363860) (lf 958565) (lf 958565))) (node (node (lf 846764701413179532) (lf 1080966174210916410) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819341489) (lf 9150620998433449492552) (lf 12819341489) (lf 12819341489)) (node (lf 122060489244826) (lf 675614716802023432) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178761) (lf 101165136936982) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 8191120070829955956772) (lf 11074183301)) (node (lf 12416508069) (lf 9371756723147742019612) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 134699302060040) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 5682272791614206427148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 3424627) (lf 7231979457584931782704) (lf 1695919)) (node (lf 4228243499) (lf 9372026947921477763116) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1103490771094913056) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 882782498684698636) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214780937) (lf 837768495797583924) (lf 2214780937) (lf 2214780937)) (node (lf 11437512780695877238806) (lf 7527172404258653405242) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972254741) (lf 1103512763743715396) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 855765298966937620) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 1026932871938015243) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 6272631650169745866760) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408153) (lf 82470352125974) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900799099506311300) (lf 3539277) (lf 891802892078989348) (lf 900799099506311300)) (node (lf 32438747504683) (lf 9150503880653881835548) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 1103490769752735756) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243913) (lf 6272586616372495335436) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 3441021) (lf 999907981276201030) (lf 14026940557)) (node (lf 1369121227842879504) (lf 8265096207105371308084) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 134701181108260) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138928) (lf 8191029990041315360788) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85232590957989897410068490) (lf 1080962875676033076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 9372062984415078187066) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419557378146326) (lf 134706147213400) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3113076) (lf 7010483406417541988374) (lf 3113076) (lf 3113076))) (node (node (lf 15100813469) (lf 1035947770391609434) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 9372026969911710318676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 765686710423339016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293473) (lf 828753601236353050) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 765696604954247194) (lf 155653)) (node (lf 2885984291) (lf 1144034161448697946) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 9150593986731289870426) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025113761) (lf 882806691161735176) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 3375445) (lf 828755801064947750) (lf 614411)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 134699570364428) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66528037642313) (lf 693631314334793740) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 3383707) (lf 114361558040656) (lf 14027071633)) (node (lf 11879702701) (lf 9371900851529957670964) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1103486373450989606) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057660081) (lf 6272586620770541846548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407060603027) (lf 102263641554998) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 8486421118188385828936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 729173) (lf 5903588682303826657288) (lf 729173) (lf 729173)) (node (lf 2089087) (lf 6493992586751244533782) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3244337) (lf 792721501253402656) (lf 1204359)) (node (lf 55528894341157) (lf 1117018061242564708) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3318163) (lf 828759099868315690) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 9150395803058917769260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698537163) (lf 134700107235348) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 6272640659568023879692) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1220629) (lf 900805696441352220) (lf 999906875724726340) (lf 1220629)) (node (lf 3691421747) (lf 954873077803057206) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 1103486374122078256) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888305635340) (lf 136348770959414) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705591) (lf 9371927884122838220872) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901705) (lf 5682272789415183171592) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 828759098526138390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1071944679627096096) (lf 2483134469)) (node (lf 125906229436549) (lf 7822194192156302082076) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 1103475376321282056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616163) (lf 6493920523659648335884) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1302673) (lf 3342697) (lf 882798992432857130) (lf 1302673)) (node (lf 8707709976289488486564) (lf 8486457131592242069548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 134702523695130) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 855785093665898508) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957683957892) (lf 981879286095626284) (lf 1071967769371279434) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 1035951066443415606) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 16443179112) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7231916391796985692180) (lf 2007253) (lf 2007253))) (node (node (lf 6375612447) (lf 1144016568994218042) (lf 6375612447) (lf 6375612447)) (node (lf 12685090993) (lf 8265096220299510841420) (lf 12685090993) (lf 12685090993)) (node (lf 6510338139) (lf 6125012661583527231496) (lf 6510338139) (lf 6510338139)) (node (lf 3326217) (lf 882787997316579350) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3457353) (lf 7231916400593078714404) (lf 188423)) (node (lf 12416589989) (lf 9150422815860589019164) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 1103466580496564236) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805189808295) (lf 828744804203675660) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 3408249) (lf 96764003287088) (lf 3288473613)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103473179177041956) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 76972793987084) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972860937) (lf 918833289358835764) (lf 5972860937) (lf 5972860937)) (node (lf 1531963) (lf 8486403096093294919738) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 134703462809670) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621749478) (lf 909808494495481876) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 8191210140627843104918) (lf 1008922873824018516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 8191093033839028895752) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277083) (lf 6125039693076896153626) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3162411) (lf 101165405241370) (lf 548871)) (node (lf 11476967587) (lf 1117015860944044039) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150621008329054142554) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 101164197281800) (lf 15101198496) (lf 15101198496))) (node (node (lf 1663115) (lf 3490133) (lf 891813892429758502) (lf 1663115)) (node (lf 12550774955) (lf 8486511165991677591580) (lf 12550774955) (lf 12550774955)) (node (lf 114362699776136) (lf 1103469879568367636) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282196226605860028488) (lf 828750301761896460) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1812111379) (lf 3506559) (lf 12348883032) (lf 1812111379)) (node (lf 16174686383) (lf 9150593965840568942644) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 134701315194918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124760752) (lf 693635712381304852) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120409073868947) (lf 112159514787894) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548475) (lf 8043735289215570313288) (lf 1548475) (lf 1548475)) (node (lf 8120901705) (lf 828739306377019400) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884563509310) (lf 828753600967917590) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335435) (lf 3391797) (lf 936849888300892192) (lf 1335435)) (node (lf 12148056227) (lf 1117019160485757030) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 9372063007504822370404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604255219359170628) (lf 936823495189987336) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 7453277332776530870314) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1144008871808253996) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 7010528436916257636364) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 1008892087766876188) (lf 909835982286176326) (lf 46732801187861)) (node (lf 12148170915) (lf 1035937872303685686) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 1103496269726875696) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 918836587893719098) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 9150593976835685220424) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154224275530) (lf 6272568599774962565128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3211583) (lf 828755800930730020) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9371720694350722990108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 65427989127207) (lf 7305577262904345001996) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1433739) (lf 3375473) (lf 1071950177185234986) (lf 1433739)) (node (lf 8707709976289488437388) (lf 9150566939844758159404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 134700510019610) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 936849886958714892) (lf 16175194343) (lf 16175194343))) (node (node (lf 86871553228934) (lf 1035922481624170540) (lf 1071978764487606360) (lf 86871553228934)) (node (lf 9002857885867424759956) (lf 1117018059967332406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 1103503967247908926) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 1008916276754251848) (lf 6375596055) (lf 6375596055)) (node (lf 104466222612656) (lf 9150566957436944203852) (lf 104466222612656) (lf 104466222612656)) (node (lf 8523620447) (lf 693629116385280008) (lf 8523620447) (lf 8523620447)) (node (lf 3260685) (lf 891795196571336726) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3244363) (lf 792723701350400036) (lf 1237127)) (node (lf 828759099600830600) (lf 8265042150715703230492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 1103475376589717516) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108012517094375590) (lf 675616915825278988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957257) (lf 3506553) (lf 104465953521726) (lf 5435957257)) (node (lf 12819226795) (lf 8265042163909842763828) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103486373316771876) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 6051207677487115059220) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1261056276323008520) (lf 981883680853491723) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1414164371814629418) (lf 9150503897146556252218) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 134154714382484) (lf 134703731245130) (lf 134154714382484) (lf 134154714382484)) (node (lf 1693419988264583256) (lf 5903651740395191353366) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6509830173) (lf 1117009264881107028) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 8486529211176512684116) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621381278) (lf 7453232278088559411208) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440925) (lf 7305631313796454940698) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 891797394520850458) (lf 548899)) (node (lf 12013854883) (lf 1144037459715145824) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 9372063002007264231514) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 7305766411889671651336) (lf 1876195) (lf 1876195))) (node (node (lf 42334217805837) (lf 3424599) (lf 999900283486847014) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 8855464061865049227292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 1103478675661520916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906660555) (lf 720652912099065868) (lf 15906660555) (lf 15906660555))) (node (node (lf 12013707411) (lf 136348770959367) (lf 882809987549134910) (lf 12013707411)) (node (lf 11879686289) (lf 8855473082258443518004) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1103478677137915946) (lf 114912858317001) (lf 114912858317001)) (node (lf 974947) (lf 6272613642368306118676) (lf 974947) (lf 974947))) (node (node (lf 8043618171440365453450) (lf 123154362794038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548469) (lf 8855392028460266979400) (lf 1548469) (lf 1548469)) (node (lf 66526963769429) (lf 8190984947447971807240) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 8191102048734865047574) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3522869) (lf 7305766425083811184672) (lf 1597603)) (node (lf 125906229436579) (lf 1117024658043895920) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912811079) (lf 9372063014101892137072) (lf 6912811079) (lf 6912811079)) (node (lf 125909316706469) (lf 1071931485487562760) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3424613) (lf 792726999885283370) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 7822320301741961707564) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104516) (lf 134702523662358) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177933) (lf 8191120057635816423436) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 1116978477548142603) (lf 999907975236354118) (lf 99516339626117)) (node (lf 837768498751226002) (lf 1117004865827602486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609906966728) (lf 1103512762401538096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1728691) (lf 7010528441314304147476) (lf 1728691) (lf 1728691))) (node (node (lf 846764701413228692) (lf 1026922978682372154) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 140200551866527) (lf 9150611991234194735176) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066907) (lf 7231799291609604079624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 936849887629803542) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7453250307880231714852) (lf 10000375941)) (node (lf 15503581351) (lf 8486313007608072929308) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 134699301928968) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 8191020978444014092300) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695879) (lf 3482023) (lf 101166881636400) (lf 1695879)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 134702523744288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735783) (lf 7231979437793722482700) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214780949) (lf 1116987274916986924) (lf 2214780949) (lf 2214780949)) (node (lf 34638307581975) (lf 1144040757645852726) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 134703328460868) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 999900282278887444) (lf 1040503) (lf 1040503))) (node (node (lf 12819112095) (lf 1080973870792310856) (lf 12819112095) (lf 12819112095)) (node (lf 103366442483872) (lf 8855464088253328293964) (lf 103366442483872) (lf 103366442483872)) (node (lf 8523604059) (lf 7305631303900850290696) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 936831192845123606) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3440973) (lf 101166076330020) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 9150485866255372320796) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745161) (lf 1103486371706159116) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 3375485) (lf 107764488273988) (lf 9731940489)) (node (lf 16040583343) (lf 9150485879449511854132) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103496268921569316) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7305586274501646270484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738707987) (lf 1026919680147488820) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 9150611983537613340730) (lf 105016045559979) (lf 105016045559979)) (node (lf 6375923735) (lf 1103512764549021776) (lf 6375923735) (lf 6375923735)) (node (lf 136905708437688) (lf 693636811892932630) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15100813471) (lf 1008926169741606923) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 828755799051681800) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 828752501724708890) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 828752502127362080) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1080989263955099748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 9150666047623862812768) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 882780299661443080) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 3391835) (lf 882796793409601574) (lf 112709673787525)) (node (lf 24741897609229) (lf 9372026939125384740892) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1103489670777962516) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040681643) (lf 7010501415318493364236) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161207443) (lf 810733703893778460) (lf 891820485338775620) (lf 14161207443)) (node (lf 1974449) (lf 9372062981116543303732) (lf 1974449) (lf 1974449)) (node (lf 132505178595529) (lf 134701583630378) (lf 132505178595529) (lf 132505178595529)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 126453166161974) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 8412697192288196706376) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 828743704423596040) (lf 8120901717) (lf 8120901717)) (node (lf 140204243140798) (lf 828755799991205910) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 909815091565248544) (lf 1409359877)) (node (lf 12148056197) (lf 1144050653854679160) (lf 12148056197) (lf 12148056197)) (node (lf 127007083520195) (lf 1103469878763061256) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647215) (lf 3424615) (lf 101166478983210) (lf 647215)) (node (lf 130304007577741) (lf 9371846803936382615596) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1103496267982045206) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 7010555458514021908492) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733704834072708) (lf 837764098019508268) (lf 8781650087062056714310) (lf 810733704834072708)) (node (lf 11363716796102272647188) (lf 1035947767908483126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855446076609906933904) (lf 114361558278224) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958549) (lf 8191120062033862934548) (lf 958549) (lf 958549))) (node (node (lf 1302559) (lf 1080966174479351866) (lf 1302559) (lf 1302559)) (node (lf 12819341473) (lf 9371981927318366765128) (lf 12819341473) (lf 12819341473)) (node (lf 122060489179290) (lf 8191029983444245594120) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211529) (lf 1071957876451164182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 765702103586127908) (lf 13221666949)) (node (lf 11208532105) (lf 900805692213346332) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 1103512759717183496) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 6051207673089068548108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 3506547) (lf 891809489148756016) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 9372062976718496792620) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 1103492970118201376) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 7674737324360576057356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972959255) (lf 837768496066019380) (lf 5972959255) (lf 5972959255)) (node (lf 1515701) (lf 7822320309438543102010) (lf 1515701) (lf 1515701)) (node (lf 12544308436063486623812) (lf 1103492972668338246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974903) (lf 891794095985967124) (lf 974903) (lf 974903))) (node (node (lf 14966579355) (lf 1035940073810214988) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9150666036628746534988) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 828752500516749320) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 1071939182068957206) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138699) (lf 3178833) (lf 909817290588504100) (lf 1138699)) (node (lf 32438613270563) (lf 8265096193911231774748) (lf 32438613270563) (lf 32438613270563)) (node (lf 110514274869385) (lf 1103492968776024076) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 6493947545257412608012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715081) (lf 3473789) (lf 108864000032838) (lf 10805715081)) (node (lf 1369155862660497452) (lf 8412670159695316156468) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 675621314945531924) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 87421711769747) (lf 1116991672695062580) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 7822338331533634011208) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104422855913029654) (lf 134705073422430) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 2007277) (lf 7305631311597431685142) (lf 2007277) (lf 2007277))) (node (node (lf 15100813457) (lf 1117012563415990362) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 9372062998708729348180) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 7305703361494888349704) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178789) (lf 747682206444732442) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 792718202718519322) (lf 286725)) (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 8486529214475047567450) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101313232) (lf 891813890416492552) (lf 15101313232) (lf 15101313232))) (node (node (lf 1155211) (lf 3391829) (lf 828759099599880230) (lf 1155211)) (node (lf 11745468587) (lf 9371900838335818137628) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 134699570495500) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 693631315408535564) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14027202705) (lf 3408255) (lf 114361558171728) (lf 14027202705)) (node (lf 132503030849709) (lf 8412697181293080428596) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 1103489671985922086) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990160) (lf 6493947549655459119124) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120409073885339) (lf 102263909990454) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 8855355999663247949896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510288969) (lf 6051162634893771505672) (lf 6510288969) (lf 6510288969)) (node (lf 69826438225983) (lf 828752501456273430) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335431) (lf 3260721) (lf 855785095008075808) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1144039658738401380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 9371981942711529554020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 8191246156226359771144) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112710479093893) (lf 3375457) (lf 7010555475006696325162) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 900814488306368556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698504387) (lf 134700107366420) (lf 14698504387) (lf 14698504387)) (node (lf 129757540335786) (lf 828753600296828940) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3557007381) (lf 954848891969896476) (lf 107759119564868) (lf 3557007381)) (node (lf 3959857203) (lf 981894675969933366) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 1103489672657010736) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 828752501322055700) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 139647037456438) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 8412724213885960978504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1103478674856214536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273482279) (lf 828743704692031500) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1433745) (lf 3162479) (lf 891806190613872682) (lf 1433745)) (node (lf 8707655931444491223180) (lf 8855392013067104190508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1103489671180615706) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143398363182) (lf 882806691430170636) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954862087519248516) (lf 1008900880973791243) (lf 114356189331536) (lf 954862087519248516)) (node (lf 101716973625493) (lf 1117015860944044086) (lf 101716973625493) (lf 101716973625493)) (node (lf 745555) (lf 134706147819630) (lf 745555) (lf 745555)) (node (lf 2007221) (lf 792714904183635988) (lf 2007221) (lf 2007221))) (node (node (lf 2080595991) (lf 918844284206678088) (lf 2080595991) (lf 2080595991)) (node (lf 12685090977) (lf 8486457149184428113996) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 828747002958528520) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3490121) (lf 7674638258362913259556) (lf 319495)) (node (lf 11879620745) (lf 7527172387765978988572) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 720652914045222924) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846534) (lf 7010438364923710062604) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957261) (lf 3424633) (lf 1071953475720118320) (lf 5435957261)) (node (lf 12819243183) (lf 7527172400960118521908) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1103475378200330276) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 1071933684510818316) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959241) (lf 954862086109429812) (lf 5972959241) (lf 5972959241)) (node (lf 34638576115739) (lf 8855337977568157040698) (lf 34638576115739) (lf 34638576115739)) (node (lf 134154714497220) (lf 1103512763877933126) (lf 134154714497220) (lf 134154714497220)) (node (lf 2039929) (lf 999880487445659668) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1008922871206674443) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8855446078252865290324) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 6272640657369000624136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 6272613645666841002010) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 999900282681540634) (lf 286731)) (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 9371981937213971415130) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 999900281473581064) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3539285) (lf 909828290939273254) (lf 1155085)) (node (lf 11745452195) (lf 8855446047466539712540) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1103472078591655956) (lf 1663051) (lf 1663051)) (node (lf 16040960227) (lf 7010483400919983849484) (lf 16040960227) (lf 16040960227))) (node (node (lf 1812127763) (lf 94567060045835) (lf 130854232637528) (lf 1812127763)) (node (lf 1450157) (lf 8486529193584326639668) (lf 1450157) (lf 1450157)) (node (lf 101553901283135817486237712) (lf 1103503965637296166) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506990543024) (lf 8191048004439824875540) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6862900449933387776138) (lf 116557292929078) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 8265096218100487585864) (lf 12685107381) (lf 12685107381)) (node (lf 729161) (lf 7305541231908302716936) (lf 729161) (lf 729161)) (node (lf 14093884494345342271550) (lf 7305658333195195957270) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597579) (lf 3424565) (lf 101165807894560) (lf 1597579)) (node (lf 15369281699) (lf 1117019160754192486) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 9150666050922397696102) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604255219359170596) (lf 936823496263729160) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7674638261661448142890) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 7379535393577343860780) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1103473178237517846) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 7305676342096147333132) (lf 1941709) (lf 1941709))) (node (node (lf 99516339626131) (lf 1026906486276390940) (lf 936857580050448454) (lf 99516339626131)) (node (lf 12148170899) (lf 1080973869248479286) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 134701986283568) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 747678907909849108) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 954865384912748602) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 9371954905720602493000) (lf 17114325167) (lf 17114325167)) (node (lf 1558297154224275482) (lf 6493929528659879837704) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3416479) (lf 882806692101259286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 7010528450110397169700) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 7379508363183486566428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 1103490769484300296) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695883) (lf 3408241) (lf 855785096081817648) (lf 1695883)) (node (lf 1433647) (lf 9150593961442522431532) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1103472079396962336) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114734831) (lf 101164465717260) (lf 17114734831) (lf 17114734831))) (node (node (lf 86871553228934) (lf 1080958476085461003) (lf 130849266532440) (lf 86871553228934)) (node (lf 9002857884217955877012) (lf 1144039658134208566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 134702925938750) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 891813891221798932) (lf 991351) (lf 991351))) (node (node (lf 6375858207) (lf 1026930675263766600) (lf 6375858207) (lf 6375858207)) (node (lf 104466222612640) (lf 8412724216084984234060) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510338079) (lf 6051252706886319079432) (lf 6510338079) (lf 6510338079)) (node (lf 3293453) (lf 8781541974282720559126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3342667) (lf 855785095276511268) (lf 1368199)) (node (lf 101166882275492) (lf 8412616103305648078876) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333810761) (lf 1103478675124649996) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720617126) (lf 8191029985643268849676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 3539321) (lf 891820490707484740) (lf 3288604689)) (node (lf 16040452267) (lf 8412616116499787612212) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1103489671851704356) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 6272568606372032331796) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 981883684142137396) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 8265096210403906191418) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376071239) (lf 1103512764146368586) (lf 6376071239) (lf 6376071239)) (node (lf 1693419988130267224) (lf 6272586621870053474326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530023070) (lf 747672310840082440) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490077) (lf 720660608680460314) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 909811794104107034) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1144037459983581280) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 9150612004428334268512) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 855758701897170952) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 101166210678822) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 101165002825748) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906463915) (lf 8191075021639542636556) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161191059) (lf 136348502523915) (lf 104460584681534) (lf 14161191059)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 1103489672254357546) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 8043618172539877081226) (lf 123154631229494) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548461) (lf 9150539933640156676168) (lf 1548461) (lf 1548461)) (node (lf 6510288981) (lf 5534689829625983565832) (lf 6510288981) (lf 6510288981)) (node (lf 140203773386943) (lf 747680008495218710) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 855771896036704288) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1117024657037197323) (lf 12148121765) (lf 12148121765)) (node (lf 6912860231) (lf 1103458883646619656) (lf 6912860231) (lf 6912860231)) (node (lf 130307497435301) (lf 999873891047030792) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647185) (lf 3457381) (lf 8781442906086034505770) (lf 647185)) (node (lf 97318390243469) (lf 8043681230626878980140) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 1103489670912180246) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177901) (lf 765688909446594572) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670533) (lf 1116978478823964700) (lf 108858631192646) (lf 117108525670533)) (node (lf 1482805) (lf 1008922871206674486) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 134703329247300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1108019663920054450) (lf 7231889370199221420052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 846764701413228684) (lf 1026922978950807610) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1144019321196232862) (lf 9371972920119112007752) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 101165136805910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 7674611236765148987428) (lf 11074117765)) (node (lf 1035923583015338118) (lf 8855247889082935050268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 999873891919446024) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 666609717644263436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 3359091) (lf 101166881767472) (lf 1433759)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 1103486373048336416) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192058063) (lf 855760900920426508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675913) (lf 98965106638900) (lf 1543675913) (lf 1543675913)) (node (lf 11437512784544503578662) (lf 1117024657037197366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1103503967650562116) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 101165002719252) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966595743) (lf 1117002667811340360) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 720650713075810312) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 8781587010278994346006) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490004101) (lf 3457357) (lf 101166076461092) (lf 13490004101)) (node (lf 101166882259080) (lf 9371846795140289593372) (lf 101166882259080) (lf 101166882259080)) (node (lf 99135754527527676485877828) (lf 1103489670241091596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498697) (lf 6051225687487578062860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 3391869) (lf 936857586492899398) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9371846808334429126708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 134701180977188) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 7453160227091591118868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399648939) (lf 9150666026733141884986) (lf 103916399648939) (lf 103916399648939)) (node (lf 12618104422856315781190) (lf 134705073340504) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 136905708437688) (lf 6051252714582900473878) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805813393) (lf 1008926172627337306) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 9150621005030519259220) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 7305676339897124077576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 738675008263716890) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 738678305724858400) (lf 1335429)) (node (lf 1351717) (lf 1080989262411497483) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9372026976508780085344) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 882780300735184904) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 3440987) (lf 891803991590617126) (lf 95118293082253)) (node (lf 26941055082509) (lf 9372062967922403770396) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 1103490770289606676) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 738667310608580620) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013756563) (lf 810733704162213916) (lf 909834883848290372) (lf 12013756563)) (node (lf 16174686353) (lf 900822184887795766) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 134701583761450) (lf 132506252353743) (lf 132506252353743)) (node (lf 679987) (lf 7453205263087864905748) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 131950455947318) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 8486484168583169130568) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203706269886) (lf 7305676347593705472022) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 936836690403262496) (lf 2483101701)) (node (lf 15369412773) (lf 1144050654123114616) (lf 15369412773) (lf 15369412773)) (node (lf 127007486189767) (lf 1103472077786349576) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 6051198665889813790732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3178857) (lf 101166479114282) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 134700241453078) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 792710506137124876) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 900814492534374444) (lf 936859779073704010) (lf 954848892909928580)) (node (lf 1387172460461588500) (lf 1080983764853276726) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8855446076609772716176) (lf 134704134553680) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958517) (lf 8781415872393642328084) (lf 958517) (lf 958517))) (node (node (lf 2214846491) (lf 1116994971229945914) (lf 2214846491) (lf 2214846491)) (node (lf 12819308721) (lf 9150666034429723279432) (lf 12819308721) (lf 12819308721)) (node (lf 120410617757850) (lf 675614717875765256) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8781415881189735350308) (lf 13221798021)) (node (lf 12416589991) (lf 1008892084880850972) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 666609718516678668) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 6124994649384040972300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 3539315) (lf 909823887658270768) (lf 1187857)) (node (lf 4228243495) (lf 900818886352879668) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1103496268653133856) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 891789697939456012) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972877321) (lf 900818890580885556) (lf 5972877321) (lf 5972877321)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 12544308436063486623764) (lf 1103496271203270726) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114800375) (lf 8191246162823429537812) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 9372062994310682837068) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862815) (lf 7305649318299359805448) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522841) (lf 999881587628425238) (lf 3522841) (lf 3522841)))) (node (node (node (lf 106507) (lf 3211601) (lf 999889283538681892) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 936825696159399948) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 828747003226963980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456905) (lf 3506557) (lf 1071965575314260038) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 1103478676869480486) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 5903651739295679725588) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 102815008792731) (lf 1116991671687872523) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 8043699260418551283784) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 134706147213416) (lf 6510288981) (lf 6510288981)) (node (lf 2007229) (lf 720658409657204758) (lf 2007229) (lf 2007229))) (node (node (lf 1008894837821505680) (lf 1117012562409111563) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926090784102505085681668) (lf 8412724223781565628506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 792708307113869320) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 6494019610548032061466) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 855785094605422618) (lf 548869)) (node (lf 3422904355) (lf 1026943867054456843) (lf 3422904355) (lf 3422904355)) (node (lf 117111478853827) (lf 9150612001129799385178) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101313184) (lf 909828288926007304) (lf 15101313184) (lf 15101313184))) (node (node (lf 1269899) (lf 3424597) (lf 855785095410728998) (lf 1269899)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514207752328) (lf 1103464382010146836) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196222757368004680) (lf 6125039685380314759180) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 1071971072872398928) (lf 7674638256168252833928)) (node (lf 1450159) (lf 8486484157588052852788) (lf 1450159) (lf 1450159)) (node (lf 62128917192781) (lf 1103490771497566246) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 828747003763834900) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407194820755) (lf 109960223064118) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 9150503904843137646664) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120967257) (lf 6124949611188743929864) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640414) (lf 7305649325995941199894) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597575) (lf 3309873) (lf 891813892027105312) (lf 1597575)) (node (lf 10773348927598900822020) (lf 1080990363466727526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 9150666049822886068324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264549) (lf 891787499989942280) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112711552835717) (lf 3408225) (lf 7231916403891613597738) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 1080958476085542956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 1103512760522489876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 6494019602851450667020) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5704491029) (lf 954848888546885643) (lf 999906876395864132) (lf 5704491029)) (node (lf 3959873587) (lf 1008916274136809526) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1103490772168654896) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 7231862348601457147924) (lf 2007219) (lf 2007219))) (node (node (lf 1279039888305586188) (lf 139647305891894) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 8486511190180933402696) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 6051207670890045292552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7674638250666331865110) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 828753601907441700) (lf 4630683653)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 134702523547656) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3285391) (lf 909820589123387434) (lf 1695889)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1103492969715548186) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332299202606) (lf 891813890684928012) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 1008900883859898412) (lf 1071971067906162768) (lf 1237015)) (node (lf 103915996881045) (lf 1035953265466703926) (lf 103915996881045) (lf 103915996881045)) (node (lf 680003) (lf 1103489673596534846) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 8191147083631627206676) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 954873077803057159) (lf 4228112411) (lf 4228112411)) (node (lf 12685025441) (lf 8855392030659290234956) (lf 12685025441) (lf 12685025441)) (node (lf 53332690034719) (lf 7305604282303086018568) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 891795195497594902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3162443) (lf 792723700276658212) (lf 581639)) (node (lf 12416491657) (lf 7822320292945868685340) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 1103472078054785036) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 7305586270103599759372) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731785) (lf 3449251) (lf 104465953390654) (lf 2214731785)) (node (lf 16040468655) (lf 7822320306140008218676) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1103478676735262756) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 5682272796012252938260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056276323024916) (lf 954862082686615563) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576050203) (lf 9150485882748046737466) (lf 34638576050203) (lf 34638576050203)) (node (lf 134154714497172) (lf 1103496271471706186) (lf 134154714497172) (lf 134154714497172)) (node (lf 13872496543863466164312) (lf 81370840498196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846493) (lf 1008922874092453972) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 9150593983432754987092) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479582) (lf 828753600028393480) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326235) (lf 6493974574551758274586) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 101165405372442) (lf 548875)) (node (lf 15235063971) (lf 1117015860944044043) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 101164197412872) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 3359063) (lf 936849888703545382) (lf 42334217707533)) (node (lf 12550791339) (lf 9150593952646429409308) (lf 12550791339) (lf 12550791339)) (node (lf 50033081294923) (lf 1103473178103300116) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960203) (lf 7305631306099873546252) (lf 16040960203) (lf 16040960203))) (node (node (lf 10134659219) (lf 109960223064075) (lf 122058139566174) (lf 10134659219)) (node (lf 11879686289) (lf 8855464075059188760628) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 134701315325990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 6051252713483388846100) (lf 958547) (lf 958547))) (node (node (lf 8043492070650799079562) (lf 116557561364534) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 8412670170690432434248) (lf 12685107373) (lf 12685107373)) (node (lf 991321) (lf 7453115184498247565320) (lf 991321) (lf 991321)) (node (lf 140204310388959) (lf 7674593214670058078230) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335443) (lf 3473717) (lf 999900283084193824) (lf 1335443)) (node (lf 99517413499043) (lf 1144040758518464614) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 9372026979807314968678) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 999873890375893000) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 792726998811541546) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1103475377260806166) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 7453250294686092181516) (lf 1941677) (lf 1941677))) (node (node (lf 117108525670547) (lf 1035913685262712860) (lf 936857581124190278) (lf 117108525670547)) (node (lf 12550824099) (lf 1117002666804314166) (lf 12550824099) (lf 12550824099)) (node (lf 132505178546321) (lf 1103503966308384816) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795))) (node (node (lf 103914654638229) (lf 981886982677020730) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325151) (lf 8486529204579442917448) (lf 17114325151) (lf 17114325151)) (node (lf 1558295504352788506) (lf 828744803935240200) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 891813891356016662) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7231889378995314442276) (lf 11074084997)) (node (lf 11745419427) (lf 8264952078723155656732) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964805) (lf 1103492968507588616) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 7674512144379207122956) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302663) (lf 3441009) (lf 891813893100847152) (lf 1302663)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 1103473178908606496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194319) (lf 101164465848332) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134634630) (lf 1116987274648551468) (lf 1071978764487688286) (lf 10134634630)) (node (lf 9002857885867424645268) (lf 1080990361923141686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1103490773510832196) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 936849887495585812) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829787) (lf 1026930672914726923) (lf 10805829787) (lf 10805829787)) (node (lf 104466222547104) (lf 9150593979034708475980) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825498701903) (lf 828750301493461000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 909809594007109654) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3375437) (lf 891813892295540772) (lf 1630343)) (node (lf 96768164659336) (lf 8486403079600620503068) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852041) (lf 101164465954828) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 675616916899020812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3187075) (lf 909834889216999492) (lf 5436088337)) (node (lf 12819226791) (lf 8486403092794760036404) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1103490771363348516) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 828744804740546580) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738724379) (lf 1008905281637974068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 9150539925943575281722) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376071191) (lf 134704133767248) (lf 6376071191) (lf 6376071191)) (node (lf 16712122612) (lf 828747003898052630) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805829789) (lf 1117009265149542484) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8781397851398063046664) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 6272631660065350516762) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 936833391868379162) (lf 1106053)) (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 9371972933313251541088) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 7305793433487435923464) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 1071957877524906022) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 134702523645972) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878283) (lf 6272631652368769122316) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403111059) (lf 774704906874748956) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 132503030833297) (lf 9371981916323250487348) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 1103490771766001706) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 828750302298767380) (lf 974899) (lf 974899))) (node (node (lf 1286173) (lf 125353386082358) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 9371900862525073948744) (lf 1548445) (lf 1548445)) (node (lf 66526426865737) (lf 5682263782215928414216) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271902) (lf 8781397859094644441110) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1089541) (lf 3408183) (lf 891800693055733792) (lf 1089541)) (node (lf 11611185285) (lf 1117024658312331376) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1103463281693196296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385055) (lf 3506533) (lf 891813892698193962) (lf 385055)) (node (lf 130304007577765) (lf 8486403088396713525292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495237412451287052) (lf 1103490770423824406) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 8781415867995595816972) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136348821) (lf 810742500255236140) (lf 1071965570348023878) (lf 117110136348821)) (node (lf 1387172460461703204) (lf 1117009263874179126) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8855378520966094717072) (lf 134703463465030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 991349) (lf 7674611227969055965204) (lf 991349) (lf 991349))) (node (node (lf 846763051944411276) (lf 1035930178205564986) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819341497) (lf 8855473093253559795784) (lf 12819341497) (lf 12819341497)) (node (lf 122060489244874) (lf 7453160220494521352200) (lf 122060489244874) (lf 122060489244874)) (node (lf 3383707) (lf 999900282413105174) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 765702102512386084) (lf 13221601413)) (node (lf 11879637157) (lf 9150395794262824747036) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 1103503963624030216) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695903) (lf 3391859) (lf 1071957878195994672) (lf 1695903)) (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1103489671583268896) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8191210129628363997196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877333) (lf 98965375074356) (lf 5972877333) (lf 5972877333)) (node (lf 11437512784544503578646) (lf 1144050653250650166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369477) (lf 134703328591940) (lf 48933972369477) (lf 48933972369477)) (node (lf 974951) (lf 1071957876316946452) (lf 974951) (lf 974951))) (node (node (lf 10671579287) (lf 1117002668079775816) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 720650714149552136) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 999881586957287446) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490069641) (lf 3490125) (lf 1071957877390688292) (lf 13490069641)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 891789699885613068) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 6125012663782550487052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3416479) (lf 108863999901766) (lf 11879456909)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138960) (lf 675621313871790100) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 85232590831888008332066826) (lf 1035926879402246196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399648923) (lf 9372026955618059157562) (lf 103916399648923) (lf 103916399648923)) (node (lf 12618104422856315781142) (lf 16442523736) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 16712106168) (lf 828750302432985110) (lf 16712106168) (lf 16712106168))) (node (node (lf 123705863938193) (lf 1026940571136852058) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 9150666041026793046100) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 765686709349597192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 6272640667264605274138) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 828753601639006240) (lf 1597573)) (node (lf 29140078338083) (lf 1117018060974129252) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 9372063005305799114848) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 7453376393276635529224) (lf 1859779) (lf 1859779))) (node (node (lf 112710479126669) (lf 3490139) (lf 91266445148198) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 7379508371979579588652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698520779) (lf 1103492969312894996) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 8191093036038052151308) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161240211) (lf 85771235541020) (lf 936856480538820676) (lf 14161240211)) (node (lf 16174686353) (lf 1116994970222805046) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 1103512761998884906) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103079349665842) (lf 720657310145576980) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888187405) (lf 136348502523958) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8855419050058031251528) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 666607517547266056) (lf 6510288969) (lf 6510288969)) (node (lf 1148553160883421374) (lf 765694405930991638) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 999887084515426336) (lf 4630585349)) (node (lf 15369281669) (lf 6641602571436743295004) (lf 15369281669) (lf 15369281669)) (node (lf 127007486173379) (lf 747672312786239496) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099008066820014244) (lf 6124985642184786214924) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187979) (lf 3228009) (lf 7231979454286396899370) (lf 1187979)) (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 134700241584150) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 8191147079233580695564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248530) (lf 918828887084204043) (lf 999910174259609674) (lf 954862087519248530)) (node (lf 99517816152213) (lf 1117012562409111606) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 16443179096) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 828759098391920660) (lf 2040053) (lf 2040053))) (node (node (lf 2214846487) (lf 1116994970222805003) (lf 2214846487) (lf 2214846487)) (node (lf 12819308705) (lf 9372026963314640552008) (lf 12819308705) (lf 12819308705)) (node (lf 999919527894007962) (lf 8781325793804024987656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 855766398478565398) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3375433) (lf 828759099465662500) (lf 1105927)) (node (lf 11879637129) (lf 1116978477548355612) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 675616917771436044) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 3252619) (lf 936845485422542896) (lf 1140957193)) (node (lf 7449468967) (lf 1116991671687888948) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 134700912541728) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 909804096448970764) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214764553) (lf 900818890849321012) (lf 2214764553) (lf 2214764553)) (node (lf 16711622837) (lf 8265042167208377647162) (lf 16711622837) (lf 16711622837)) (node (lf 12544308434414017740820) (lf 134703462678598) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 891794097059708948) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579351) (lf 1117004865827602443) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150566961834990714964) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 7453223270889304653832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162395) (lf 1071939182069088278) (lf 3162395) (lf 3162395)))) (node (node (node (lf 221195) (lf 3244369) (lf 1071946878650351652) (lf 221195)) (node (lf 10994466657705893576714) (lf 8486457122796149047324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 1103496267310956556) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 7305604284502109274124) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940553) (lf 3539325) (lf 936859785516154954) (lf 14026940553)) (node (lf 1369155862660497424) (lf 8855392017465150701620) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16040845519) (lf 101166210785318) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 6051225691885624573972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120407194837147) (lf 1116991672963498036) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 5460866824533992112136) (lf 5973385289) (lf 5973385289)) (node (lf 1941693) (lf 720658410730946582) (lf 1941693) (lf 1941693))) (node (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8486511200076538052698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 792708308187611144) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227941) (lf 828755800259641370) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2963c52901b51f4605e87d111de1ee403952b98186032495c52c586ca45d2961c5f523251ea622f80610f514b063e880bca46748cc17f52bf86360f3a91dd23b0495235e47b88d70e3d4af602c91a6874b0d9c1d252bb8f7a208a95cc4c701594ade2fa850ea49f493c1265247802a02f492387a49023228c40852b5821e4ace03581df0299214e46f8852a563043c94352af8fa602f2924c367017a49240ba5193817a143c8c987d0a55b0b9c38252ab8f7a1f2213ec36704f94aa62a285c30b594a9e2e18c16a54b020413e529d8e6e4a72951c905108323dc42052a1910221343e747cd9022228c3e6526d810a03dc15a926ca53f1da447ac77911c623dc47a476b8e6e150c2cd876a8f671ecc445453d8a7a17ea93ec73d24f94a763a48768a537241444dc8f71135239647388e48faf1f5c05e5299912e22b4485488591ee22128e1c3250671202e40591c305f14a5e0fc83cea52b14943845293864a0cde39e8336a5231d4c2e5878aa51f20cc427928d91da458a945d21307a548c619383a306d9484e07a92309203240c4809212a51313cc06d525da4ba0f4a400c0f310014a1e03581dd029549f6192927ca50b09fc05e924710194a0e477880aa503078406d480591be20123dec8df0f7949fe40f82fea4fb0cdc903836c907f240c41f527b81ae0ed2908c73d066e48443b45279901a495417e5277809a46da3e3c8f10f8d48d691a82fca2eb1c7c3bc917511a949d63db878aa42f1cdc90b5273a2ca22ba938c62d24831c7c92088aea4df46bc316526d80aa02aa932c08100ca0814932827f100649ae478880ca49f493c402524d83f20f4a42dc06524c9201e071829d05f92006042804b01551eae025804d036d1e8e40088070f461eac3dc885d24991f563ea80bc8f5302f43e887d50f461ea43dc885b249b4934039526991be216a933c80711462172932c2050495498e0ee926180d6054292fc0db0052053292ec1d30769496e04a925985f2495e3e3925591e22082929c08b24a313b406d524f91be1f52413c7ab104d49360038436a46302140d692308fc7231c3f15243a4862002925c8ef10011f8647887e090af23bc42b52498fc2491e47887d2a47f48fc3eb4191810e0642922c10f0295490e47787b8a483240c46a523f849248f63d58806a477201c05e87ab0fad06560438194a47308141244195822e065291bc2f9246b02f4919c81f11de1f42918c053015548be06188d1818a0ed23d8c7b111a148b63db8788a45714042665229810e0652913c4fb0bd9489627d8604a4471b4c3cc483d8e8610442b247b58f6a20f2903d207107d488690785f8a3c30e5c8f04fcd9f9a3e343248fcaa43f1d743b7476b8aba222c3b587b38f6623aa90ec1e507a5486e03b8484a43307ac2fd52178f6e484a90ac16f0341484e3a4878aa307238c3d6c7ad11ea460a908c8e3105723dc415520b8eae10cc2ba45fd8ef217f490588f48f6f24043db88f391e61de2907d205114d1dc639f8770910f1d543c54835920620d23d7c8870f5e23e647c8778a41b17e4442920b91ee229a904c5450b59481e4818828a35b0ce4416c779235a20b2902c7ad11ea1de2901c7370ed544c635f8433226148062c28433226d47fe0a4835691b3236438f51fd8a521c228fdc7eb23f3239c44348999132240c3f451f78eba1e628fac10307a547ce0b587db8f661f6a8f8c90311311dbe39f876ea3df07e430551ed8f5e20e41ab51eb8b5a1c7c44e88e711b147a6441888f9206223a8f3c7eb23cb239c41651e3863e0c2c06d51e183ea027c0da51df8eb616240a48576a3bb1c8c8bd51db85d60a4a8ecc6ad093e1332465c7870dee240448188caa3af17e429ec8e511ce22a2299c533018e14f28eac7410ac9474e39d857f0a82156a8e8c20b055a0a4a8e7c3ab0705473619f81130275463e1f3918ea3971d141ad839306914726087813a97af47245eb86710cfa2f625ebcbdb0ce62f5a8e4cbd517a619dc5e851c7a38e38ac22b8e22a38f46e4716845b1c41471640091c391de207a8e0c38f070d46fe06180c70bc946f61ca8780a377031c06b81fca37311b422a8e26888301bc22051b780d203ec03c51b5871a0ca41a451b3819a034c01a51b18e7218c48d7c779116646b647388f8a35708341078734a35301bc27a8440a34f0d1409d51a580de1dbc3af8448a3471c1438682e7234313fc06d4f6589e2467a7aecf651df215c47ae519f83aa17923bac75f0ee9467607d919b83a207f28ccc10f02791dde39f87768ee71cfc3ae8772a32f180c8cac4f10a75464e477887aa3230b9c375518f811613d4253518981160f848c445e789de01bc23c83df0885178e2f380d70bc5463603484ef08fa110a8c5c06901fe11fc03c5189897613b4253518789de11f42204233848608cc01a51858e9e16843b551818d7646028c1c7370ef14606392917f873a1e028bec72522f70e5c3c051798b5645de3bc889922eb240c479517384220a4a8b8c7370ed218b48b7c8e3116323dc45842a1854245b63bc881911a623ea8b5c72522d31aec3c051678a3214b406d5165920624028b1c7370e9a163c3b55161823e063a8afc5870b022f928aec7370e9e1daa8adc54d0a9e00d28acc21105d209528abc5c322ab15142d547678e6e1d9a8a9c5050a122f3a8a8c43308e9) (ReplayFast.packedGroup 6 0xf1e1e383c9242606b402982bb056a4ddc3a1939aa7471b3438253a187d60fa439a539f898a4e6a924c08105b249229cec39b06914e6e1e38780a73313bc22153978db21e5a9cac4dd11594e4e416833aa72301ac0ee80daa71f0f0c3c0538d8d5a1a929c5c6e30f2d4e263098636a70f1aa49c2c6cd0d4548ce0359232a707183c317537f81b214d2381c7030f010a061b382d90fbe4a0c9bf801105014e063598780a6ff0d9c0e38174a6fb0ea406d537b85ca0784975537983c246829bbc13d028a044c1a453758dd64dce30c86a4a6e317dc285536f8d9e036a98ac1dd00d64c529b6d2d108514d7e27f935ea6d713ec22451a185e646829b4c4fb088d4d9e30986a4a6cb186433553638d521a929b0c3df228713ec220513fa28613ac89f535f8f2a4d2a976c29b25d94d76192836aa6b713bc9a853598962025a9abc4ef08814d561b69353907e23ca9a8c3df08814d3e0198426a59722b4965534d8c5208929a5c2f30dd54d260178244a68f04b41158034a68b065c09d5343905a0cda9a0c6a50c261884122533f87be1122405c2cf01020a64405533d80e6490c91c533b8f7a01ca99cc4fd07be110a99bc7a710514cd61eb8436a66713bc22453318c1e45c2162c52b0e190b06162877f05814cbe35782c2a65b045441e532b8a421c3293cc2cf24f209fa994c87b0a154c9e3568780a64b46bc3175323805e04641a58244a643225c46a531f81f2131c057531d87be10a298dc299059e020447f800512054c6635782c6a5db010c10180950f9a09fa969c081052e4b4a96ac0e305320204969c20312054b461f283e30e694b3602a82bf099602ba960c1c911594af61aa92b7906a20a2932c8ab0bf1496e0718043053a23fa91dc1030a6946e643b88dca34b043c95e42bd80a60af2481c2cf101523fe03e925a91fb019491d47a981061ea247dc2d1259923de16892d28f47019c3d1427d810209f2478c4dd256d23be16982fe91cf1cfc8d248df80de4bb246cc4db25a1234e03e92d491930b5c93248c788de46e2039c06100e518be39c862e82eb01fc0ba424980ca092204cc07d013109fe040827e82ef01fc0bb417980fe05e221bc067086d025603e8094892b020c24a424d80ca0932249c0830925025e03e8096918b141c259433b8e7a0cea19cc73d06710cf639e833c8ac31cec2b0455f8e76157a2aec73b0ab90a0604082808ed31cdc3b4476d8e6e1db22adc73b0ab518c639c86308c571ce4315462d8e7218b2461c8e711b122ee47388ba9127239c449483991ce20e2459c8e7116521c647b8870902b23dc40a401591be005245fc8df117d1ffe46f87fe915b23bc96047a191de1e82433c8ef1189213e47788669093213c4244833909e20ca40ec84f10391fbe42787ee8fbb213c3ee48ab915a22aa44fc8ad113d225e4568896911722b44454877915a21da432c8ad10c91fb645687ec90eb234c43a486391a6218a45ac8d311691e9e48187a6909b21344614881909a220242ac84d10a9228e45188c89183228c46047f7918e1fda3d2c8f10f49214647888508ffb23c43fe477991fe1de246ec8fd0ef1236e47d87788e3f237438f48d591b61c7a3d3c8d50e3d00563d380148f4b1e9400a47a18f42005291cc06524714ae602b92b8a3871cf48e151db8112476a3bac73f0ee9473602c91cca3a302248e8518780de461a8cbc103232d129e04584a68167021405940af810a02ba31cc7410c710d363a2834c84ab01b412a429381120a4a8b9c08922e5159e3a18566888701bc221407980d201e2056c085015902ae04280aa81630214058414d80d6053231bc7410c6d18fe3a0863e8c771d0431d463d8e8218f22b5c7430ad515963a185648ad31d0c2b4434b8e8a0d2a1a7c745069d0d263a28348a2c3021c8b0418f810e063a0c6c0870319064e0438192888b01bc222444780de111a98bc75f0edd46d63a291b4a3530f9c8d4515980da456215ec1ad05794c561799288a6271adc3c0531183a249160359244a61f187c01a530d821e053e035814ea6170a94984c82f1033234c40c53078f021adc1ad8244857b03d404280ad01560af435d93049e3b0e543c087230d490af607a8085015a02ac35d82bd0f01052e035814a9d233a440cd81991c993a46748819d1e39495616980ed05f1202e405827e82a301ac0e88150901b4954406484b872a45a21d2c07f038e0d9c16e820506a60a0440688f110960e92982c39505853d963018f64889301bc224530383aa17b2980c1d50bd54bfe8dd85eaa5fb0e3c1c252fb8d9a1e7297cc72b0f3521b6426886c8fbf23bc3ef52f780fa038c14e804301294bd6018842aa5e7021c0ed92eaa5e3044401a52ef80da052e0e8814aa467074406d518b806610aa59ec051231502f605e86f324652cee59d8b3d0ce22ce2125c0650495493e0328353249d4bb608284ef01b54bae08292e989e2036a973c30701b54b9606c83b4a5c70b941da52e18de6143296fc0f903714b7642b87b8a5a7018496947d3817a21a43e9524fa49e02f291cc2d72471216642c886991e221a218bc31701b54b6e08081fca5b301b417180daa5af13c42f652d5807202623d4c0e909c21ea2969c2ff238a48e2967c4d900c20f6c96752d180c24b3e22c8436a59b03a4273864d0f514b2e43d850ca59303dc386523fa47e)) (q (ReplayFast.packedGroup 6 0x24a64948127024a25a2494c91d025224a2a9ccee71c6e066c77455379dda0d9c7735535864e20d4a99c75b23fd54be2a085830ab93c0e4e08f032a5e24d40b789ff1346022c04385bb0b7a170429f854b13de54c63ad81490b06049c2bb91e90ab954be4d18327072e0214043835b12fe1cf40db8123235954b619c9525906622327f8c085010e06d2781c085010e3c0c49a839706b625fca96952712a6549404580891cea088c9b38a229ceb021404480871cea3fbc14c8ff0aa5b0d6c0458019011200ac78e952ba6ce0912a94c54b0b79549e1cb80850112021c1609525879206d2781d5252a4e065c042802900320224043835b027625fc0928e391dfe0a6c7815527832e021401480190112021c131835b027625fc0928e391e0a0a64781552592a60214044952512a60e54042808904c64c62a92c30d0581548e46d87b10ded40961ca80850112409278ec08b01121abc78e55218d6a0b1aa8fc8db2a2f22d43154fe5810a02240438e791fca067c78154fd80724f4627093d0a6ab0c9c9aa5385811602249c25025861a0b1a803d025200d3c663a795169d1b53f478c819d1d1954764208836a3db47b4483551b8a8645de8bb85ac8f6b1ed41ab54ff906653faa8cc085010e3fa473e819f1e0d545e1ab92030f6b1ed447655158e8a51129aac16f26a9544e20d8244aa2314ec268550f864a46b2a86c339256f4adc1ab550b931e164c4ca500b8112021c80590bb06ce439aa84c029019205323d9c7b30ab9541e17b86faaa0b1ec446d55038f5e156aa80c6cd0e114fe639b93f8a9ff23b43b454fd8332066c72350259d86066c81254fb80ae02baa7cc73d240953de479883f06d553d610b82190e6953ce2e194f19136229c2fd54efa8d20e7405654ed820a14e23d0c06504021e82a75c08309c622b2a74c2dd039a1f52a73c0e301da360aa72c3e90891538e02980f7055602baa70c1d906fa0632a6fc7510f11537608094db83a6036a260c4c10f01536608094d783aa036aa6ad0f308ca440aa69c4fd088d534617082a9299f082c14954cd9d9e01047aa54cb809e01e2a64c6810cfa2edaa63c6770cf619cc5d84901920223828b7c67d0c6245bc3b454c5a966036c0438386a9871cdc47a915c91d31ec447454c19ca2057471b529ba53616b2a5fc6a70d5a129a952c297254949e63799278a97b169c24947cd85321f32a5dc2cf05a23a8aa5cc05902811f3604a87cd254952de3308254a96b4aac04a54b381120bac06d54b18d5a1a82a57c11d245152b602e8034a957080c14d92a4a9530c4c1ca86bb01420b1a406c2cf05f2203495254a7859e080c14b827ea94b13a43238436a9471bcc17f54a183ae527e08b814ca8ef13d4a3b549d86fa476aa4dc2bb293303dc0575497815206e2a49d49307a552568b28786a9274dec30554918c1e18b2a47c5410afa1572a46c60f0f4d49c63079270a91722ac485548986c21ddaa43c23506910516088818c827f051400d813ea90b104c31b54838e7a23caa40c72f0c6d0dbe3bc884906dd51fe2a5883ca8fb152c2b2547b85da4742a3cc0f90a7151de1f38442a8eb1fbc0d254738e7651c63d7855c8ac31ebc2b0546f86be1ddaa36c6b10e1910b639e88da8847108c00f842ca8d7236c3d886fca8d303e4057546787c21092a32c32328c720cc19b546190ea12d2a2fc5c50bf551762a58566a8b746e425b47ad8f5a238ca15545986520e1aa2bc885116218ac38c855aa8ab1504442855aa8a7152c2b45451830a06daa27c31b0e0d513620a856aa8970e4c11e834ea347040430281d523455126295860aa88f17043c3544587261e02a21c3930695510620d863ca87f210c8f291c2a87b0a2c8e0543b8c261a7aa1cc7270f0150de0fc83cca86b229c2fc5433830a16e2a18c617006950be3bf8704a85b22748fc855ca8571d24901542986360f4aa13c41309a95096428887ca847238c901542191ca157438a9202a83f04d42b4541d8a0e46e425a43178a9616da182c305062d506e0f28606a8330e3c3c046db8db6036aa0bc1f703e2036aa0ac6a90f01504e09b834ca82304ac0d2540f8b024f92a06c49f0b6d502e2808604a8131c8c34f5407907e1fa2a02c7230d41500e14586a0a8031fbc3bc53ff8c2618e29fec73d11e60c9441f8370a7f71d3433e93f991ea1d9a9fbc28b07014fd618a8708a7e70c941b853f18e7223ca9f7c08300fa4f829f6c35b069d4fae2c393e98e6e4f9e3a393e591ea480a9f1c30d07954f8628384b4a7bf07941e753dd8f260e0a9edc4f10a62036a9ecc5430b5d0036032885d24d248f43ea800d04954f5e04184e511594f5604280f501b547868f0839701b602140da53d380ae02b29e8c3db08be4f3e21b92dd00e54ba60ea810325d14f3601f80e908d601ca9e5c6190d3d4f2607184af008a02629e3c04b01594f1604385db0bae036c011818ea787075c08b818ca7831aec26953bf8b6645829dec6ef0c8e1b129ddc111039e06a40c653b981ca01142588098a6cf1aac9b353b7831a064408f85b6a4f30a5c1019278a76b036429b53b38f7201ca91fc07f00ca0b740e3923ea763484c0d6805305760ae415a9377275f1d0c3c053ad8e421e029d5c03d00e54d969b286eaa61f188498753a989e217aa9d3c0310226045422486590cba1cd29d2d3111f61) (q (ReplayFast.packedGroup 6 0x174c50a492d8a0e488248fc3a10116021c4968995126e2644778898f123e17042dd491f8e7623744458085010e15f42a0897103ca157409181b1123e0664a8c4937932a02140438937123e0e5c49c81b5036e079409b85c312ae16244c5c73d12e3483c2fd4939926e247c1cb8995010a021c4c7873b036e048c3d7948e926f05bc4ca85a5019a032404385e52552170c44f8cc911b924b627289a3074224b448e891f02de1cfc7998938925b0e840458087132216f4395877089cb0e84a84808b010e1cdc49684e512e23ca448f89951e82263c4c589911e2616ec2de89a70b8214fc395872f0e9a160449b88f3240a225c8b288e30aea1e1c3b3842f0c8e1af4332899a93171cdc042808702de1de43f78e971316024c72c81a502a6068a7a0c7431de226440b78f338116021400c8089010e3ffc73e80930536262c7f986ad288a4d02794c3a11e52163c8054f29873e54d447091629e3b39f414d8ff29d2f022c0449367010a00b400c86ad1d2d3c3e354938493cf0fec315497192e2279a782c8d51e07222c2ad49e7923a279c2cd94c313293bfe44588d49deb1ac43c04971923a0e5c0428087036e048c09b89711d5b4a3c8e144e59d5a39cc2724eed8e6e4f92272c5ef0e6e247c1cb84e52a16263c46e888b115602140438eed03ca06d2776c5fb0b82022c0428087036e16ec091953f132113961cb8085010e06dc09b84e49d5b1cdc7568e73131e23cc77891f113223aee0b792a89d6f1a9435386a90dd53abe2f2879c9d5b164c755c7371d4f481447189698e9a480a4a3c6cb0e0d250e90194f911c524de39b88dc925b24e4496893692833c5c783819b1c8924de7538940925b24e41d095091de2250c043892d123205bc0a48f6e925b1cdc0428087072e24740db8947024604dc8c2893711c620ac8e143a1aa120d8478183a1125a3c7449c835b126e0c9c3a789691282166c0948e8c92d325a448e8e73128d25a6778894306b624dc043891912d204940b781491dcd3a9e3a78ea38e6e503a74dc6b31fc93a5e26984d10a3e10a2746c3391cf720cc476c8ed240539ce39b95409be318b44d7c8b5105d24b61d083611e060214044898512761d3c4fb89bb125a238c3b4867d061a26d411c82c0925b0e8449d83611e0626144968921105626ba4fbc395010a022418a9520935f0d6c4ad89ad8646049419c496d86460ce24b4c02900320d6c09d492d8e6e2474a9389b1043a24b4091834512b60c8c19d883311da4612496c3950d8f021404381b687430d84781950907421b1c4c2491d872e021404395428d8f1d3c0458029003202241ad895b06461b1c09d8921024a0ce44148831111e222ca9789ad1de226bc2c781490a8a15dc7768ef50b4e3bfa363c95b06461cdc0428087072e3fc40fc89b1230a238c415953706710e861b08f032a120214044808706b624741cb8ff107920efc4b484e5074224b2272c73712ae54eca8743a186b60e5c7f883c9077e25a4065808b010a01ec044802b12da13941d086c7053a397c1a98ea28d8f3e641a990808743095413083a089cb021404490a5053a3aaa1d0c641038e0e841d186c71d5e397c7538eb51b12018c3d480e91d5a198475b86f109c91b1e320829d00863e646f890b32156018c06f93d12152198485a93d709ca1ee4341807289cb139436388a30fad25b61ad83971fe20f241df89690196022c0428089005625b482690451f023a5c8299049038e0e8412a826100c6038c82d86411bb21ea4828866120ba1bc49eb927e92db022c0448295003200aca954969852a022c0428019011200ac73d83671d7654ac74d491d86b60a541b08f032a12022c00c8089005627dc1e483bf123a25a47398029003204ec042816f06ce25b472382991e8125a61e283bf079200a400c813b052a0214044802b12d2255c0928c911c823cbc049829d13164c1c79049698052006409d80850112021c496816f2a9225b4720829d12d125b64948ef1024a25b24b4c9691e663c841a982591e5124b673c8f6d1ffa40041a9829d1fee09647f7491d810a0224043891f123a0c9c4968e7b06e239e47fe8843053a47949494e7b852a022c00c8089005639ce73d952b1ce924b604580890b1e0524739836726ce24b2739c0891f3d24b648e8295010a0064044802b048a24b41118e9b209927de1ad83611e061cdc045808913ee24749b3892d0446551a4fbc02900320d6c09d9509010a021c74489f71dfe3c1472c81531ce527de1ad8029003204ec74480cb019202141b3816f1d1a0ed41de83b71e1e27dc4b64f0f9e2655124fbc16f0052006409d829501160214044802b26ce049412289f704463c3c0cd8e3c9fc3123c24892469e0b0a6414d819f1fce098c7f04eff810a021c71c829905363c141318efea8eb51d43bc5549810a0224753819d1e5d3aee14d82971d75551e4169292aa8b0334064808b0112021c2de85bb0e5e17ac3538795079d4186471882b252539ee042808705360a5c73d4e9b9d360a648304fe58116021429284d09e27022c04385d70b753a260448fe51d12066c0ce8f129d133f9404280891c820664744554383f206d2a10c7370b26237447c888b2841550647a9184a08b41347c08353208954fe2ca953d8a861572a9dc085010e54de09181b69de3022c043952892d354dca9c83bf1de1) (ReplayFast.packedGroup 6 0x44d2abbc7490f0d55d624f869eaae71614037956900d2388aab8c6bb01521352ab7c54b0bc955b6100925eaad7009c00b86b30d62109aab4c06908ae116422a8e30a8c71d84a31485990b2124aab3c94f12f6088c50f556591c6558e4158336aac3088c31853cf802600149e7555f82b240e2aaec6b10c6d556e1ff88510f755566307862aaaaf0e5418a83d2aa7701ac034953aaaab1ae43c055538a82156aaa8c06f00d21222aa7d337066d55364d7862aaa9724dca4852bba5760bf24e5c5890b1a272aaa2c3612a8940fe0ac903eaa9301bc03580691c5e36ec2b88e2491971d4435f88caaa8b034c067806b2a8a552c0ae95491f6d552e06980cf221255263b8875d0bd5551606980cf00d21dc43ae85eb1c19550e705815b1b5d54ee78b953b1b3601ac034954182a636baa9dc06b1e2e01a46e74f179e2e05640af8eee9e2f3c5c0aa8f76aa6f453c3c0502f82b240baa95c0cf018252561cb81fca29f034c060853b0d6614d289dd14f2272192489d514f8c9a19548a748a5a92a2292a93c78b2a334994485550b802e009435b86bb0489525e1ce9496a8f71cf4910546790560ce294bd29723bd518e037806d0da619b2a22c39b0f01503e1d5938587160f3a9b9c8310bff22ac2ff5333aa4a470a815c06b00d23ecc704815920554c1e308866aa4171d5c990920aa5eb150490585f9252f223c45251e98a824a3c8f491dea51f04a4a47527f8d361a74332525f85a223f23d1c7a30495488e3978733043547ae1c78382a30b080416f824aa1d315940a050d98a164cec43f50bf809603cc03c50b5803e009c01680332157456c2b450a989fa110a852c6190d4d420636f880f8c3219923f2c3e1094d1f36085819d02ed005602182db04060a6c00a880f04fd09f62d9922880070d9c14c827d02ea000c00887cc84fb1f943f188110f9609f40028094a0e30e443c047cd859e1f3282ec06303961f5a829c3bf078a0e021f7c3ef0e69414602d8489084d41360d58144a093108402c863ca08b07ec29386089fff0e740da81b9022248a257dc277091a1a9a53ed4170c1129467ff8846924b2494092812914f92496528812715f5246e822891b02522492822c127024a2592806c06b24bd402e47188b10c554006193816f23d53ffe44f85ac9357024c4d54ffd87161e027fbc6d31feb1d843cb4ff38e961d9a7f7c4872666122a7f3c71b06753f962a586030b724eeca2e4fe18efe4a5a7d0c1d329653db63a487669e83164433f83f928ad3cce3bf8f29836a06cc02980ae9da7184c9b3947b0d3d3aa624f84d29ceb184431b4a0390ee22da4f7c6390c6e0174a3349e1812626ee46d8875097126d61968131069926c68dc88c488330e7435d80a9058d10262048419006926ae0d391fb0abd264600d92f4930b015c059495b811602249b9493b87960bdc37c49398e7a551a467c8b3119d24dea3188b8924320ac19d491f81220214044830d046a0b02489c235069d1396045808926cd09e63b086dd0f3102460488279138213944c289bb0e9e1cdc0458089240a238c3b4867d26ce26d2272c02b0196139412a83a1012209e44e089850e9e24eca8480bf010a00a400c891f1352244c1cb83931242256c49b89b11d3626ac03c813b0126168c09294c11c1524de39b859d27c9244e49c831b0742033406580c9017e0f2c1e983b50da61d84a2787970d66244a48fc0910056032c2728255127209e44e089850a5639cc4d844e5811602249b3831b074209cc136809104f2270449d80cd0196032405f8019005609141c983cb07a60ed427289b712721b4c3b0944f0cda1e5c359847d1227180c29a44e5936a0c6c04280890ce609ee85e8ecf05324352048c3a102e6024213cc3a102e71dc406680cb01160224394875f0eba3ada0b8c1272a5d0246048891d123e13941d08953126a05c40b989ff1de23a5a0b9c91d126a05bc4a9808b010a0064044802b010e4d9c3568e971446134435287430a3e18643c089d7145a0e4c33a897f048a088c7fa417181160214044808713c2024c9b381711cea27fa0b8ca2313c2032c0648085005a00647788f1313de10ac1da8a3d07f60e8c769409189ca24dc1d089911406278477889ff12a6244c045808500f60064044802b010e4d9c5118ea9126a0e5c0db813712fe09141118ff31d3241c4825817102e60244047827904f63f82754c9e1010a021c0498e7582de39f2501cef113fe254c06680bf0116021400c808900564d9c35686a31446134c2688411275e14ec1cb83930e0224d44bf824502de088c73a499189ca24dc48f832713de1cec4c88a030116022435686a50c1a18648ba8759145933261cf8a158ec2488a501c08b010e14fc2a185bd13fd2646272893712a6247c4c880cd017e14e44f089ef019603240458085005a006404493671e1e1aa4511842b076a28f435183fb07461c0485f8ed3053243624fac3930691269e14e8ea893230e8427289371422264451b831b132b1aa4386499193c227bc045802d003202242839367144610ac1fd90f092730e8406580c906361c2c38686d30efe24e24c7c60f0e7245d249cc3b5079524de1d089390b82255c3b9893692af022c04385ba92730e8448f87730742542406680cb01920ed42f58089010e4034874836702923e8249bc93713ea172c50149378b86)))) (q (q (ReplayFast.packedGroup 6 0x12ec263912b1dba020c27194eb007248d43e28097053a065c8d390789c4f112c4e54d89aaf6252603780691292087c2258d89139601bc03580692072388a6c4c21f00de01a46c48e2318a6170471381af089638c42288f5f1c35362610f85c11c4e06bc2258d891b0a112c6c493d70f01453e22d84671c2d06be0d786069c4f01bc0348e269bf71e041e28606921b01bc034890d1bf6389e6ce8da19b3e116c6d04dfb921a5624abe490d843e2434037914f2ae601ac0d78dfb08be11742b98fd89bf701bc0358dfb08e6389a8a7c06f00d601a48a78e230ade36d28a7c06b00d215b481cc5731b7125267028e0b08b6383a486c44b00de01a44a4890d2af638147058c47089e380c7afcd850f012436037890d1ebe117422c91029ebf43dc23790f4925f01bc0348e35125d25264a4821e9b1b363488c847322353636234956e9293112c037894927ae36346ffcd831abe11a46a74d8388a6117c22e91249293170422587810792181c8a7858b80de01a42c588c71b0625247104d8388b61174716458b8b1637fc4a4458b80de01a48e38e30843f087c6c1845d08b23d7c2c590392976440c0d7860aaabf081447e54bb9ebe162c10f8d8308ba40e4a5d845f00d64104a73c1591fb152ee30181af22114966111833d135e18c281cc44b08a6117489c90391c6944e69eb8d52a073117422f845308961e046c291249c6b11746ffc45f08b245126c1c21f00de56142c5821f1b0601bc03586031bfe389e7e38159206d216e16b885a9bff087c239858b1b06180c6fdc06f207201ac03781591f95361606980c1098a55ac29b4d8380de44cc2399138929301bcac2421f80de01a410f91c71c4e01bc034892fa38e38c40378069238e1154716434392024a720d7c023002e0d0c0d7813a921b01bc0348e051c161154704421f80de01ac034821f1c0a36bc2b88e0a843f162c7af8e350c0601bc0358069121a087c497845b1b6a056c6e9492f843e01bc034892f1c4d20863fe8820925f01ac03485711b7910c6713844f1c39087e03480c10896034c29b8c531bf636447188dff0686008c00b8d8500da01a46f6806f1c4619346ff86031baa038403e806b1b7206fc2188d830e0219a47198263129225dc16f84e91bc2087c47e443180da01a46f6806f1c4619343bf80e100fa01ac6dc81bf01a2009417b82d10e0e10c414c8df705260de41c886cb1b92066c49744318dda017c21892349bff01a4629806f1c46112c3c08e312ad6114470d4dfb8182005ca7794691b9b1ad43c0490d80de01a44868dcd1bb3388c70d84511c6137364868d8980de01a46c48e1708ce389a6c4c0691b113636037806918a631342278c4a9b13113c22d8e1c921b3d7c2c58e35095212ec26384c508964f5c4864d85873a04ea6c1c06f00d2360a486c6031ffa361448683450046005caaf87809b0b01bc03487810786360e6ff8dfb08b637f2486c2f7121a0e54165490d9b0a01a4a7380d100d60094149890d1b0636246c68d8f9b4e37840ad8dcc9b1b010c92c80989b1301b403482d1059e37926c1c06929ce01bc036806b00be36346c18d8f1b0252ec0df84e1246d36160688069004a0a541498dd91b0a0a5c6c44dd985320a746ec53d7804e005c3a18741085138d603780691c5e389422d8e349cf7008c00b87450e860502502ce7b238519b6013801708521adc212458b8cda4f5c2c5845908be10ccabf8a088b174f5caa28a0d00d2162c504867b2b1e38c22c5d545141a112c06980cf018201bc03495490b1617ac71894630a76471a336d3d72a8a283403780690cda28144f185971c464464ab7c46b2269281633680d3019e01bcac791332ade1592336d3d72a8a2834037958b0cda28142809545141a01bc03489e30b2e5632336d3d72a8a2834ac889e30b2e112caa28a0d00de44d4336867b141156469eb9545141a562c0378a058836281434091352b1f4f5caa2858b1419562e22580d3018201bc03485352b1e562cac28e20ab1f112c06980c10a6a01bc034958dab0a388aac5c06f00d2231aac2d58508de11c489a5585a25a11cc8974f5fab0a01a40378f5f1b395616ac2958988be11747b3558580d201ac6ca85711b3d544e3d388e0a7af01a42f793d70b0a367c2c285ef27ae01bc03495131c4555a601180170f025454aafc3970275544e2c2956927ae557ca899584ab0f114470c55138896034c06080690046005c0128e2b18a637847188535229e0d14a5c84510276386c3c0839d2a2556169eb80691c15557e9eb955eab07184431c555f8896557c8a7821d00da01a4ac1827100d20f0c3c08c5908b6314aac1c06d043a01a413754458e8a5112aafd56900d2161471553d7aad2112c9eb955f2afe1614336557f8896034c060845d228a4524abf853aaabf112c239845f0cdb034c06780c100de44cc896866d0a754f5eab4844b00de4f5caaf84732b06357c8969037229e54aaac1c47300de01ac0ac8fc6aabf112c037912f229e358c0358fcb2abe54aea958780a7af1174aa2845f2ad210cc9eb8a2aab0320ac19e557f81a6033c336557d80de3d7e7af84731eb519b6a3185ea8cd319b43948668aaf701bcab9d57308e655e622e90faaae743dc22f910aa7af475c3b64e8f85be4f5a73fce7f1fd606747474e7f833e066473f5569aae611c4237956900de) (q (ReplayFast.packedGroup 6 0xeacadf55ff8c1e402aafec5d30b5557eea0081a6abf3183c338951eabef1ebc2af55f5919a1bdaae1c30d2b8557ce3a886bf0f0d57c62e191e8ab0309541384e35ab02238a463ce35118d57be07892caa9ab535470555ed89f21c22af5c017028157a69f992072525579e2c38ea69203240490155e587f2474aaf1c30d0595578609584331eb552363ab948ca9ef0c94a7b55df8b023a9aaeec05d09a9576e39e812b28e157667a48f570f0a3d4aaebd1e50671575639b873b1601537e35f94deaba7073c06d55d1a40a238c94e55cf8e7604acae54f6da40a238c7b655cd835e2572ae5c82d067929c6539867d14e157262c885931765571e11c8638ab8b238c3b355c384720b2aae0c1af139156fe34d879cab7b1d743cd55bb8222050aad4c73b07e61504a81557b86221c32187c30f05954a8e1d1923125461e22aa5c71d067151d639d812b28e953a6338954aa1b303ac86c400385a6000a00ac07d00294d1e11d9346a493071c9245323821e4c8a47fc0e311fd240e0408902939719cc4e554a381e2528aa6ec06529d14ef627493bca78b076c9e253a789fa4e9a98dc0e3263523de07488f6a34302148d04d8d8d5e55ea4a4c04312911e9603287a49b13117c6c44d839b063632769c77f1da5532633994c8a6b303949ac42e585ca5372a98c5412a614cae359932a91e303bc47848ef81da23baac8c4d92b2155ce0ed892e9ba703dcab940418082374aa77c671292152de17894b6a89703e4a77543b8d624ffa9dfc35b2895234e06f88d2a39f0e2c8e75173865256a250ec6ab2875047e0ed811e92eb076c9df496185d245ca4a6d16d0549204e35488130d5628744b086af129a088c4ba55b980aa09124bac07d010225d44a655b78caa1e8aac6c1850b7551860c285b90e660e1a740c07f01024fca73cc4ff13cb0bb406d493fa3ce0ce2493c5070bf1204e4b0873d2372258449f808300fa4fbc25a88130a0247bc4b0893f28c21aac03e8083096e4fbc40984b50a0239e435784a9027e182c0fd80b113ca24941fd8125124d39e6041807d127e12d428084b707e64fbc40986af00fe0204305856b0aca0754909854b2b1a3a0434a8e78a8c351844b055b58d2a0e1aa30c93f0e7a020c03e95b511b65184a058812ab6b24fcad9d3ef10ea10b2a83c72d0701281e3ce83cf0d7a541a4f9c22305492796041807d0102390434a8e4c928b1d349fc4813927e020c03e80810d5e1aac4a28a0704460a9440b8813103647948f88877096e0fcc1fd89e513e615a4091833c93e701fc041853f0a9616bc4f955b183f21822ad7c1852b3124fe355893e93b345b4151493f927e1ab44ec493fab5e1abc49f55af810201f41118975854a207439e8778927f1ab449f496b825254ba4b3c7530f0d25864b5873911ba1ab44b0808300fa21dc44f896692d71aac4ba4967896e01fc04183f307f6259c4b58564ab5b1cac3b7496b8a7e152c2d7896aab570eac3cc55a9871a0e02ad3c7310cd5569630986ab0c7152fea5f86a0ab470ca41c68382a79f03e405847a3a79e1e8aad0c0590285567e1fd89e0ab3b19fc33c86831845471e30886649c6b38d48e348c79c6a38b44638e30ab0b2bb45c7812b14d938d671a9584a98f19c433f867d177109f65d994c7175d047e08f827ca34301a407991a0a78f03cc9e3559b809a4662accc54b0b71565e0ed8144ab2b187401a55938b264fe2ac8c3d90956124aac7c3b507160e1aac6c1a922c1562e02484630c520ffaac3c117250d55fe356861f093a1a7a6e6c39d1b9955f61048254aaf70a2c161519385a603c437a9192aae70aacab7c0570155509626d83d708c212c402280e50b0616241fe94250a1555ae2c185890b1e2f9a4e5c74b0c1e272aa95c5810b0e278a805c32322e9272e8058768835f01ac4e581af2a56117422f8fd8aa5701ac0348db929d7116c6de54bb8f8a213c24a53d78f921ffc112520f8a86156a8d3c803049540e69078600925f16d40c741af925e05540d7492f925e15c44e5492f80d2314c8d389cb035e112c0a98dd5125e386c2268e2b02460f14a9b856b207124be4e5844b035e01a40a98dd5125e01a462993d70c0615cc71753d79b0a54aa8d3c1af00d2469c0aa81571c15469e4e5806b00d236bc22e8fb4a27321a424a4fcb89c20f6c24a49cb835e272c0aa806f00d63f2a876c2d124b540e60fc835b12353d7e13186389c4f11ac6a74dd3833e374a3d2c081040a1e926e9c0e1012d272e034806f139638844638e229397272c034806f00d636d40d78e271ba53bee39585669c4f01a4037806b1b6a180c712856f1c45272e034806f0896272c7114dd382a6374a15ec3c724260acc15e4d8988ae561a4a4c29d0131243622f8efa8b17056478d421f843e381423490ec843f11742278e02835f162c225821f121a25246c48e271ebe114c22f845d227217048928f671b0a06bc3c04f5f929201bc0358f5f1f973f1c2398fca9ebf252410f890d1b12389c2e0856f089601bc7ad8d5f035e1e046c28d8c9c4f389c22580d3018214d4254806d00d601a402f8023002e3d7c22f8d831ece438c84f8fd90976131c07482d10396450477194eb007209bc3e28097068a4d127afce270896034c0608535095214ec376806f00da01ac02f8023002e3d6c86d8fc7213a363407481cb05a2) (ReplayFast.packedGroup 6 0x56fc2d64b7f87f22dfab73c3392dce15daaa7c3232a9d5ece3a985450ba64a6c3c557b1864604a419c57af8e7649d2bd6c3230eb6230abc5c2232f155eae0b681b2af53219445b57a780b24d22bd2c57d2c8953c62c494f122ad5e8e0918166af43141c81c56038b2a04a447c91ad23f2580abcfc1292b955e761f9862e914b22942fd579b8eaa49d2bccc73924e94c2e111930aaf2f048c8d655f58e724812454c73d24ea1c5c8d648939152224cbb04f418a1219fc7a095f4af2b20ac3ec5793a3ee13fcade579182921d6c2a285c3255256feadf8576af1f13dc2f245238a26148aa94c1852a515e369688426af170c8ca745789912e23721afc35f0ee55e1e2e185faadcb15142e196e525515e161328484af074e84224552d825254b2bc0c1b3036a5dfe0298140aefb5c8c2de577b81ae14d2bbcc43322695dde39b95deaeeb046c0a75297a52e17e2bb9c7610f315dc606b8538aedf56fc8ab522b891a48aabb6c5cb244150d6a1a85aaaed708f431d57698e6e57427b6c7371ed95d9e8f885acaecb5cecbb1c057036d5d862a285c323bd5d7e1919756aebb0874b49575b87e6540a9a1c21d26855d6635f86f8aeaf04a48d65755818e17aaba9c12303655d46280974f8b8217e2ba6c3f3284554fe094953eae971b6428d8704ae9319ac12d8486ae8f17043cd57458d6218faba1c4b32e8321d4444573f8b823fdab9ec5c12e09475e8eb9202ae7706cc0db80f5015d109600e803308495ce6028826eae6f08fc31f530ba6160cdab9ac7550f115cce2d08be88b232d142c88b2eae632cd42cb8b26ae5f13c424b84ccaa23021404580bf019a54424ead5cd035e5a7c4ea572d8a82540ab95d145208217d48a45729ae220e02b93c4410cd15c963a793f8ae4713dc2f55721879a098c1e7571f8a721212b8ec1d303655c6e05781b8ae330e0c1c280892e215c5e043808907095c5627f919eae270c8c8d65711865e0cc401a564fac9e5c12b87c3ab07995c361768798ae17179427f8798ae1303642f257078d321cd2b82c3ab0f35499646e85cb0b0a4992aa5d54b0b595c0e2e587530f6f1edc3c34ef58e823bd2a8cc5cb0b0e5464abb570183ea0f3ab7fc5ad02da0e0ab7ec66b0cce5bee27e8440ac0f1adcb0356f984b619a2898c50522615bde0b685aeabfb1514afe56f58d6e39d2b79c6b7083639d2b78c74f12855bbe283809309695bb6308863aadd7172c90c56e9844646c2b73c82b11215b9644e889323bd5b8e47987510d7e4594b4656e18aea56fe449889caa0f0e2cadf9506aac74a748b888e30e36558ab6fc1a9031d5b763a18ffcadb7106cb6cc6b70c6d5b5e2e29274adab088ca3254018e7a5002b5fc2232d7d5b4e19091ad8e7a46b2b68d1e51fcd5b3e12f8668ad9b2cfc56596cb84465a4a30ec61d0e695b2607b8708ad8f19cc9fc56c5814a107426a55d78e6e575ab61c73107015b0626a8801090914f629e9202ad7f23e4b5ed1e511660cecb58862e927f0c8c092893f03495aee2a5856528ba5ae61f0805b084d5ade30b822d0c71575e4a188f90e2e575ab5ad1a90cd15ace2e585f8ad630fcc09185689be337c419e556d81da55b2b57c0590ad15ab61b0831b04d94fd635a93f4ad57161c5f1529f8e764a7a781cf03116d5aa639d9204ad4f228c42e46258c4a45d2b52c3fb2a055a8e02e8428ad431d2c4a154238a86540a46bc32311ae508ab4fc74d12855a761fd95f6ad37024c0d356998e421c8c33256978e823ff2b4ac72d0e621992b49c3232d231cf49a155078756541ab47c3fb2cb31cecb2c568d8b961e1ab45c3230eb21e9ab44c31d0e1950c631f8639083e50c2b43c50120715a162c38be0ad070c6c1e55681935e0cf2956d2ad0e19592639d9648aa071ceca81567b8e7659ec46e567f86364caab3ec2232acb55948ae566787220614b3355cf8446573ab3dc88b12d559e62908b2eacef14943044a038a421c1249bc2230c1e0c8c49b862e896f12dc501862eac9b1d2cb26567580aa02cab39c2232ce30c8c19b5461872251821f7c3ed07dd59be11195caacdb14ac302566b84460cf2b34c093096d599e2dc96658e4a1e02a32d4650ef1598e39585b8929b024c4a6545b8126516ab30c0550159597e28084b4acbb595c19d565b86220b0a7f9c6731fe5596646e882d0672222cb2bc71d0abd595616182c70e1a08dc07c80acaca709d49e382caabdb13b4af656518aa6062c2dc564f8e5a473ab26c6730ed1592e39e96498a8251c2b23c57d182959161fd9552ac871604b20c54107f6540ab1fc5cb12e158f611c82c2aa0f541c3cd563b8a8a45d2ab2c3232ac9029e05382c6ac7301fc03e9474ac6f04ac0d291fb291d58d62768604ac6719a43b155e3872a578ab18c16f14d938d671a9202ac5f022c8ad85650ace0f840978034ac5b19f43408af0ac571d4c2e99274ac5307ac81c52f1811615942b383e125e1507e20e941eac4f044409d56258e6e1ce45885623a776181ab10c1af13a9587e39b873d12f550d644d9434ac3b05b49f9561b805e48a2b0cc3230675148e29180daac2f1494302561586220b2ab09c031003e0502b08c12b2a1f1cf4a87560f911622dab06c7610cdd582e33b8ff29753164c2cb8ba8ac130e7c9165607882639d2b02c1d7022e063ab01c71d0ab95806081853aab7f))) (q (ReplayFast.packedGroup 6 0xe8c4988185137928260a4899e93c71054aae49938b9628ea4b7c0cf00463ff43c08397031923a609591ac8ed323a43b44435b14610d2490c3250f4d1e8601e87a12765244607580ef02d110d65048a0d00de01ac21a858f1f8d10d6c52835b141228342c7806900d63e34c528921308e005c011813b032e25bc6dc8f7d01ce06bc488805f1326278c0e082dd03da1fd43f887bd100a22b403984353129278e1918a091e322832490c06b00d236e40d7891101a6033c06083bf03fa0d6c1e48fbf12de264c7d4835105ba03a44908ef7025200ec4f1807328ba1ef42f28fd709ce5372490c19703ca048c0d681671cd61f6492d8920b14b2824506806b0b1e3ed27c6c06b00da2824506858f1f212826037806d00d6551450498a31f1a15b47c858a38292264a504c99302920d84037806b1f723ebc326931714111ece3d98766b1431ad418a8706b13f515447153f7871e4fdac4ec2f70795626e037806d0cd16266a01828b2d85500e35794029ceb105473a552baa5627ac2be8a0cab870e54ae142bd8ef60af2a51c2d5294561263549848a78302a49e057ed87265fb2a20c6b7288146860f091a09b1b0e3c6c6494981c62522754c6ad1d5161361c6984cac4b1cf4b12500b8e7a402ac4bc2ad23a209141768a1cb12b001412545618e761582181c3130606036aa96c96b064a54b2c49c12728e162460268078b11f1cdcbe7588d8b1e4fe2a43c399290d1ba63b086e90f31622e1298666b11304ac8e1588787321e02c42c1032511620e90a91e7238562060fd9878ac171cdc47a960ab0ff049474646db8db21b6a8fdc543024e15748fd9214b0fb0f2cc3dc2e729b161e61d783ad01b561de1d6879905ce3f82c3ac5d70c115c3e1c5970eb0e73d4470581551f690c3e2e28886813b027418758718d4261be4b0866eb0db021404584d2b0d7021c04585bc9bb3360c6ec5869893e16f2717d1492266117c717430986121b5c385586781e602bac32c615081e18dac31c39703f250a2001c0e30005618606f94fcb0bf1ac43a0917aae6f1ac421097368cbf197c39a459d872e07e40dc455f8a86157a2c8c59d0b2161762a5854f2451616e0e79228b0b3016c0a0583b806a0604b8c4243848660eac2bd0751d9e0a6c85e58558b122b32aa0cf171b9e55046cd58498d961a82b0dc9612d6942ee0438089070d428e3588638934f428c4d3904aa15f586c1495067a176434c14c8ecca0af022cc244ebd83c20e0a74ece9d215e3af414d90669d3b3a7414b829d1d613a7674e829920ad605e0c19816b0a717ac2dd585185c20b9c350577b85c20a4a866c0c32ef541ce8398ecd053a434a836d0cd1d860a74836584f8d62251a9acc04526b16136194834ab0970764914584987c200d2c19c3e12bda129a2cbd83316be165c5b658338b2660cac23d843308b3c7c6cf81591ded610e6ea8db902be3df26eac15302aa3752c1ec3a316b50fb61f684a6ae63174c2e58c028b3b5cc42ce983cafb7030cbed55d58e7a5752c1dc39b3075110e27d8442a9cf4104a738e3082f705ec0d981d1024160b630986b1143a1a94105982ca7334e64854870a8f0b44243c2910cb08315142a08bdeb07f05fc2dc583d96462c9c2c98b2e8a6b1c3429a87068f6b1d243da942ab07708ccc14983a8f530b3c3d4583b825a0d2ac1cc5cb16e160de1ef9828b06b1ac4c168a1cb06716745ad583182361cd2c17c45708e23812c16c6a50da20a4ac15c12d006960a6195832d00694c7e02b931e8a6b13cc29a4a13936a0d3419580349403284c2e18a00b04f1934a7e5825a2b600d40978566b04702a426845918b222cdac10c7630e69607e0bf85bcb03b044c08a8734b03705b4b7255c78d5e571ac0cc09d0369605e2a985b8b02b1d04c08537d874e4df2c09c17d0709604635791bcb01f0e7404e8313058d60362c1858d172d602e00b802700d201bc2158486aba31ce4ae84df1844637c2c04c4fb0911601e2c18bf6afc700a4bf144bd897a1e02c02c7330ac960062c19800b00715148bb58018b1a2e52bffc583158d2c4e339867d1625558e1119562927b06bc49e57fd830a16f2bfdc72b0ac95fe627b8604afef181430585db282d5fd61ef8444afe72c6433f8af2afe309cca65826c985b19d461657ef8a561222bf6c35b28515fae2158480afd35f241a457d787f65f5abf3c4c90c115f9639c882cafc700640a086c6afc32b5c1118b18afbf1d4c94c8786afbb0d741e655bf8a8a56fa94dc7530ba6151494d8786afb7031c2f657d9a48253ba1d9c391076605f41c157d787f22e1abeac3fb07f22df2be9d67b17bd5c361ad83cc87630ec4b868380afa3149c28a80daaf9f4814be6c8e322c55afe19196beaf2f048c2b355e78e6e579ab5fd7970acd565639c96be8c37186caca56ff873e5bfabe5c18507054a6694c85768e3b1c742d657abaf564aa2480c74912015e7639c822311f222cc8f2833d066e048c38d979d0ad14c2e191930aaf9308ac11d8034af8f10f433557c5911623ac4b457c38d661352b49d693166d5f06339924129214a86950850aaf7f1b4c7fb870726f61c1246bc74f11ad5d4e0b69752af7b1ce4aef55bf8eb656fabddd5250abd5d9ebb38828ab7f0524adf48d58eb60c8c46a57b9ae02036abdbc3fb07f22e12bdac5452b7d2dfe1fd8b7eab7f) (q (ReplayFast.packedGroup 6 0x1e948d3528f8d6a4c12940c77f0e1949462eb85b8a43304a4a3351ed8baa58d42db517181d24aec039516f85e255f246bd7c52aa5189e2a0873d11ae189cab24a8d89b21432545c05d04892a26354944e94f719a423e827294ef0e341a64a6b89ee129a52ec13728b929165638595159928062d0859b1581251e2c797fe92771afca4891df11620e7c466893a919f1bdc467862a925724aca448a8e925724ac54589470d522a3433b97689257251c495877f14021ad418d86b1148a2a2452e94292d0609d40e98a4f81f607f2500c94712562a3498b8a8f0e9228041ad8a4f0d562a2433e95630d5e2912500ca8d262e2a3c8b78a890d6e29dc5008a6b0a661a0c28291049403184431d83f3082a280453d516f951e19f4ae88a8e925724ac21a821d24322a248b88a8b262e2a3c3a486a9151a45bc33e83f30d5e1ab45228a772ac60fec5278a7b047608ac8c14a5d86b62974b658a4ea2e31dfc8b886a9151945c630787510d7e53bc8ef867111620e7c8b888cd151e1be41b0989ca307456c2b2503fabda1b3c34f4fd78a524a024a3d489128d3f3625285b6928f2a3c8c18947148a47b47e68a8d1fae2a3c94e903f0cfa2a2cac18a889faf4c5c1b0877115161cb439491cb0c72293c54482230ce241d27e6d1ed27fe2a2418d89471f9a522454786731fae2a2a7e6ca45253a2a3c1b08fcd04ea2004c2b51ed843a3f5c5459489151e1cdcb268a89047a47b45275219843a08f4527873d23db519452e503f8cee4a727ebd31722c62a3a4a3c395061a3f5c544903f043a47b4547929d2c9a19f45458947151947b64958435262e0d8454583cb07a60e7c0e991df151a1c3438382f33109477ea6f927329dd40fe1868395058640fc7e68a8ea07f0e5418682c305963f5c544892b086a4a74b26867d0d022a2c5468a6b289e1c3436a932b05da14bc06d93c7257209bc7efc661090d3f5e11c93fe9f9b4c5c1b0915904d93f2607884dd246d3e5e1ca8315079d3d7602e90569e3312fca3c4a3b914e24142fc86ef0f0d23162be88c52e82554a500c581313e50aa4cec6550c9243ea4c9c75523da221a4c1c39107061c9c4b7c6ad20e125960e78087020649424acc0f125c11f4603087d084330a4c10c869e922b0eec3c0491187ae113c2ac83fc921f1b74c4d49078c261a8247dc6cd0e0d218636686a08f43221443045ff82b23e2229ec53d243e260c4ac83230eb606bc29e8907086a034c067806d00d601a42c485ff2c42243c8b1899d0292238c47088eb124632f46dc8f911e3220ac442888f0fb60e7c94783970f3627242e085e528ba15dca9b81230a92151c7e8833b12221e822ffc4350b12260c0a485fe8dff42441a990e68bff14f44c1806b1f6a01b47c880691b7201bc7e389590646241c21a8fd90bfe1e6c7eb839f077a17347d48f19122a23ea2ffc06f00d21224280898300d632f44ac843501a6033c01180170b82179437f81411402611c8b181e50bfe23aa37fc06f00d21224a2e854b13261bfcab4495993061d6c29e8907086a034c06795cd0292487c4bd916311c623844588835111e25642e085e523be1c642a0896512de51f2502c06d00d209c24b9c6b5237925be1f9841512e625bc31549598f365c141cf8959064e0d5a4f8c39f2e8d25de074807292df19f4339897912ee1b4c4b746ff8dfe25ba4c1c9830b825514b0f95452f9e267a4c1c53d13e2260c50289549307241cb828982940b10d42c48fcd120e0d8403580690f36267c1df874d30862812506c12328a527c6aa28fc9133d270e42983fe937b087413849818c32500a2fdc75323da4a4229ec43500d601a429e85fb0b1261ca2fdc4350b1217ec29e80d3019e17ac21a806f00d6172caa48fd702aa3d722fdc53d130210d403580690b12611c0f28361147625a447188eb110a22ac94789f128ba26f42fd453d920e008c00b81230a7a26047cb8fdf0276270c3b78a3a9387034c06785eb086a01ac3a68a0512d2270c47595af115626f4aa48a0d1fad3e5e01195ea8a7b008c00b81411f2e26f406980cf0bd614f406980cf0bd6551421a806b0b1228247eb453d886a161c0358fd72a92056421a85870ea614f27cbc0d3019e17ac7cb95492a8a152c2dc843500d64d1490c89311fbe06a481f8fd6a68b55242c3854b0b7201ac7eb8023002e04ec0d4903ea433008c00b9344a05f25b48f381a09fbf162421a4fdd8e5a1cac0c2943307224f727e6c06f00d643dc2b98fb49f93579c21a4f978b9610d27cacfb7205e38327c9c22329dd241e21a93eb120d3e36095896c9efb0c941b6499d8b4261fa4c4c99d0a0e2622506c1590bf5241e21a890712f655143ae85cb13012806a9589eb00d6008c00b8141029204a477b49fb93f628ca4dec4350b962802483d489120d264e06980c100de01a441e8539091125be034831b00da09bc00b8025289e62843588244920f267c0a48435064601b403589070ec228ac4b789bd141a264c7cb4a0d80da01ac32386551f2927ee28389dc937b01bc036806b1f99264e03586550c9a3f7a4b7c7611456267c0a487210e561e3c4c985c313f616dc2dc868f12dd264e037806d00d63e4c7e4864d1fb9241e4cf8149086a16243a3872b01a6033c037806d0bd628ec4c987630cd21af43c397df120e242c2a28839115627ec1ab92190b72) (ReplayFast.packedGroup 6 0x1fcc0f286070c16016c0f385ef0e86000414a8395237a1aec04a85ff056e0d146e587e1079e04ec0f08029004604448b3961f059a06f417c80b783da1fdc412409581c2010c04a87c50f964a0c3fb81ed037602dc0e081bd037e587c088814506c652ac0ba81651f3e0df47df41759b6253846d54001a6e236843f9800102ea17fa3f9cddf2a8500063f98da103ca1fd4303860b03ce4dc42f787430002010c48b829b09e2016c4d28d8507260e2c09d802f2ef6377c6f940018bde03849b881e70fea079430586071b421fcc02189170536000402d807d0e86101c23c87f900c606fc0ac815b03da37dc70587f1077a4e3c70a825d0d2a37b416e8f068ff31efc6d58daf077a0f0c1ad813b005e008c08897192ef51efe0b28fb5077a01cc7df87bf03821fe248bc0e1122e246404a937b0f961fdc0f681c1037e36c40b28fbe8fe736840f393710bde1f846d381e526e21fd4303805b0e8605d41e983d107260e2c0f0813b005e51e4139981d05de4faa0bac7f500b61d0c1a2813b005e2a2c20a86351bfa3ff47698780800307949b887f51b42182c30381e70bde1d0c2258dfd02ea4d6c00047e18fc205940ac8fa88fc337e46d64175889613c402d80e1134a36147b98393071604ecacb802f0212587c0de81ed0fe61f840ba8ddf2ef637cc1b38e009bfb079407093710fea3684303860b00b6079c2f784bb231216942da96bb2c3e1aac0de951503da04ec3f981090fc205da000cdfd08960794303860b0bde00043bf84c507a6372c6d3cde10bff369c0b285fe9bc3038497b925b0f9602dc3fcc7f703d90006225805b01c23ff43c095152b2e04ecb0f802f006206f40f687f30ff21fc43e3882725ee0004a958de09bfb3c340ac8df982b637f2000c293312e0b341768001143a025c25484269bc337740b281591f3d369e6f0815b1b4d377e0b281591f6937766fb8df508b637e2000c07d000200e44568ddd09c2377a7adc02f02753c367d48dad08ba3e926e5c05b068a18d46e54f0b8d561e02783cdb91c4638a40df84e111593be6179958e9c3f184c3558e1e9de7607409d4da183ca36843fa4e1fb0a24baa6d0d2b50c0d367e1cb81b49b3b53d414947f5a6e207943fa81610c0e2034c2344c1898213dc2da87e49b2f07641be93b69b2b38942d38e1e8feb07943fa860a921b13dc3f247f5a6e236546ce87f5037a070c6cb94a11e191fd6070937103ce24346ca80390bde07b499d87f49b3b056440681651ded36560f28607101a367c504c15b1b292436225935b26e224346ce81651eb524369b895891b4120360ef85670a9e05320f3ca092ad2079c225880d26b6066c0cf890d1e15365e0e181bf1df124360cf94a108964d6c0ac890d1de5282640681e526e2065c0cd819f2026365a406cf0726e2065c0cd81e7089655a40f287430c0e13c47b9921706c60e2c1e992b114120444a70957326b62034ab1815b29d636d2ab1c0e100fa36e47118e291bfa37dc03181bf09c20a641679236901b4ac402d816501c2056409d8fa91f3e0d144068f88aa570a6416782f8a72353d48ed521783ca181c0cb959726e2066c5048f069b9337246e34f7387722692783c1e72ad24dc40f28f73079a0e2c7838607032e565c225819b26b637248044f079ee6067c0cd93711e0d404e30389750acd3dce0f28f730c0d3c2e7858f089ee7079c2259569033e066c0cb93711ee6159c9ad89751e12365c785c45d1e153dce0f287432ad2079c225819709e236141e7838b2b2e4dc40cb819b03ce55a43a1844b09e236140f283cf0726372402d8f7302b60594be24f73a6c2404a6e5c427006204ea6e4cdc908ba116c6e54dc99b92117c80c4da39b463dcc22e8f709b0b0f0c4d2c781098a485a0f3c1e52e821dfcb26970d2ba2593409895692e8213143bf81e50c0e13c40cd93710e86079c6c2921707a60d744d28a08a42f1c0c55dc1050a6d2826958961e934b07841cf85c1032e0234043814529c24dec1d583d315760d1416041e783ca574430381e1073e5934098956909e217040cb9371082a512429684792ac6021c0a294e12ae654ac1d3937d272251bc0f39217134a289451c81490cfa163c7ec41e780da017c50480e103ce36e47e38f911fb2609c7e741e781c201f40b28dbd1b6a36ac6d48db70c9a0b5c1ed84e1086e49a40f387d4aac7079430381e103360534af6815b06b63dba55dcabb242e558a3d1c64d0f455f168e48da2ac9b574402d819726e2589c02d964cae8f11e49ad574183ca5744303805b032e4dc43a18ffd2b2e5454b26c19b032e04ec087961fac3e57b2b1ac3db09c210dab0fc16502b6368aaf6cdc902b23dcaae8d5d10acd57ae06180d70a6d57460f29371033e066c0cb860712ea365c0b28f0aaad3079430555639572024c5c34abb9576024c5c4546580365192a6ec32706d93c1ea6e94a11e0d55260ed818caa8b077c9305537904e23baa95c3ad27893b9e77381591b2d53760f29540a8f318cc54540bd85aa02f2406c203052e20323d2c2d70f4951960188426a7ff00cc018833325a14fae3c983b4a7bb086435153b381020b3c14b9236a6e307949a2cb3d0c154c1642a87cea5c301340a052b989ea0f9c22451858c924614404884d0d0900360068437001e004c47e529d88aa4dc28d3c6b1289d241e35589068f4b))))) (q (q (q (ReplayFast.packedGroup 6 0x19344cd875514321ce40458089010e1a8c353877f0e5e1cc4c35838713f226dc2e989db874649d24a5c0cb019a032404480871295023e06580cd01920224043808f12971bac6d987312b1e3c32047c0cb005609540458deb09c202146c380871b8602246f28067019237bc32386a30d4e1abc35687311296276cac78da90126023c9248de8923336d43268a190c9a266c064808b005202240a68a29029236ac6db84e107b6246421b4a298cfe3c3c5144da9810e370c0648029021a36a26dac0290192032c01582551b6a36a60a68da89b6b032c01582550ae237b26d9c0cd0196022c0448eb690b3032c0648089010e203c97e88590e5a563a42cd2fd101e032c0648089010e21649f1866490b3203c6f18db31b6a216497e8021019a032c064808b0032022401593750d5e36ec1da53e38e62563a6f1cdb31b6a216497e880f0042032c064801900560ed44fb8dbb93fe4c5c04a82450ae6378a6d9c80f25fa032c064808b0112021c2de87332b1d2166407864100420334064808b010a00b400c8dbb2a1236046db8db50b4a3bc42f588591b663a5c215485987b6138422884af10b210da6dac80f1b6936eea8480211b7615b46dc52fd9b2a3892786ce13309138967098df50121384e0448087142137d61ca93e29b8f022404392fc9b2b022404383a114230e2c1c249ff8112021c1c69458901f1d8430c8f0c8043284498b80871b8e02246fa8c4d13fe36543b0880f0f2a384c01083670efe3ff44e04d9593fe3654c358db5819a03242f64d958196032404480870e561ccc4078d950f2a563a6cac0871b8e02246fa8e13071236524ffc0871b8e022c4ff4021810e371c0448df5004200b400c8e132e3236561b389c0942336d4508817386c205ca508ca230cea19c44eb8a372fde3c3c51e80cd019228442f585cb1c4927fe2dd8d9513fd36d60648029029a36d40a4899aa8631adca1858a5806600c419958a3803a01e24dac393136918763b0861caa9316f4aa485b6af730e74bdc589f806a062cb8c589d85160e3c6c682c901ee02b2586cc59161a35c2c4dc4f9269546be8d794eeb04f609c58058978e7e1d0c3a28b1902522fdac4ac0fb29952c3e22c8465161d61f62e0940cb0f71c9c3be877b0112021485d82c70121619e27e9232b09327dc04857c58ef61c32589c4f90b6d2c3ebe28d62961b11646b1498d96262c3433b8b0e92ab1d0c3a2898d02522552c13c3fb15ed5ffe07580e91a554b6696c8666af9f13dc27f869ea9ff1d3ca7f96708e371c6c19b57b986065ee2920c1f90c0d2a46920862a925724ac54857c59aae0174aad579388d2355aba0c2012e1b0b4412544c3898610aa488c487091224449e9c4c727a5593623c8d56ac3f04ac57b55ed8e821cfc3a28b1102562a52a8fc60f2a3d57460168448ab8b12b486c55b78e7e1d0c3a28b9515e6565e0958a72ab131dec3835573951e04ac5f355698e7e1d0cab5556382562a3aaadc7410e864c72a95c7410e7e1d0ca955543971e19f45c9552b97de2fdc33f8b94a9d71d0439f87432955468e2cd87410e862fcc8d196ab0ce65a12a70ca830252295a494c1230efa1d0c3a286c7125152ae5f7947997ee19c45fa4bf38e821d0c5f986770cfa2faa5f9c7410e862fb43398bf2a8af2a5c3388a98a3471dec8d153eb9d1e1c128d1c52b058a468ca24491181f203cc2444047808e24426b0c5710ade358205ec0f101794f5e3aa83a324594dc630c86a0a69f42547dc835321d54cee1ad9682a5db07540e7964ea5330eacbc995bd23ee0e2c94c52b586c24f8a94cd87d2e1d499e3a1917ea4b7607401a52178dba18643b08666a0271ce48d74fe987560f2a7b9c5bd2b2e16da78dd4572b893c4635e95229e1b1b743324f09803a4d3a783c05301653c062c094229d7b106c2b24e8f89fe61ea745c49f2b1939f60ed8ebc9cef1dfc0da478b8ea64a643c54e338096619a714c05528d137f602d85649bf30e8c193836a9b431abc145838507021cc408e95730d490ade30c984881c3368407082b69be71adc31f4de1897e014ca344ddf822204542dc48cb8ce2232a6e5c525099936fe36593ca9b5b022417698849b4f1df40d94da1833e0ada6c2c19f033239da4d2c58317e92466933885a922f476cc268a1d048913a627495b6904b00fc1ec84af2ab61fe606f80728fef13bc22347f5b0f21e6a3dfc6050206181a3b4c7691c9513062608e3e8ed33c6c0cd8f0889833c040cd8f10856f3a2c0cc8e7c83cf1bc456b40e1833a3fa2068c7690df902565118953044625fa021c043053a4f5c4a4405f87260d141e9400183ca17bc3a1808d26e2079c3fa86071b421fcc0008137072e367c3c084c1012a17fc02f83bd1bc21f8202fc0e126e21fd46d081e7000204dc0f28743072e1e04303808d1b3e130404a85ff0086182c48e87f309e2016c2f783cf1b0a112c2038479056e076c278810525b2038406892f300be1fe434887f702b638543df8df68ff31fe46de8db51b6236a46db8dbf0c8e070416e84e100191fe60df815b03da38a47198ded1d1e1fc23fbcdb11b561efe16c92ec856f05643df40d181a20b9c17098250c421a9a04ac1e5123a0e5cb9081e50c16181c02d86af012905d601c88fe812b18d42628a8b004a00cc107820b084e14b49bc86a6800303849b887f51b42) (q (ReplayFast.packedGroup 6 0x31740078e3b02b638dc72281d704c209a41338e391c7e39547218e3d00fe019416e820101da464c47e923f27664abc3fd881f0c9619141a88e4110d223bc37a8671235a237434d9175044e21dc72683dd009212e424a545983a238ec72281651afe075c71c807f03be394c0dd84eb1caa098413482671c7e390c71e86492ad950fe72894c102ca074471d485990b235faa16c0eb0fa14f8e2d894bea6eb198491cc4fd0891461608092329eef13641ec8494801f21640074a8d85e2619a42cc2611c89003e0078e5090431bd4546400f9caa21647259185001e393c01080fb00d2208406a85711eed21660078e4f08fa2162410c4f325d248cc91c400fa6ea461472a802101f601a40078e4b09fa4f8c720882101b648cc0ea92399c6e15bc7294821a30a38fc72a82e71c8603c437a8f83104147168e292389043081416b8e491c7a023c024829705fa208411248599c7e46149f18e41040a39549ba80fb299601e471e808f003e00dc854864110b6200c3fe8e45044a09a442c5185a30a4dd672880511caa03ec03c8b3d08f6393c0078e4aa30b395471f8e571c924dd472884671f0646129bace550de24dd28c2ce3d011e46129f1c4fd01f601a404482ed01b648cc0ea93bd9c6e394c2b78e50a5871bccaf7525f829a0464c185243a48601ca91ec4dd258547fe03480fd01b5464e0e082d31159462e04082d90fa9403696894ac90cf00f442ec0eb00e5003e01080fb231601a426d806710ba003c00983db1c9a219c27c900d0c9a38fc17880db037607540e98e531c8e17c48c99374a01b03ec03484db0ae215b471b8e5303a252848068e8f26f238e41788e431c8e071c71f80f124bd217642e88679cae219c9ba485d81f6462c26d885d086e19342b8856d1c7e38dc72982f103a213fc806485d804203ec8c5806909b62174934923d10fe4ef492a8e4323fe49229ded26910fe462c26d84ff1ca617c492493759c8649561348e44a49303c437a850ea3ff17c472981d501b60b3417682f11c8238fc102864d0495462e22a8e5085fb0a5c17e517f8102557a7c1c2671c893dde9308e3690cf528c16a881f10ce4ef27a1d43f1ef902de92a81c1016d0dce1b9839d23b50c7618e870d01fe09d279acf351c36116488f4f35889a114c7154f278b365a124a0cb6f0b2a2dc2070c0e112813ba67938f35052e3d0a72dd57d04e9373e8168dcf02ba3dda550c15d02c605947744a7f99560a6c6304a45871e29fa521ca4305360a5c7304a439cb60a647c14a019402291251fcaa1148604a451f4aa1824a049c5504f61a2fe3d842578e4ea2ff12c42558e4ca27300cc10a90a30855433e2ed9396a16f35f46b186551a1d429602e842aa097014c0a144c380ae1d043a184c29f6344e443e4f6b80b6050a261c3e109852a362558a8c9b0f1d043a1801d231535966c382c89ac332dc6b08d5e9a0f341c324864d1ac9341e68886471a0d3c8e02b955a9e2f2c3422b847118993c560c495a294ff47040ec838094a729fc0948a529e1b04a40938a589dfb08746c64eeb8a8650b42d54ee78746549a2f4c5e9145a036a75bc11d03193a4607f98909d131aa4c2886d10e0d3a1ea8a8397027d262e0f5898a9cff014403c4d899b1239fc89084531c5939fe22c844d1c3927be4f784229c4b08b4ad24def8256595c8d64ded8e9e553a6f5c31b04e937a609b839b0d8d3796045808926c5378e28386008713022c044808707121ccc2de4dc788921202010d88f0041370e2c78eec9b671ae4ae14a37811228dc70983ab0e620adc6d94dbb8e8650526c3c0190056361a6dbc6a90589032606580c9076a4bf26dac3bf1b2936ae35787809b5327fc0484d878622091251ec5c32441280e3598a02945b0334064808b010e614a473c29b05323c8a010c021019a00b44738a2c946f0e2c85d4a2f8d7645fa516ca2d09ca28a451186bd0dba1ce451e89a30eaa582497e4a2d80420334ae84a298116022485240218042247e4ff891e8f53024c25c458b810a0224a904175872a0e2c0484173a6ea1a8a010c02102e625fc4d18323019200a400c814d02ea24d409d812512da20a441a92fd0b160efc0a48eee8b170e7c0458085010e3c5c51487691d1254e42c583bd1d2207140ac87a91e2905d60cb802102e6268c0648029029a01c40658085011200ac97e83971fe20efc1e0827304aa190451690b7219e3b1c167829902e928b6010808b010a05247d898611cc528a60388a2902aa057c7b54a299dce3bf250cc755074647fa2c5c75906aa0d5c326858a93f31adca88841330d926de0ce8e868043139401047699cfe1da2404c2610cd5008606580bf003200ac0108173144601e44db8a2d04aa19c451b89f91e1a28dcc248a37010a0064044802b13fe202412286b5071e0b1a404c9ff12fe112c014801904da0efc1c58ff1126a04ec092880893f305cc51189b7145a19c418d8a36936f05cc4db89f904d238924fcc173144626dc39c8085011227e46e382c11382087411a954712fd27e67098090936f032c06480850112021c407958f076a252c4ff826104be096c1608953012a412c82f82991d31266e1d5830d0121252e39695a6923305247754809810a021c74484c10ed2193442d8689109a202242cc2971c85023e71e86291c91008642c80211232023c3268a2f1296) (ReplayFast.packedGroup 6 0x1e7e2f085bb0b6e0764395879eafbb036c2ef85bb0b6e4edc3959704af9b5f3406d85e10fe95f362ef938aa2db024c8b682a6af6f1b749e586a70d5e2582bcfc7390e762e3abcac01f26ad5e3e08c8332a7d7104caae4f73893e3dcc2a9813d00b6014c75452858d4a1a7c17686ea9f034fac3864e5f81024a12521cf811486397aba2c14906b15c9e0a49436ae470c9419d54efad0253bab83d01f1f1605646f356df85de09523d2c2050f495aae0cc89708e3b1c743cd56858e9e6232b2bc3ab0e3a5c12a35c50728d5580e355863eabdf0e8c5574fe987163fa2982c04507fa4c1404b55d18e7a236c3bc88b5106657427f3c2231fcd574638d862cab8739143979868ab4f1cf4bcf559d8e7a580aabdd1e30fc54d8e9879362aaeb19fc33e8bc0978f5edc5c983f7178d55b618c83d2aabf367c3ca81e105e613fc2f6818507691c7e30787570e3d28f62c28a3caab7152c24f8f730ad1390e3098e450d6e18fc7548055055e390aaa7c3932fb9551e3b085db0dce1e5a6f9c4131be54846339874b24211c761e683cb1d1e1e621b6c9051082226c38e836caa7301bcc1b5521831a064c0ed85b69f33016cb0984289f0302345218f81053a3e62a8dc08d0532269aa88d3a1088153c600e802f027910960178033084a50c421454db95da2b941fd8ae6a6db016c9b64afd868a52e2529ca53024e049457e54d781ea02c27d0c0fb1f4153263b0879aa98f13b4253542d85ba50b2a5ec4e3297953060da8053036552b602c8055036d52961ca86b5275d5166088818ea87f04440e7818e815b03d402980aca86f04940b3979512d9504e9d08444a7d3154c2a88232a77b1d14c148734914b17144524c21ae62307a13ec27d2b3a30b4340867b184130b6ace8c2d184d4ece2ec983ea72b1ab4aba536f8e42212a616c6232b3a30b29a1c03305260bb4abf5335893e4e1a984c6211c894a26357828b071e0b227f3c8b110563f9c31652558d9a1e62856c6cb1301429e35a957aa0cb1b449b7441d883a15a2831c39d03652bfe87590bd06ce403a540c031003e04ea52aca81024e04a452a4a819502049457f505595ae2b342838abea09f166cb554ec1811613dca6b4eb58b8653c2750cea105320a6c83184b120c93a86750829d214e12c48564ea1a09e12c482a4e379c6e3b0475082971d69493e54c81251631490e3bf83ca9e9f3ecc7a781551c112ffe2e58bfe980330042e58c10a47f073c527523d83b65e3a6cdd8731b363bbc0b18dae9b3705740ab8d9aa31b0e5ca1b517f862a0f2a79acf3508ca388a8bacc652bf542ce35a86bb0a6d233e338860f119d373e16b917e8fe71fcc6e750af864661fa14fc29f26120cda835c745310d416e208856a9f630e6ca094f838d5e1a7a7b0c6bd04ee241a725c3911c95395e19193432b493956afa97cc9ca70d5c2b788868f6b0e8c19381490b1e1ed2728c5812c89393e2c793e89c9750cc72597fc9c9b0c8c90c97cc9c9739f4b914e4983c217aa723c6af05161a92722c49f2719390e05580f923b139060e790af309a0444b6f4e3f87224eba71ec73b2a3538ee35d98229c7313740e688ac90db0bcca6d47e780d260923f1c397079d1f2e26e80e5095a169c0bb87e70fc621b43e58493000e025a71bce3721660a6c8354e37853a0a6482d4d7f81de4e5213ec27d2992531c5de4c5d8dd613e43524a77aad63d424e7c4bf016123f624c88598d5a4f2a401c32914ed1ff622591a88cbf00fc232885c8cb700f403987b92506529a17ec2cf05f9191601e924287d30fa42b444b989b6113499a44478d5e0b2a21bc45f29490f769ba826e811f041404743518c820952171c3b70f01003e1718254801b003471b8645001e0d4471d424986a60922006c00d24c1093632d865e84971e44b8342258f2e1ca434f41dd838648f2075c655086d023e1739288801b50fc6bf800d0896023c1128e4a801b39440068e4f01d6137472981df1c6e07540ad8e3a81d703ac72381dd03c24ef2112c0d701860f72075c00d1c9e03ac125824d044a38da1eec441003e01e2112c2251ca1093625c8e3f001a393c075824d03760b74927435182b63942126c07f1c72075c0ed93bc81d703ac07783dc849719040478e4b001a393ca1f8d7f001e38ec125847b1c9239442fb808f1c964ae40068e4f1c9a3d841ec8fb10a15092e0478e4b01ae111a047c08f1c6e077c729856d1ca108961a894591cad023e2b88e50801b0034721943f24aa35fa006ce55287e35fc0078e3b097238fc0dd82d101da023c225847d1ca2392c326800d09ce394c0ef85711c6d023e06b80c3049a57ac25c8e3f05a23954a1f8d7f167a01e4a65808f1be6007c01b8e3d0402216412588030ffa089414b8e410d5a134c34d8e572e4e1bc461048598c82193462e424da87e35fc0078e3b01da12e471f82d11caa01940dd80c30dda3e0c71e885904022cf403c808f2e8a007c4e788fd1046207c40288ad049609343208c5da31a392a47ece3b01da12e471f82d105fd2166376943f1afe2cf425c8e3f1c7a0804a1f8d7f001e38ec07682d11caa030c72484511c9601e400f918d0c82092c40287fb90460bfa325c7010a75093605d84b91c7e1934273824d1ca6077c0f08e3706a6391a322d4c11afd12e6a1f885887bb38ec0078d7e86a33944a1f8d7f0376))) (q (ReplayFast.packedGroup 6 0x16e47d0808b094a127c395872f0e660b9406d886d0d420bbc483877f0d5e1aa41a593c70c0a1dc48c3866f120224940068f5517ae024c798931b1e7d249649294e114a619cc888899d2129271e0068f3905323d12480ca3f11cf251c7a8480b95a62b5c56d91df15a91a4e30f84a50d4d071610d80fb03a601a40b681fd07761a4c3af81c5074e036ca62873330d51d7e25198e48d270eb49288f130e565f320e2c16d01f6074c10d81fd24c60eec1e082bd077e0e7c1da80d9059a0bac17982ef2b86241c9e38ad90ef61abc35486930d4e12940e2872b0e66152c9f1834b0ebe013c12281ff0eee199cbc188e7001a3cec7a380e31015239e49294e114a619cc89d90a08ebf3d4c51f875f1d6642c414e90588ebf1d7c75f82971d3d1d7e14c829b20d107169e3816d01f616e430185671202007400d8051009e0d3c19987350e8e1d7c0e28abd1e1a271cc7a8a4b2a622aaa0e2ca471486018c52a88e70389291e5239531154d2af63a397ae938f3cbc79e86f31e6d1d7e0278051278e2fc43af844900ea271c75088e715922b0c55e91311589239e0068e9d1dd2239c2308f369d4328fc4928e9d0e7249d4c0649c79566271c5738a67024a0712480d3c700f2522421584810892240433346938e5e1a4c2de4ad985e60bac56c42bd877e03ec0e9839f00d201340fe83c11d4261ac2de85b924a24de425185c11d82180c17782bd1f422b66a028914857b49dca44877b0d5e1aac35482bd0d2a1a4c56c856508f609b433491cd30412b66026813d303a24063a390b917e263a42cd910d20ce442c48086ef15b12fc6bcc873731262fc45fc858f27f563a639d98e924ea2a72c74c73b24ea54c45ab579997f65e645f758e78b06163c59b4ea18a96154c09e421b81f6074c034816d31ce570cc7498eb0116129406d886d05de63ccacc85b9302e1cbc39986a10efe1abc3d5973b006a4b849a3821a838b003403f8a4311ce3a840e28f371e5e3cf4961c4df258563d6473800cb1e705b403480fb31ce63acc74808b03a6036c0fc83ad0bd5437e8a386f121bd30c66188c330ce230aac78cbfb0b2a307ac77c571211563b656a8ad70ce22b4a85cd1071d9642e484790d1220a1924464c299119163aec7485bb0b7a1cbc353886d0f2a07e451658e9819a128c2dd85bd26f21cbc35358e781f601a40448fa1094616ec2de93790e5e1ccc2a585530aa24e5434f877f0d5e1eacb9d803525c2082c8e558e58baa16eac71c7991d1e1e6a3eac081059e1f52c70c1050a75637e2c78589175563761d587e2b1b7149438684d101ee474ac31c35b30c56366399854d0a9e5f247d8556f8e721de28e9c4d12ade13323d0c57f23a61e8423a58d789f21f92a05c5c1281612cac6ac49f10b1634e8e181230ad563463ad8a5eb19f15942b598cd8a9e04ea905c5850a8a170c90555258d7a4e527f6c21d12713faea92953c9b833fac6e0845d1fd9495e0949332900f252492b8806b197104c9c454678e2e519ac64c6dd2795631e1f99602b18b13e425358c382de4d4ac60c08505812c0e7868a85024a2c0ac5fc1232a1d62f6014813ab1771b849e5576782de5d9c8e14a5194a25372bf9c32311d1552e13e910a846f08a411b80348fd706843f587e923ca47c4aa55333a66654f2a70d4e1024e04945805353a6a648c2b16d62d2fe5614e8ac825505e2241ac1dc3a3110d5ede3a9875b16ad5cc6b988c12ae031864bdb568d8206614a124c2dd04914bf63a9968c9337266c97e4da1871e3682a31c3972e014ad61ca92b492b3137c4ac503f8d5240fa04ec3970139509e35b9426838f518c50a4003838e000a433c47110cd504e39194128c9704143254fa180d23e82a75c6bb20d5372e3598dca97e72fcca75528f862a4a3a3fcc0390ff13c662768f1890c31aa443056158d6a5852056c1ad015950fe0d4943ea7131aac9c44dbf8d5236fa0cac1d703294f4e07c93d29e0b1cec78257bf872260ea3afc75f0ccd5eb639e97aca8c7518cbdf58b981d24f42991c01b264537560ab8dd4ac2b0e54b0a58018b1e60021f4c3df07d162de5d185cb17314d6e8d4935b09a1279634f86a509fa279291ec38b2e31396e72d8272a2331cdc39e8b08a22f16d491e4f35827604fc02d947c9c43016401a94b9048a103c8c14e1787721e026c4cd891e6a385c23484611c41385e88b846f1c2d3cd679a9118a8271ca43989412b06f1adc28f841309993c6e30786730b0260da2c9c3fb0b263c6a2d5c5f9245616aab07c60f2f4a19c4b0789e6aa4f172ca9355adab5a20f265cccb92c5162d61cf95328b671ccc39597050b66473ac59c1491fa162c635f9522b15f0e5c1bfc31903ea0f4a053c6bb06fe029cb8858ad8eaa3bb24edc5cb13b5544ea898ff28bf705242fd53978bbe4e5ac1bd8372aa562ae245933f091162a61cb93aea5ff075497f45fb87460c9c2fd58a7864e54caaf2d8372bc95e26bc48576a9270e5ca49918ca2ef05bc8bb58938e6e49d2b54d6a91199506635d9418aaab1d04aaa58738a82619e39d9892b0c3049c3d7952eb0a713cc436583f8c1e0fecb229837ac1e18aac18c3f313c126ae1fd8541024e26aab1ec1491cc53cd679a912c8d731ae41ca830d2c7945fe1ca917e8f7f1efc29b8604868f0d1c09f5823adbe45641c057ef844653a2325c4f30c95) (q (ReplayFast.packedGroup 6 0x8c012814106b62812034c017019e008c012814106b601b40349818804b13a41cb826b061a030400b806b2e360344035802500de13a41cb826b0372132c9c740d1aa7601ae01280cf035e09ac03593bf143501ae03584e8804b13a43a2802500d707e429e4025802e1d14135830d004a1d04122806d00d201ac1de827080d701a403580d1320e322c66a835312a903460368069199e0564620406b80d601a46548c8702be30e2067c0cf00df06bc0378069090d033e27481af072e09ac18680c100de01ac034801707e6105420880af086a0d6c1e483bd04c612240dc853d0a02048c92080cf2ace267c2ff81491ee9033e274839704d60c6c17b80d3019e01bc036874d0cda243c4a585ed2f962464068867d1246265c3da89b2923309ac18d89791d5a26e2336c26b063619b44e58a268cdb09ac18d82f713d6034221ac1af08221054135830d00da01a400b8025142e09ac1868017018202bc27483970636034c037806d00d601a409b834f288606e42ce894b078210d4a768f4f131227ec135806d00d6246c9a741af89d20e5c060866d0e8606bc0fc87811262246449e81372f322b241a7493d93aa24c62c7962092330d6c4ea41af89d219b43a19621072e09ac1868017086a24641ad83c9271e06bc49e95cd130e16843a783232cfa3a344e681230d6e526c0dc4919835e09ac069831b31c210d4274866d0e8601b403489d312320f0470b902b2a76141c09b89c52a1609c248cc4352c4216844c3806d00d61bfa336d62109d209ac18d80d300de01ac03495c1123210d4c708d9b024639ec8bd866d1b1250844e4491989d25884ae081f92f5d13a648c826b002e008c274813b0b1e289248cc017004613a409d80c104d60c34055806b129e24c44bd8125001a024c4ee89992c4237cc4cf956712312666135830d002e009413182452a1654ec3a0939a89d309ac18d806f00da01ac1ad8fad277e510c4a584e91466267c50f953b029228ac1e097831f8113a6135835b07263eb41a7806d00de510c4a5821d277e1d3448d953b078243acbc189972662266216fc2df09d13eb60118017027a15541ad80c104d60c34055806f00d601a40d7988f129e24c44cf962102923ebc6d78e6300721fe404987bb13ba21442088fad14730f5c1fe4a2580d601a46cd83c9308d286e03780690912121c9cf980a942f09141384923944a19f451c491b847a0c6c491891b13d7285c491c6730cfa289a48dc31b047a286a135c06d00d209cc48d899f00de01a4135806d04de121c49189eb082a0094ab28a8b308b1d0cc084923aaca5d7c4bd491b84d65594491853d00de01a4243806d04de03040138023002e147cc80814131d610ac05787410c6a167448d80170046050403580690f020f142c79844b20301bc034848700da09bc0128743082a604454555518d5a5452491d55104d709acb1095650b1e06bcae6898712d2238441a874d035e0c8c85781492a66248cc82839f0fc55596036806906b609ca135c26b06b614f2135c26b321614f41c999010695257635993ae84d7588421a990b00da01a40d7826b0b0e0874c86895d2aca261ac86c0cf018201ac034813703fa1fcac85d621321657060d795c106b6261c726895cb21701b40348272a49b0e5c9264fb1826e64047d85909b2020d32c83c15902a630daaf2c3f90c1e5792c82c1e503f250dc49156e782920c8cb735903865228fac80c7330acd63fe3a08f0ab1fb0874ad258fb8c9a39bac30c73b30c163e639e88f8a89704dc2b541b18366512c0d854ff8ce653fa805c60f2015285e33b8a16945719f43388a2a9397272c50d58f7873a02a435d82caaeb75d6c9c45517911219c4a8b58f387e64e22c75c06f00da01a4244826f0a3e08e4c0558e98e9a6232c72c6252a05606611e8270aa2f183ca8b580d8d221e7237fc6ff1f695ebe03580690fe55e6609b839b0ad21ccc1a55783873e01b4035934eaec710549c457519fb215cc89a572b8c1e19c4315565783ea6062ae9c291070d568602d9762a8731abca1c943ca80b1ce4afc51618a964582a01c38b07565c5cb2b53e3975619fc60d531bb0f21c72966c69f0d4a0bb46ce45e98a2e14a42f452c188265b6230bc617041218e295dc5731f71496e37786f521c9461e0b793fca2bf2dd433f8b66a277021cae951318e8655ac6bb40bd89be02f285cd0b91d9603c475c50b981c6039486850b18efa0f4a74cc2971d31416623d805107be416403c50a18f2e0ed2834c3df08f6416606384408b6316c427b83eca07b0e3c1c04f478e721cec5f74f3d87f626ea79dc43b2d293cde39a8f0d8aa6154401a4efd89be1bcc2874ee98c1607543024ebf8c263acec5d92849d4314ac2404e9f8f36181cb4686049cf356847b5863c982f1604b054bf19c8e13e4a014bd185ee3bf25e2d15f183615f45fb4ad98d5e188414486a092270e644894ac9a59a06e2562c18b0aa60482410c0f108c62082561c0891cf12af603f92c0955707641bd8eb6954f2e0c5e283f917a1294e07492bb279913a606f84e88a77030c06b853a9497174c60b4a47a3b25d44a064a3f875624961c583808be717cc81e85f12e552406034804d24b517ce2f9972a8437088c49c41c583a603ec10d81c503f90af63548706838b05b40e285c12b32086c15e83bf01f6074c034875f0b76) (ReplayFast.packedGroup 6 0x274c16d827d08465e7c2a1836f16ca2ef45db8bb1178e1d2c307901121860da4548436f8a861234bcf861d07f626c4a028ba711ba45e443b940a85b709f434d869513a60b6c5de8bb717622f1c78d42db84fa108c30e83fb1aae404488d912905b6258484d865516c605bc4ee878085b70fec6ab91bc81d7487c075836f04fa092c1b7842305b627521b7c6190dba1a9a16dd79f04fa18744e987830a860fec86189cd20224474247836f06ce0da488987950d4e44a4306861f05b62a44221911b0ca61b24b1a436f87f62d9c1b2cf1b16c5092e5c389cb1705085e13e8bb313962eba075c277042e09e4075873f0eba47dcade94f50dca1a4434c85c105261e0439a906b073a0c841258b7d16b22b948c38a6484972754bcf824b06ca27242a183fb06de45dc5b2436fa80a45dc5b1436594ce29bc47985412919092e1258a6c81d7085c13c80eb170e2dec5c08b830e961604b6340eb842e0dbc13c89d504f209f4211979f01d618740cb836516b62acc0b780932022405474284ab279e405a1b2c3fb202205bc3d940eb88465e7c13e861d13a625843c1854307f6444c808911d139a426c247849105ba0d944ee83730d2244a49b4911b0caa03ac364d6a70d910d965b28bbd176e0d943a5860f15212776a0291b1156e29bc111839b15dd1ecea8f8b628c3b2e3c5d98bb1182e2eba1b7c2770d5e632413e836f0c3a2df45ac816f27fa332cc438ae48c3b0dbc35798c913aa1abcc64827d04ee108c4ee861d07321eca4eec27d16c205bc9fe8ccb310e2bb21b7c6af319209f4bcf836f16fa2e1c5ac8b7b170229945c18543073a1d2c307878119964b146a649d597362e2c5cf8b9d2faa50121b7c6af31920e5413e842306de187635798c90c3a274e5ca8b9113971d2cc46461d8d5e0fec1b9cd570f010dbe13e979f176229b41ce87810e4235ac6ab879909563c4210bc277073e0dcc10b873f0eba4e44357906b31920dbc5be8b59230e2b921b7d79f0c3a2e6c5c58b9f07f60dba30ed79f049618744e4cb5b230e2b9a30ec3fb06de2d948c38af086df23cca02883f16c64d74577424b96c2461c576421786e60bac1cf82772f3e0dbc4e48293042e187412589ca8c3b18743bd98c884970bac1498621042e108cbcf827d04961a7c3bd8d9d0e8e1e4c4e6894f13a62c8c5ad8b8f17220c9c307963a93a709f41fd89d317622ebc2ac960a84971e541258ccb1ad6169c6bd49c9af3e0e7c1b786af13920e64c6487b313972e6c5c58b9f173a0feca0247b3af3e272c3d9918716b51ece2a1812b2d3a09f45d98baf0e961eca1b7cb7d16b205bc1b749c98d5e108c6d587230d3e1b74371827d1ad6355c25784ab190a35c407c853686e70bac1b9877b0d5e367414987610eba1e4c0178033250e111413e89c893a7150c1fd87b2939b449c88e85a720211ece5d985810f65272e5798ae715de536c78d8aec939360044e2d75122910dce175842306e60a4c10c82170f2a1b74125873f13890dce1cf82772f3e0a244e4873f0f0241ac1b98a6129ee29324e4c423237a1c8c34f87950dba271613e8d6b199635ec6ab85a717365f545c549b987f6547a20fc0170c26127c9c6829113723c3420f93889373005c24f8613271a0a44c34899f0bd20de420f840d313d26ce1c794388bd3005cc348189281a127c3548dcb23b214a42f49065051e1a8a4cfc01730d2062ca06849f0d520df49b186a326f214a404dc09b09a1266614596c31c8d265e059898500a615a24c4c74307220614a9490710d2a0e124c3c0b3130a0154b01497b92f60df4c34497b8d5a127c72286a30c324d7a4bcd40d1d161cbc4aa4375802e1aac83884e50c264c9c1ba8e4292ab127c7228d970b750dd6722841f05220dd479b494f972a5f5c5d9493d802e3c347e680349277175c39787290b6e1a5c3364931ab1a599c34a946092470e44a28491b949a088c53649198e6a243e00b930e91f7005c2eb8f131d3e19b23e2d597172919b62eb87968be7005cbf445c789465f7229ed1170d3d13a636e880f23524f2a25cc61f14d510d600b91e30d9a1aa492a83cf0e121ca49ca923a85531aa447d426bae0a1caca8385b684031dfc74341af8d9a2a22069c49f0d5a50342dd917d0aa60632068c5d70c0d033e2c08b5a81831b747fa406fb0b606e2036c40b0ac901ae05681ad02764cb409f406986fa0642013c04500fa140426e93b9096203943e487c50f9e49a4429884f1102009c0348067089a12e41eb850b0a1a0ffc2e185cd0ce2124c45686c3059a17047ec85f32282453404584f90d36461486482cf21c501a600b802727721f3c44087c5109e1f2442987ff0f7a039425884dd0a0201141f9808d1f8e120489a802108c6142c28685f50dde1bd481b913721b604040e882e701b601ac27c909d099e44ac0348ab107b2564483c83ff0b8e0aa43388dcf2189009e9dc87cf11021f243ff87bd0f8a039425884dd008a01f403181cb0ae622b4013909d00d7137489a84630a1a1bd486d825f0cbe388a013c14705a2436c2e0865f1c460994013913500d308049a64027a0f23e242b9907c8047005c099982a802f005c1b08022804b19c449d40238eee005e035802309d20e5cb90806f002e033c0138069085609ac0128e7b0d5a385a035c26b019e01a40128e7b143606ba011c017019e)))) (q (q (ReplayFast.packedGroup 6 0x4fe2312c01701d60e441b4896f0e4e1c8485d83b307625f442c9c0172fed0da610b836930021504b528b872d3e2b921b4c369042d110ec00947086d303ac1b483290e8a1d84aa39511101d0da6bcf827d06d216044a7951f17710da6b208945170d085ebcf821686cb16043a6979f27c903ae90f844301d60da41b286250b250d96075844306d20d942e3c0170d661b34787849f266a171c10c879f050a0c148fe97dc86cb03ac1b2836908861accbcf8419288a189438a89eb2ad63a9a38acbb313f6274210cc6b30d9a127c99a939504321ca4175925486d3110c07583690b2623ec28e8a328b272e34af38b9486d3289c211844301d65e7c36686a91e1e171c519956b0b260da450f8715170e253c55c8a7301263b6250fd3cf2d9202c238ac71511f219cc8fc81c7143d19be8d4866e9467005c78785d725f623ec2989878944f03ac2218a25802e0e5c36686a91e1e50543908723272e49543cb869f30f216d418f81f51b4e595c6cf8de10e11171e00b80d9018e035c2e34a1f97065e945d349e78e8a0e6ca0a49dd8c1e1d5cbec49cda76e16ea329c01701ae57ac53e4443a43e0d94075979f0886194c4728b95139a17042eb8bab2ad615049029503114e0fcc4e9c5f90a0247624e6cb2f064e2e542a0875b131e03045dc49cbb0ce29ca4d4d4972ae20794b4348e591ca110cbde8b9291f7175c30248e58c3a110a38ac8f927f222cc38a47bf8bae1efa38ac7130e9e279c590465388861c543298b928f7f23ec3df88d78e5647b238ac4430e2a123e2478bbd178e2ea446b448faf3e23e48fc848f170e5e945d5448faf3e123a38ac4432f3e1c545c2964317791c56221979f0e2a03ac4a7940517721d8447d47158cfa5a1447c91f91ca22c822cbc0170ec2551c3fa4593974a579c5d9444393a62e3a1b2c36516b603ac2218b5f06be567457044438eba23ea1b2cb5b16c203ac5b3844306ca1acca8a8ae10c4a165c58e874f2cfa480c55688e3083220ac7c68a6086cb03ac5b0844316ce2d6c4d48b5906ca2d7c2cb85930ce62d8c35481c686cb2d6c1fd8b670bae3fdc1b246258bae585a2c9c3fb0b261c4c38a8f030c55162e283911e81d7487c07544b9906e54ca075c0eb09721accbcf858b0c4a2e2c5ad8b8f172a2acc4728b8d11ba227c4e58ebb14cd272ea22821b15cd23963598a1f2a2a299c573816f04460c94908927d19922e42312d8012f3e18945d088f911ca4574592462593ba03ac25c858b139a28cc4e5979f01d612e42c589cd13ba28cc2a18a2514ca289c2a183270e9e4fe4312942294cb290410d8a4c94671acca8a4a2b8c1a09dc4304a27abea45dc50bc8e30b823fcc50b49cb97662ae457987c50446272a512caed2b0a4cca4eec0eb0972162c359944513ba2e6c55a8ae90446569a4eec0eb09721acc2c5979f139a51144ee89eb176527765128543143e1acc46e88f92846227c45588e507e63fcc4ee96f1164e16ac2e08a16943f3a6c50f4a258d6651145768543025251c24e6c9cd16cd287e00b86b3072e1e043908525219e07e4ad885dd23c655ec3ca87088b1712e407586b30b1646f250dc48d1b7d285e7fb8b2a940b5cfc8bb49fbab922e924f5caf304362ae24eec6b3288a2bac577973f0b55274657689d12d42071c5d7458b802e3c3c36686b30e421c8c18892550f2e218481f870903c20bac9634419802e0e7451783110b16106439187210d661b3492a903f050a1c247eb879693ab0e7405493c1036e1234b7b49d3aeee2eca4e6d4c31639272e7f597228973487c25c49b1a35261c23f5c2232ba113a635698c889731b2407584b904fa1ab427447b396c219f45b244b981d65e7c25c89b113962e845de85432aa22bcc19287b31572088c4e987eb1399274e3a387611772183cbec49cd939a1e623f5c543165e088c4eb839f13aa1fac00b83ad075e5f444e949d594e61f140b79723240e53724e9c017075a0ebc1cf81f90c1217042ed8a5102da47824e6c22329d21b745dc47b395e62e841ca8b2f22d21ecc3f5d5f117551ece00b8721072a2bcc4eb8ba10f6629cc3e2816f139a1e6c2e085dd0bb61fac18193de939b05bc1d78191027e32224e5d79f01d612e44d8955113962e7c578859b24ad1ece9b780a90f65272ec0093fa9393176cad847b3802e1eca4d8cb670e9a4a7a3d9c1f91ffe030c06b85dd0fe91b265c98b8f0ca72e5430ec67d31d10b2635d80a9059116b63a28780842f2ecc90288e3042e25a225ccbb3042e2512221d79f08862d82248cb2d0cfa2cba247d56b27f5110e5b28b67019e4fea1f6c2eb04320b6c9c84373a70e12e443040eb835e03aa1b7c0170d521b3438282a91e1e089434f937b0e5249521b4c3110551085e2cd8bb281d7487c07582170dba18643b087970f32078408f984b295e00c439a8a6b0ef61a7a10bc27d042e2e1c5bd8b830e964a7a10bc27d13a603ac13e819502da108c10b83fb1f860da41fd8b9f176e0dbcaac436987f60da21b7c8b7111622bc8f88543241e15bc2d64369a80a2e747808bb881d7487c075824b901e485c8c7970081d709f4125827d01d6274a16dc72b07da16c49c540eb81d609f429f979f0c3a0fec16d951f176d0b6ea0295030b022ee2075d21f01d62e1c5c28b7b170219f494f874f164103ae075918f101e03ac8c789d504fa) (q (ReplayFast.packedGroup 6 0x7e40fa81ef0ca606a4b2791cf14221cb456187988ca7159c3958fc28bcb05f418144af8dc61e62255c5ff1b1e40740ae8f74862f398c7c2829b1f35009e90f802685b70f0478d42bf921e1a9a15dc2bb057e12b42558ec4857f43bc2588ec885773b2c87f84af21e1009e1cb80eb0e861e043568026856702445db4217b09648a42ee879a80df01bc0db402781d60c5c01382b30a66065c2aa98df042e1cac399854b0a9a0b6c2b182bb049609f42229145226a44948a08ee309560f5c0729304857703acc6f8135025e1d0c05780c3018e0534a8885e5018209f44e24217862e03ac15998df026a04dc29985651e1229949868ff30ec209f48a282171fb10ace1cb945d0ace15ac2a7854d084e3c0c02b806e804f0c5c29980eb0ca604d4013872b0ec24c34c6f856504fa45147ec8f0914ca085e8a082171dc612b40a48b20842f02b485f904102b238c2013c0eb004e152c3df402781d6194c09a812f0246085c14a83170a663bec397854d0ac6637c15982bb091e009c6cf984b023e1e6a013c1f5004e1e6cb8a8798804f0efc5db802709f61e54aa582512c19009e3cb96fb0dce009a15dc9d72bae257a013c27d224a4514771802722910ace0758135072e1d0c3c08085015a42fc15f82bb0566123c3f1922324c6094413e94e69df703ac3dfc2171fe5194e0758efb01d65174075856b072e194c0db81b928ca616a329c21701d61d0c0518fea842f03ac09b8a5d1df603ac09b83970ca606dc0dc81cf30b652bc10b89b48ca703ac09b83970e861e0415f93ec862f0e5c07587430f023fd418b872b0ca604bc09a87bf1fc141965b38a2f24f93f860fc90652b6217743c992291fc2367c07b8f32a0cb57aca348a7da452367a329c3970b3a15a4a7d80c50186031c53e4317872e1d0c3c081f90ca604bc09a831720ca17749148d9f28d2182a18bc5d70cda1a3c18b506583f256c43cd94693096367a329c91d072e1d0c3c098770ca6176c83246538f2e194c3718434a0cb177453e4ff581d60e5c7fa5057976640447555037ad7654a2815c5c31259405e24f9528a02b163c57950118b1e2eca806d88f17793ffe2c78ba09feb1d0c6d54ff38e86159c2b281351fd74ffc2134a918e3e2a4441983f331a53f363ad96e69e7b5474c534f03ab42109a274c49f09d12bae2c38aea97235aec18b4a2f945e2bca164c39d05912b9e07e80788f671ecc5b34a7d8d8e159c4e8985d036528be1118ab88db740c470781591f7110d653e89d125be036a1b2c1d92e3909066f481371e7a159a10bcde9026e1d0c5178241045e5e3400b40eb81d60eac709821706c23c0a10bc217172a03ac1d58365142a2e443a58fcd0db655ac21a46db842e2e5407583ab06ca28545c88b8f0c1e5e7c1358fad30022e2c5738b231fe61514b4588e0886b299c5918f15215e2b9a10bc0eb042e0eac1c5843525da4afa21ac0eb042e1b6c7e683ab1c260e2c18d83cf23763fac21a919e9fd703ac10b83ab25f53f5ea78834c8db703ac10b826b0756384c1c5831b079e07ec0f986db0f3a3d943854fcd9f9a0c6c1d58e130fc6518c7eb81ef1fba1b6c3cc4fd78756384c3f1946303de1b6c7e18eaf0e5240fa7e6c3ab1c260e2c0fc83cf0616164a7e1c3ab2e165c1278ac3ab06b639047f4970f1e2a4b6a6d6c3191b593f0692085930c16176c06285368b2749042c985dd0c493eb6720826b8bae09aa720c3ab2b46640c194835b1fd25c3ca4383071c813e2607b80b0802f005c8554ac3802e2b0a7c0c01722753d7600b931a9e6f005c79b4f0d802e3c327a7c01728053cf600b98d89e37005cc714237802e08da788c0172479279600b89e49e07005c94c4f01802e5a32760c01729253ab600b97cc8e3b005c38e4ea7802e3e02053c017014d388600b8e209d3f005c8f14e8f802e4d8a746c01727d13a2e00b8ec0884b005c2124a7d802e29f230dc0170c353a1e00b93bc9d0b005cabd4e7b802e4192728c01724a5388e00b900c9c3f005c7ae408f802e023a436c01710d937ce00b97b89b9f005cc4f4dad802e4b9a3fac0170fe9367600b8e1e9b2f005c8c14cc9802e36b2644c0172e51305e00b91a28607005c1814bb7802e61e25d8c01731012ea600b988492cb005c4b246db802e1b6a5d3c0171d1d2e4e00b97be96fb005c82b4243802e090a5bdc01726f92d9600b982496b7005cc144b59802e5f42509c0171425148e00b8522965b005cbe44af1802e5c42564c0172e312ace00b94309563005c9784a65802e58ba204c017081128ce00b94d8944f005ca5949fb802e5312172c01705c90c1600b830493d7005c9ea49d1802e505a4e5c01727b526a600b92e89287005c9a348fb802e4de238ac01726f51b2600b92f28c4b005c9754233802e08ca06dc01701b5162e00b9166806b005c01a448f802e456a083c09f020d110e1c8941486d32e1cbcf8369024606e4305808d0a023cf21b4d79f129e57da1b2c6c9243e085e1b482172ad615041b289ca842f15041b484430d5a085cab5979f2bbe2eac247944515e5123e47c950328e247941f9812313522ae4b398b2e8887123c10b438d977a2e1c4a7858b17550da6075979f042e18941b48443071a0e3c38a8a7315e6573c55c44438d5a110c3c0479f8bae5032221c5410e8a1c54adb84428e2b1d342c089432c5a) (ReplayFast.packedGroup 6 0x2906a1588e32bea2d823b3c3ed068621cc0138b691482163c537839f004e29d45da874f02922a4447187670ce62eec18d8a6915ea50dc0f283cf0efe2a96365944e952320ac4d68a6915e900060d08001034929be0138b6914ea0c9ca998149106e20ac42089ad29ba2bd40b6816f174656641ad95451f6929060138b97176a160453a8b9714820e7c0938a6915ea3e34418888b2a5d29a61c9933a94832e5c53a8a41106e629a520c82b110a3e3457a8745072659149c08b8887db0fb45204a678a4a182a520c0270f5a2cc2515c5d3316d21ce439858f2985285e35a839d2cb5246e1ce80a9036921ce1a18b2910e61d0c4f38dcd1b1d21cebbb8b2286d3052419383a3123654ca1a1c34306d22ecc597802717821ce45b3887313632e844b9c8f30f670e8c8b2883f0f66221a48dc837132621043d9c5c10f665372439cb67064e0e8c0a485d313251ece0b6959889231cdcc61436989220da43d987b510e512460138b3109222ca2313c1f90fc50d0e1a1862715e62cbc472d75f1729189e0138627172e550cbb446278686239448d87b32c5a1604313491b91ca0dac248c4912ed1239659483431c9a2bb23d9d76906d7009c59888732d090da658e87b32d090d0ebcf8027068623945e08bb3165e2d9c5ca8779109260041d18755246237e40b6827724ea23742e0888b0b721cbcb228e45170d0d0e013834306d22f045978b67074626c21b4c3432f3e0da43d9887312e6550c3a48327145619f45cf85430b3663921b4c3432f3e0da41b5891b142e166c5c598c314cd28ae50a9352942f28ac1b4491b804e285a1b5c0272ed22da21b4d72514d10d0e1a187b310e625cc1ad8a5b315a246a1a1c3932f3e009c1a18bc1172a2ecc5978b6717421d5419383a30a8623cc93a87a722ca20fc2e2860d0f120dac5d586bd04ee07e435086ad06d10d0e01389452ad649042e08a2b14820d0a534c0271eda2cc252dd56b14a307e448e8ec1248129062cd983d172d28ae2c08b2286870d0c50bc581172d2856b188b9a940b09dc35349b1af3e2cbc5b38ba126aa29ca4b9c4911651246ebcf8b9517662cbc5d083270eaa150cc724873804e2ed4aba8bbe902f1b7c37080da8f7f1b7c84084f5279519be7df8e1502b240d21dbc66f27950dce36686a906e64952075c1d92b31009e90f802701d618741db453d8d9a1aa492a92fb0e5a1ca429e8382876f0edc5d9802701d61efc5d58fc31f723dd43bf839315e628bc40b8a7316ce171c5978ba102de170c2a28973073e294240bcb67064a29cc55c8b8701261b3448d8ba10a9626c45dc860f2d7a205c43989f3054e09dc17b93870e121234b2f491b965e2d9c39c85a504962ee430787590b86151480047bf876e2d9c5d9802701d62cbc7dc8a730f7e36ec1c9891b12e62e842eb92fa92e728545dc860f0eb61ce42a290010b824bea48dcaf30e8625cc1cf9064876f009c07583b70c3b0e2c6dd43b78c3a0edc7e0802701d63f0c5028a2b12365b2c3a789b115d65b1c50b4a2b964a2b745528a1f8a965e7248dca9f156a152cb5f461d8c3a246a50bcaef2d962ada502c027076e3f044f38a17076e1d3c5024a178e6e296c59385a103d6481450b8970940b637c776491b963a0edc7398b5e876f3f047dc8aad1f36281407580271456246c520874312e626c41db83270446484450f8b9c93631aa436687610c3226c46df4a1f8a96175c92892fb02da0e7c93e43b78e86505435486cd12e62ba42a585d724a2171c97d93c3143e2b941db80932c7929064e28b249237009c526891b14d20c9490885d71fee29ba515c74312e6271455a4a05955a18760138fc101d63ee47cd874312e6290454883270e9a18742a2816f0e6e009c50283270e6e2b841118ded145657a2570c737202a2b84577461d804e1aa43668737149a246c2a28ded2422183430e8a6e95231d3439b8add14b60c941118545140a2cac30797c094831cdc54f8a410a8a28145488ab695c3183ca894aad81d61d0c01389731f822ab47cd8ae104463fac5ae85d71fee2d8ca7f8b1c9fd72b840758743004e25cc7e08545282a1dfc55682230e6e1b3458e83231bda4844306861d16c53f861c994149f87009ca5280ea9f833e6c5768b611f7229b43a68325202261fa7dcc0eb004e1d0c7d6c39728293e6e1c98f75804e36ec0754f1592722d9a784c74308852a463a683250e6e183c3398a909e072b8455696cb1639363e56e8aa5163a363c111906087db163c597437387da0dca77dc1eb0b125c9a72ac39f314d29c60b79790804f487c01347bf82da05bc3df8ba08c3b63243b089b0804f415c0138e551779009e82b873914e21de441980270c3a2bcc764c9ad165d009e764802716ce2cbc82b873911e620d4c53839f06b60e4c4eb8b2f0e3a0f34396876106964c4413e81491f713b2630e9056804f009c762cfad1e29377e35693ae94e3009c5398a7114d9363e8b18b2e9643123c2b34a7194e263a24e2c54b28ba49442eb962292bf377c79a47bf8a964942373c0c52769194e95d910e804f487c01380eb0e8625bc07580270ca66374b8783ab1c260e5c3a18781206e3f04373813504d2526c6cf817d1f861cac39687610aca2494c6f827d22b25fd477191350d2238c484f82df22991b9e2b581b900ae526a329c7430ca625bc81b46538756))) (q (ReplayFast.packedGroup 6 0x3ecc3798fa28f430fd43d04b23882a2c8a750c52b2cda3a8477492269acb087415249d5aa7a483c09189d497871ad404480851aca0b1a2c3c5871785418608587a4a0831514832422f8ad63fd41179908883b10741a545ab8b8616aa7b3c2771bf12f362848bcc8ecb3d9c718815f208105ee0a79261023205ea20ec73308390e6e6f4839a86d71d941b549218e7a2482159c3ab05653bf60788efc9b9f1d34bdb442580561092587c2091b9d2bd62258b0e956703bc83046158c2a2aca2b1c56315e901a60ec8068976b1494be14999871e26625b4c0271769185630a8b689e8f1cdc7a349178416245a1bbc03d2859029e1bb80a68fcf01443f350a785aa4b0a3d1c45f0f451c7e39c871ea1370bdca8d4425803a109283ec0ed232535fe0e18d7e9b9f007489c40b781da02da3e5c1c90f952c3e2388b0e87130e246e7506b8d5e62724d2c58f1349419639e968a982f008460b506189b64a726cec4e51b393226b8b8c888487090c53d505786b6184411e976b277e413e02d9376a06f4c340a7832d288540d602d842aa03b27440d948e58a4a1acc74d88e4973f3fd42b24309ad060c6c1848b9ea02b08ec02d834ea02321cc596834e883b0cac439841d16b54006305956a9fff0e8cc534ff7aad625122f9c35b07261ccc2a7854d0be53fd620b840710e62c827f9c30d04e93fae92d90de9fcb07e42ce81111b3d27561f989d49fc717044964673985219cc6174fe186b629427acc1e125c51026398832b065a1024bb54f45856a5262796c35b17a52ff6930926303a20f325e9c7612a8e2ff2558c6b715612d3e2c3858115f12b465a48673169d2a4e5e98a9313c22b4217dcf451eb23bdc7968f3905f60d4c8e245978a3214b45db85970bba1ba42c54fd783d618027e1c4f109e642827d5c58117d938067d5815d1c013f0620884d49f7f172c5254fb9a2b20b0a7cdc5812e65361623e96f897ff1224245843b08552d4e0c489b70b761ccc73e49b7831216f23b4c51b0db21c2a260c7690c9a13046c289b71fc52d362e98bfe87370d6c1cd4b43969a19cc5a94b41968619cc5a04f75a09e19cc7934ac586622b12555d56b1d55290618d827504e655f417882ef1481051655581d9028a0d2a1cdc13707365e641a58f6d882e101c5ad4f038bb23a7a36bca7b047608ac36b4a7b87364e741a7813316b50d36011834c8daf0e6c0118b5b06950c2618d968307a6074c1da86d704a629ec1844eed818a030c06381f5076a3a12760c32b1fad3af61d491729d4f286c3854e73a19a2ea255bcab705852a9e1fa8aa69ca71af48d34e4dafb6182270ad82f1c12117c87a4dfd8b8630226f6c7412625373609f800c9b8747bc98f859c9b1f3c340c385bc97fb1c747ae8bb12ad92efebca807897730fd45e94ba3af622bb25cfc3b51733031412997f0972f0354b844b8b873a55525b6d23926d61e5a5b4c40d2db12d8e48393670dc6129a5afd81d02792d7605084d09663015402c81b89657184498383df2df92c9e20a802116471594577854d0a9e2c5a58ec2ed299d2c5e11f822d00691c561e686070e2a182a57ac11530b12bbe31d872f0ac91c5e77687ad0e2d2bae06280d90a712b86a7691f50a711c5e94687170e9620cc19b8b1695bb161c5b64ab7acc20b1a55ace0b1ea2057c8164ab18836520475e4aadb142429c780917e8a2f14a428b80da95230c6ca364a758fee4f3c7634a6fa5725b020bcc10b02f1299e2038b6494c3006c0574a4b94962ff2520d2430e0d28eec2c92e1091528be06197549437146c29780da942b515448249e78efe1c1a4edc973156126c635998da90e704e443945eb8bd6076c2de49739bfa159a472d6171d4e299a471c05d2e7123860f080da91a3162c24548c38a8a5d9a439c13100691f162a285d322ed1ece25185b68f1b13fc6f9474f8b9654bc4428a3a8e9304bc01a43b7871e62621b5c36b0e92370a1b6c1fb2ad90d0e28389e0861f0e8c18785c502de0db2067c343019e2cbc3a78b67064e009c5e083a30eaa2ecc1db94a5157205243c68af3256e59ca3c6cb67076e1d0c7f043b794e60c9c39c8b950f6a2bcc3e283b7145e4e4a1dbc7b317420e5435a87810e461c8439287b515e60c9c39c83a30eaa3e34414883322ca20d441f83552462091c0b685b90b82150438f878d17721af41db47b58e8a3f823d9c3270e721d540b785432462210c42388c3113e183c3d993d88e9f0d0c0678bb30e722cbc5b3802717820e8c3aa874f17561ed4b6b89b08f6b279c4728af28f67286c5dc474f872e0d0c067802717661ecc6dd874e8f672f045b3986315e62cbc1d187b3157259cca9a88288f6707e47cb8dcd0e4a4ecc1da82f331411d3e0678b9506862d9cc318af303f22e843d9874f14ce253a3d9c0cf0686618c3b3c12915e51d3e2a197bb238516863aa89da892329a4bf683ed83a623440fe40cf90e61cdc1f68767019e1ecc3da874f11c225cc24885a1173123862d08b5e8e9f1ed41a1887307da1d9c06787b30e9e238439b897309223ffa470cb6111c61cdc902890511c1238e2e085d30c0e18147f28b5c91c3624c1cf95770d7a62845348f028f6b21cc1f687670f6a29823d9d42b11c623844208a41074653743d995f51429033e3b383ed14de033c19383a30e9e1cdc9028837120a394a537d4c307d9) (q (ReplayFast.packedGroup 6 0x52c4a76461586b60c1c1f189f506560cb43988733123e04cc1c990111eda10ec242969507e213cc24e94ec8a771cc439686e30f2e13dc353446d92c23b3417886a6887f2dfc5c6443197722fb220ecad30cfe2b5a206ca95180e2dccc618b4a87c727d4138832b04a90e3687791bb2a9d090612089b508e6119c2368e18848737646c1914f086109064da824108d2118471642419c3a11bc8904139806210a2099c13306b609041c9843f069d04ce1ad824102720e4c09992772ada01e2120d46f0f6a04e41c6824106b629441f1840d13f2090a1f1c35b206e366c29d833f071a1d141c9813904820d6c20e8a5117124db481b805d08520f841ef83e30f6a1fcc0d485bd221609f43b0861512de033a30ac5e31c5e3fcc3418c00883b37a409b841c8a7704e412087b507260d6c528834f025a14ec4fc86148a770e4c1c6835b202a04e47d891b5048210a406783df118e1314a224241871a04e4120823d071a04e4ad282418482108a1c6d38902723f841c68139289660043a2896f0a7626d4067453b82720e343a2896f289660043da839306b63074277853a871b04e47f08139289660043da8533136a0dac299838c936b447c4da846308ca38c24dace2b08d645124aecbbd170e141c5d5413986b604e2213c95d084d0afea1f95a2843f3be43534139843e0e4c15f8139063203ec1e942bf843e0e4c6dd821f07261ddc7048e1b202a2a4c4da89f5236a569413a891f065654e45ad80cf2ef60c1c18c840b057e231a549c91f0726087c70d822b1d7a3854139823d043a40541f98e090eee1d142f984410c3e0f7c20591411732203c7668329049a4f2c353924304ee0f4ca4e85bd1f76231c280919715253eee1b58ab917662e1c539873912992a4e7dd8ff30e6e1a0c3408a929fe7449c717845b21f13eee894910a9d9b533c352925d24853af680a808b07c2110270ac319060e095c115823d0726386c80a8777043e1d1481b891f088200c41ef840b1d7a38541948ec50ec6388a70ac23d0eee087c70d83070632247c1c9822b202a11041ef840b0062033ca688e15057f57ac15f4ebd8e8a19a48b38817118e033c75e87f30d224e6a70dc21f123e38462f985649c1308d47f94e0383e60f4a556caad2aad36468d494d31439362e5ee85d317952e76936928a94e32b2c5548aaf159a29c45244b898b1a637a5c1cbad07a121ce8dd83d288832d6c439421f87261d141ad821f088227d41a7872d0e6201345af491784be252a220c21f06b60e4c21fc265312a0f4a10fc3930e8a505421f835b04ea110421f835b206e0e4c10e823d047608ac11a89171712087c0138b9d2aa202cc1e596df17060aecc4d82df1b2238247028e03284a362a6c8ce1b1b2212c47154b83804e2e0a5cec43f06b608f411d823508820e4caa880b30a660db41e98537232e13cc8be8393087e0d6c1e5823d047608ac11a8b89043e009c2208917206e1dbcb6f872b23da0b7c6f38e051c22383432a8b9c85bf3b04766815d1f5e398c16f8fba9d9b3b3487b82df22193b06848815d1f152e26211842907c21ab4abf80310c3e1a941768b88843f0d6c21f8441047608d448b821f1b11245e8d4844529a6504c018869f0d4e04f448b9242843f0d6c22087f7043e42aa220c43f06b6110413a4bbb8d5e578a220d31730020e4c82b835b047608ac11a8bbb08820dac8884bbb8c32108c21483e10d5a4e3401898bb17130a4c09e984c8883110411d8619087e0d6c81b87451b1209cc3318b5f1b35110611a839320ae4c5c7a3980106b61404220955106da108c29b84ef21560dac5d98a73172a2ae4acf8b8688830e4c21f835b209e0f4a21fc35b07260c34183843f1d823ecc4fa91b5069e580c398977b26ee007c2209581262e600429dcdd9019d11068d496fb0d4d10fe18d835b047a51bcc00954b28de247c12b823d060e0c6418d835b17120f04220955103e6459c06d88170cd210fc8a64441b00207f429d91bb039e568c06788c708820f7ca6a4b8986b640dc3f9453b8a6614ec3258e5110b12e165c286490c9a43f25c2d08b0c8e425a5c1cb89170a2e0c0128b80973b2eec2e98b9ca2fb6004aa5517784a645a406d924309425c04877517388462df49c65169902e094c9e584a101b50afe29b84f31ca2033415f51678a6e57ac46f84f30cd1317662e86a0a2c70bb414951258d421a8c045890e86bb0e4c1ae83d2a23f449488f84711c35016e02d8b5ea2b71e443b1514d888248948dd4aad93ee2ab25d6c0c501aa07f2515ca2b316e170c5d6514184e644eeb6f83ca87db0f4c1f683ca8863360c218513989e2181a894d5791c1d0e864ff83a0a24f43c433f911d980e174c61550f1981e174c6194139a99601e409c834e9c2b3854878511ba42655b4055441d88161072871c41b0a653fae7f5914d21c61bcc8a250f19c1e441422c90fa980343c4600487390e60d2a88bc1491695444e93195450f3542ae85590f2a22329ccc398b94a21f05245a250ff91be182287ac50317b53076c70960107a5300660e85d3180143c62e18c00a1df036493d50eb83c24b9472450098336402286fc1030a710d261a4834b00b24662867d0fd212e193488850c382923e8a857c3a32f3542ae705845321ed413e8dd96009f67413c1a7462b8e76236c45a83f90c561c64a814fa39f76) (ReplayFast.packedGroup 6 0xd2c39882351b522d6c115813123b643bc09b934b025a1a9c1f083ed15c25e1209bd0ef0e6210ecb4a894b0dc204b412b825b076a3b3406183e12e3d04c61ad805f206e0e4c1a5832d061208d46d4823b16b6613409b839b07a2490c0fa8131094a1274057806e826f0d6c02f813307260d2c18482351b5208ec5ad8731309a08ac175829305be04da1cdc2651b3504de175812d18ba490cb90831904ca46ec09b42df8e621cb421d82de871b04b4349984b2e750bae1838b8285bf19ac840825704b6258423683d1025a0f8486f8484857f178c4da421f8c3e44948d986ea826f14e4c55412d893a4e3202fc3930e8a505418482351b520cfc11d822b00be0bac0968f0d1c9504b618482351b5208ac02f802305d604b41c9833f30460d6c81b8137071a08f40998745057e52243b193a12ad6178c091844b043e0f4c0f281a9035a24541c38691221255ac16f87b509161db48f988ea85d71d141ad830904560cfc02f838d025a08d46d4802329121d8c1f782eb23b643bc9a5835d8c3e1a9a175cda900460e4c92181318c3e04c210fc5e30fe504c634f86a505da3b32096c91f0612017c4a1812d02660e6c1c6833f047a08ec1ad83930e8a1dd430d843b2ad6087c223813105d61cac3a3839f074e392c48b85e3080a0d74334825b17fe140472786150f6a43848a486f122950d76126881700ee09ca10fc309047608ac48f805f025a250c099843b071a0d6c1ae821e87e35df42dc435d85d643ac49e421f8266017c1ad8745061208ec115833f123e04b44a1861b071a08d41c9843b02620bac87791db06ba387c76680d53096087a1aec72b0876198c1f8848100ee1022175c3d1248607bc0fa881722d219a2098c43b25a25d2202fc38d123e0c2419f822b04760d6c1c98745026204f408a811105d60d743b1876b1e6e0fb41c3869d0b7e4bfc02f4483890625123b5c5e302620bac184833f071a08ec09e811106ba55ac1ad8aab13690d76184822b06b60e4c1ae83cb07da45048dd8fa1070d0bae184823b026204f4088838d123e0cfc11e835b02660e4c3a2876b07da568c37f8111070e0bac08a861930d260744c889168ed704c41ad87752ad6178c3b589b58f6a442248bc66300ee245c4fd8969887a1202331c2730cc6121a48bc077102e361247ac481274e3faa3f9cc0122111dae098835b0eea2aaa098c91f061208ac1ad8133072617cc0989011080e159230acc332a4e306a15fc2bf07a113165ec894d152d10361fd8bf6871b247c184833f045604cc3a28265060e0c6412b838d025a250c206844701b610e4a4484870912388c0479632890719f433b8beb0ed63012223c17d0dfd103648f8309071a250c0998319060e09941ad94d1206e1fcc1f2c1ef01b610e4243848909060f9404786a687d7302ca9e8bf4871b0c2418c8265123e08f411a835b02660e4c1f58b2d2646045408884c5071a568c1e08b7b09ea10f427d85bf088e185436d438d898a0fac1ad840d0eea0e34224440d86125344262891f07d62cb4088811506b60e4c11e822b0476110418c8265024608740998745274e103447a92b926d616fa47ac43d1ee614e45ff440daad622947f783f30819229621e8619297d1d3e5eb874f114a1b4c569916d15291b4e47a86d2914b19c433e8a9722da2b523a7ceab153245b456b46ff8752568a369c67722ba2d1a262c309123e0fac596811106b608d41c9823d264608ac11d8441060e09940998745090e122421584bb0a4613146c78e172736178c0f146159f2a122e24586150ce2172c6fe4615969a170c606448b891619c4525448b969a3062223cc011f2910367a388f5088e25a4618856128f21032223c9450ac246c45f743eb8612099448f833f047604cc3a28031027a17cc2039489090e10ec1f598208813127429c430986b604cc1c98745236a0d3c4fa891f0e5a1cc4195848b12021024bf6831b14d2074c13696df06121b4c79d440986b60e4c1a789f50e5a0cac48f848b026601dc8da84090c2a1c747ae83d310e606b422391db0a751856204874506b60e4c1a789f50e5a1cc4195891f09162404099807500ee1dc419691b50dfe09b430a839b31ee1abcaf182c3035a45641e891770f7e078429c893d2ad61d3c88547b59842170cb98474fa206442486986f5180118561ad86148dff0d6c8da840904da258409986ff13ea122c03a832b065a1d3c12a96df05e2490c892474f86b646d4136874507260d3c4fa872d0e620cac48f8901026601dc8bb81ef07a51bfe1ad84090c2b0e4c8da83ec88130d6c1c989f50e5a0cac48f848b026601dc8da8307061a0a4c48b81330f6a0e6c1ad89f509161d141c9834f0e5a1cc4195891f120218548da8307061a0a4c12f80770ee21024399812318ba1ab481b956b136a1a9c35e919101ae43bc1e686ff03ca1d3c9dd85bc8e9f55aca5783a5167622946188b37168a2d543a9874e914b1d345a188a516810e9684f90c91fb240641d29114936b4ae41f084a10a72120248bc53b1eb91ed61ad891f0266122c03a89f507260d3c9bb8f6d3009185621d891689170d6c6f5835b04ea04cc1ad89f5123e0c1c2458a7b0c2a0f8a241c3e11ca2120a30ac43b2d2a121c244840509e653b2245c35b04e20c1c1f191b513ea0cac186829302661cc41c986151f66121c245843d0cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d741d683af0bb604c203ac07500460d6c1c9891f004a3cb43a2834f23961cb4398832b0e3a24041d683e280eb008c1ad8393123e00941b680330062007c03a813d06961cb405540c98ce22b52055c61f00663d7405586e309423e0a012c91f004604cc1c9835b061208ac11a80250dae0dfc0a280ab9e9e1c747ae91db03890096184823b047a247c011813307260d6c3a280ab0e5a1d841a58025027a00c40648fef264e10aa064c07704ca21cc5db83ca804b0c2411a839300460d6c11d80ab0e5a0d2c88d8ec5004a08f411587450266247ca0a835f0882101c6ef876101921e448ed835d257212845db8ae1243503265eb83cd079646ec1328ae1090a0f9c15d40ab80463b14184823b047a08d4115874506b604cc1c9891f282a1c7405591db04960bac5af834b0a7603245708bff31550bae38e83af075a187c30c8fef1cb610ac18c85231eba122437184fb0f2d092e11a822b06b60e4c011891f0e3a476c1d6823b02661d1422085f3080e187c0968735067e14eca298bb704960c6472d4025861208d4115891f0266008c1c9835b004a0bac36b8145828a3f74720414586fe0cb43c891db028a2eda196c37f079a0f2c183826529a20f92175c39306b60094396834b00461d843948309047608f411a822b206e04cc1af8ec5065a55ac09e803102220bac3c8879323b652c4353966313224ae4a63848085d70bac149957d07490cb6184839306b608ec012822b0266247c22084072ff5009618482350456247c011839306b63d3c38e91db004a1b5c1bf8f5d038b1b8c0a2c4a106b90096011835b0726247c38e83af075a0c2411a822b1e9e476c11d90370e8a04cc1af80ab038a55ac012852301920d2c5af8619069262aa012c13300460d7c0e2956b071a0d6c1c9891f061202ac38e8235047a40dc3a2941506922edc570831907a6079401281450f2a3faa0a2c13300460d7c1ad8393123e0c2411a823d1e9e1c740a2822b23b608ec1cd8f0d06590e6e059956b20ce29c2012c02515ad0e36011835f038a3fda1a4d1bb29cd0cb606085bf25721294bf541c586b60e4c48f8309045608ec3a28133088217cc203861f0e6a0cfc2b441318dc64282064c731025a2d6a055c07704ca21cc7ae405f8ce619dc33e8c2480b74a9c6044023804604cc18d8db700bd008e1ad802312260e4c02f836d069e08ec3a2984d069604c405581330e5a1dc49df822b123e01d47a3903716b60cb4399821d2aa2016c0e280c906920e7c8ed880b1b360e3413283d320ce0794c7389a507361d5435f922c86930f2c09b82650872146424440c98b1e03220e2c4a52a9103263a68f47019207949fc83ed0cfa1b4a064cf47043a0f4c17b80c8826f0db41e59721060e07cc06d405b8e621cb41b6843b0cca252c40b82571c0500965ed8bf7153226ac613402380b608ac02f891f004a008c1ad924d060e07e48c6891f04760e4c1b681330e8a5544098917b1e8a111c5bd8e770b1612841be86092abe0d72012c05f00b608ac48f8075067e08ec11e8235043a0e4c1ad836d02661d1409e8111069209941e583d30eee0e7c0f281d3026e0e1c1d38b7b2aa209dc2c5875f1322120421e81c510163d1c1cd838d098a00945ea894d152907164c8858f0e9a23d43d68c292d8e30ba09bc05b0456247c03a823d047604f40188137038a0e4c02f835b00b60d2413283cb123e0f4c8778235045601d411e81330eee3d1c0f2839f047604f408a811100620874091955107de202c6e386030b720e341cd88f311ba459444594df134a0faa1c6d0f107190fbe02d805f0456247c03a839306b60d2413281c507a608ec09e81150222101430185b90b1e1d3402d823d0456247c03a839306b60d2413283d303ca048c1f74405838a016c115891f00ea0e4c1ad834904ca0f2c8778133047604f40188dc687df120c1f6c7ad16ee2a6c60891fb17f107161c9805f06b6016c1a4826507960f4c1b6891f21de21b411a822b23b601d411e877704b608ec09e8b9d038a19a21c6cbf716aa54c454c41c5826619040f2839f022a044401887452aa2229430c81c5303a16e43a385c1071a251c2c78f4724ea0e6e5ee8c2b17f626ac54e438da00a3a0c80188c91ff50d2602d823b00be08ac48f8075027a04441c9823506b62e7419f8349047a0db4099838d07060e1c37f9551051e2dec2c589910eee121427a843d22820f0436d82bb17ad0e3602d823b0456247c03a813d02220e4c11a835b067e0e341e583d323b6074cac782ef04e50e3602d805f123e0e4c1ad8133060e0e341838f592e42180cc048a32871b1c540f982df8b16181209bd551085503263a7894480eb04cc7fa8e1080b7017c1c9813306b61d148e591b50e661cb4398832b01922e7c0988b5f00ea016c1ad827480b704cc3a291cb0e62017c399832b06b646d41c980c9173e1cb40988b5f00ea016c09b83c10e2904de18380c9079a07cc468413186da4934186918d249a07e48bd92e303b207840da97e71e65017e1c9835b00be0d2cc268731026250a4b41849103de3a241da413182660d6c1c9805f06960cb418482351b5208ec5ad8731309a08ac09891db21de04dc9a5838d02620d6c02f984d21de04cc1c98309046a0d2c6d4823b16b608ac8ed813726961cc416f83e70d4d0b7e1ad813307260c2411d805f309a) (q (ReplayFast.packedGroup 6 0x2e660428087072e06da2c3c73924e116062c0858697273acc5ac4919844624625c6c0590489246639c8918970722c47f396b12ac12dfe40b94b096ef022404282c680df028c0374a678112630241eca671b2d127641e98cd20b5102e0808f8085230e4435696c505221ab4205849d09992d8e4828ae1905621045704b5f814a57725a0c0a9073a525c5a081b496bb0914105934096b71ab4268869f271a027c5614b4da5561fe25a4c7430d5a152c80b849f283e61a4a068183121e4e543c792cc96771ab41c89665167524f6c0b893c968f0974333491991f25b4403a478d8d5a126427984cc8c4b123c48c461b9d16186a1d9c6bb204a0e5c9d6884b0e4e0ecc8ee91810152525c6cf81110f1a18941e7478db0964e543ca940c87670e5c1d583b307625c143c68798968713ec27e879c96830444c2c4625a75a1e6c3cc81db05ce189491485b509a12cee24f97fc851b127c0bf85ba847b1ab478c938d047a1a7c14684f3102e1baa596c10f2f012b868e197531ef90a461488b9295bb51740c283092a5204d457895b4928b25544a2922895770a2cc074aab873e477a553c395154d277634e802693631ce44ee495f856226c215cc60f20c90ac674d85250d5a127c55391d909a2015c05082b905621c24ae18e8f030e39ea2e3cf0f0d9a171c9ca872f0e52257c92a4291852232222f2d28f0bca5852516ca2d14d1298635d8e97237a1c9c3918a60954f1aec24f93270e4a1c8c2db85bd272a076c3688e7b0a2e2d72552c39f04f12a6e13b837095270e2c99387210e4e1ab41d591cf147e0ec4b82879903b64f1434d8b5903f61b4c2668dd3079d26c624f89b094fb0e548b5856494f7213c9944a718d7a2162534c49f1c8e2664397895e94c30a2c9fb8bf129522dea525c54b30f924ee0f9893a831f0ca4145943d094e2914018818e940701649a4813a858b1aa418d82c493f74c3473149dd84460a824cfc60f044601d24bdc6a915491cc618c83071336036a20fc4e5083d187e355873088db187c236412d8c3e04b2036c54d00d90dd639c89dc83bb1d041ba40ef81de07722c9c91d0b2501ae029806a92f319fcaf2493d92ae24f24afc99f12f625e23f3c73f22611cc606c8ebe8d931d4ca9340a7810e029a32dc4070fcd0dce074865a863f257ca2e430b86de0aa436686a9062a0c2c18f87051ca20ebc3cc92fb0e5a1c8436485e1239e0dca2f2c3ab05063e5c97689eb0db21fcc9fa41818d5e3634944809d010a028c2f28b7b17e21cc4487818128790e4e48e91ed0725129e7238bf1094d1796145899914220edc27c85e493f326149e794d71e0e02c4a298e4c935f26bcab049f5a8fa3a824e4c1551ef526d689c860a93571504490495d83f2247438a406f803604d4037494594c225124aac1f9072e3ca24a7d81d1cf125160fc8fe514f9250e1e28780927707ec73d43e389e60f8a48fc3ab07161aac309970f1ebe0f3a48bc49f272a391c94284ff01ae273248ac1db01b5244e24f9395250a092c1bcc4f323a504861488379024200d2480c5892dd523d65e48093158d23ae4838a1d052603643f248d181865dc2464c523091122962c7985490e71ac4162480b8dba241a401d4d7279e182a3f9c4f309e21e723d6c09315ad111e22388028f3f015475447938dca1b8c06d46ff8eb61bfa3c8c6a92a011ba61d686e88edb2f3c2be8bc88ed70dc49ec875f84ee1d3e24693668e3b1b7430c843d09ee5c04b06443b8876229238ac58b0c151bfe99097608dc31d6c3ab8b50831b0ebc0c646d797ce0fec5e746d396b2134234ec6cd14050d261a4826e8d2702fc03c468d8a0a2f3233dcbf508662e52339c41515dd198e11a894e8caf1ce4992440d881a2f6a30dc4f90f2d1856352869f0dca533a2f9cb6307c24d9a29dc58317dd13d65638bc901262a0a262c58b0c111286a6387048923007412a448bac8e2fba241c6a10d46187c253446d89421b8c34f4447a0d6014c94444418b821eda16cc2d905ae426221cd8f51e4110c63c78a6b0d3d102627f860887df0fbc6f24405806a129474743f58c1e195a1f7c72f30d50fb65a48677168d0fae2cd8adc86e71aa436683730e52218434f86a90d9a0aa4382977b0066531a1b9c6cd06e61e5a1f2c5d712761e7c4aa92f8871b1d8436e838c870360341c043e389fe18121d2c7392a3d0e6e1cd816502b636c21cdcdd102ba3de21c9d3b301b50e3630c94b112c2199a1bfc58f300d0d7e2778aba86bb05245ab435ba9a61fdc382400f803a003a1a5d4cb04ca0d2a11dc235047619ec553434f863a01e21a5c5310e190d260288b3d2d1201e210fc621043d0cfe30c98bb299e1a9210fc90f043e0224892432d8d1e1e02195c7772ad50c260c28551094a16f2175cbc708610ade30f93430259092e06280c70dd5087e48786990d1a032c10f423b8cf61a045f54235846a08ec5f7400f84ea003c138423d8d5a4e348b1869e84770fd41fc8bd4846b0fdc1fc8bc88457454c4ae405f80be30c20e2ce0121cd051628f86ad09a904de307867100e904c62478b9e815705245aa40758e7249ba012c2b71b7e1b2cb0d402380460e4c099835b123e00941b68075231a0eb41d78bb70b16272203ac02306b60e4c48f802506da3b1403a80ab026604c41d683af0f260b7a098c1370bb61b8c3ce40ab8e3a) (ReplayFast.packedGroup 6 0x589454586a90a02531c91d8ba913521a7c277872f1862090cab58a2b207210fc891423d8722022411e851730be05f4146d4ad014908f63598b5f30be029210cc6a90d3612820eed07101a5060e39f844301a7082c14994d10da20af2052c20b0046091204fc9a3093e027c5aa8dbf16a2034c2e381831552029420f8b4b0c1e369410c8657166e0fcc2a585e8814b060c0528b45013e2d5406985c716ae127c0ee8b3704322d2c6c193671b1e379401783e51b2d08660c18aa9013e2d5424f8dbf16a2183c6d2865707e60fe4b3c91d883bb034c0c18aa9013e2d5424f8dbf16a2556c1f9841b1696183c6d286568307027c5aa89a3154d034e04f8b551676034c20c821881a7027c5aa86ad1346511456f8aa71552034cc548b3681a702945a28b3b163e0c9424f809f16aa36fc5a8985f1696183c5ab87511b4a57d44c78657114e14fc1f98557148d029624f809f16aa36fc5a886ad0562372c4af86e1288a2aa41f98beb16762b7c59b8b1f0a82617c5a589670c1e2484457409f8dda07742208a5f013e2cec05285d701a5029637681dd0882297c04f8b3b093e1ab44d1917b01a61c8c2ec85d517262d6a04fc1dd03062aa45a58da5014a2d5c6ef8b45013e0fcc1f295f50cae50344828713288d060e0528b571bbe2d1404f83f30dda07742208a5f1696127c35689a31c7614044678b513176060c59b8f41165e0f94c0f852283070774376844117d6297a052c1dd013e0fcc5a58739093e1ab4c6495f916a1027e37681dd0882297c5a5849f0d5a268c9e08aa91b4a2cec58f802315be0c9404f98c916922d443708b370ce215042c3409f8dda07742208a5f051a127c9e08b3b168a3aa404f80a523b2268c5ab8ddf07ca607c0c1861904790a360ee8b4b093e1bb42208a5f27822aa46d291d90a022fac28f8b37165e15fc1fc867f0c6222dc4588865119a454437b8a7116a10776376849f0d5a184c0ee828d1c8618f49e08b3b0c3d0a3620d8b3707e6077424f878d0e8204cc56f8dd514be0a3409585910ac107763a086ed0d5a07748bd8a5e8da72cec24f93c11b6d0776356849f31922d440118adf1b061b8c3098197051a0774721854b0aa6104c99f8b371cf22cbc2c895e088830a345a28b5508822d5c01181dd15be14fc2a58b37025615f4a39444196960a345a281970f06377c1f2901308820fccb958b510c322e7234ccbb92be507760cb8b5508820fcca06849f0d5a63245a886fb0f1e07749b386d283bb11041f99869281a076c34c81dd1d6e1cd4a0287411695077622083f303ba1b4a37dc6ad093e63245a8819716aa11041f98d830da750145a54441b0d250340ed85c102da127c35689a32e5e390c8ec8ea91696140407c80db31762d444658b5700461b9456f86a304ee0a3c9fe8b1e87cb152c59b85cb0afa4bf450a890b07e622ac4e9428d893e268c22086191b7e39145aa86fb04160a342db87250e561ccc2a98f0d1c461e7a146c441093e36fc5aa86fb043a065c1f28b570c32391413b88590d7a1ab4c5d89a30bb20a3440b86d3120a02340508815054a2aa2220c19707ca257c489872f0c2650342208b4a92271ab448b89128883065c4af8b550e720f945ab8ddf0ea6110237dc6fb0d5a6114a8a8b3714c22b7c095950f163d1bee55486ad0df6008cac18adf2c4a2d2c47c8da523ca574437a867f165e147c67981251ffa5c8c58f46fb8d5a065c30c951515be1cf446d88dd11f220643d8888b23ca560c5a58da513620a9c13b808d0d421af437d86f90a0219fc26a8b2f07e6104459b94e12cb9187e9b3861f299d37a60c287810e4e47023c6c4130c264facb0386b7250a1e3450e4de58d7a360a6d2c2231b49259e1119382851b17044b340d3851a034a6efc6bd0d7e63545a84dd98e7a572a6eac397264d36960118ade9b33147c7e047d581c61f523d1c0e905a21e8a550c03b27a12826078923525960a542548e3286f70deca57405b9f7e016a337d847154219bc6ea81611b4919be5508a091b310e6e1cd866e9b033ce46fb81551f3d04e600d8138887f10fc5d247e1818a4dfa2ffc16502b617fc3f0829d1b01374e8df919487d30fa422246eb89e61baa6e8d06d134e0d9c78e4c5d8d56317216bc02f00360912032c065040a0b5c72f4dc78a124bd25c0ca8121691a363468507170136ee95c87f72fea1332537d6070a3e60dc35b841314dd36de35b86132c06127c30a4db18afa36162e18d849b53170cbc44c5d8c2631726cbc49f2a91363e34c869b306936162a19423244245e41f9922a9b07184c9ca4c898b9617e4a4595f29863091454596ae985f145cbe14b7d96fa1342614c6a91cf61c12612d1e7034d3086a7992a8983b2b1c0958a4898330034c7a829d1e5d0fa654083e8982304945244c0d82de2c22605c16f1ef930263578c092e46087416582c3011a09dc0d3940726b930264148831107e1fb49ae81a704ee023498c40c981922b5a1bcc0c709320de49ee4bff97ce07ac5414bf98efe0f4a09ac1352b4215a25f5c3971bbd087e35680c7093214548e941838d5a2e74c348183043d26e639c89b897b31ce4b71437584460dd25e6cb190ce22c5250aca1525f92f1e2a087571e092ef68d4935b09a52ee6939972a973f2c2c2ca8b00845708ac60d90f517792e76a0693951c8a61a451781db1585))) (q (ReplayFast.packedGroup 6 0x45c9358811255e41740e48f8b293e3fe208bc299059e019c13f94a703fe411c70f89130faa07240e58ff9022e3e2a077c07d00ce2194847890b032a03bc4258de701fa1e8c8424195902a219484784dd1096379c07e908505a60b3c8439083122e21f4434869b211a0f6c25694bd092615cc7fc85a51f160df40ca484b80e20794061884a902b425c43d90850202407c07e8de7018615cc40a8f8a90f701f40338865211e137448580dd05aa3bf443d88ad157a072c48347a38dea4252034c0f701e609ca005d093001601a484687a31d4a03dc46747a3a126002c034908d0f46379c07e88cfa10a0b5416788cf212d1e8e432908f09ba248c8428101203e1e8c0af8f2a9247242c48b887f12271ef43fc47a380e2030c491406990ca423c26e80c3122621fc43e87bd10d21f1c034908501ee040407e8ea5203e12b402087a292474914b8340699216219484782d3059e421c84189231d4a01a484487f920d2379a034d59126b216942d3819700d23fe2491c0f301ea379c80f815f2e0e4ac479549139216219484780dd0a1612b475280f712264212005c865211e424c26e890b00163a9407980f701ea42144898de700c2219484784dd01ba21ec55e970729423fe248bc90b10ca244c847400ba126002c7c5856f2121002e432908f2126137448580dd018e031405f800b203e03ec8c28de7210a00e403987c31102244e9249094892b379c01c8865211e137448595c4801701f4432908f21261374489884f1afe002c48b908d095a125248bc0611bce01dc8d449139216219484780dd10f6142c25884ad211242348d4909108f605946f3490b90ca423c063844b2122118422a908926a2422a483cff929423e2a470c19703363fe4088892e919f1a6c841486581fe041413947a38f465c1a425d707102b057c3d1d2451e551e7e65287808d77145c26843b38d760ecc425902503ea07bc391879327291e360db82772c391cdec44882923e220fc9ec875f27e513e62e09802825b2aec5bd40a7872a4fdc14583b713323684096872d070a52a427c87f52322029a125c3950d5e0a2c1db89991b42541c27c824b23222ada202c18b08091c4e3898737308a2fd23b7c75507465b5a3a7c125135a07ac612473780462c5439e8b51105a5ec2389cad500462c5439e8b510e26008c58a873d1cae2d4238bd8fd2ce11c4eb6a8c228e0b170c46e8971113e0794bd546fba43a069a37bc2770e9e16ba11bd5e32c2608da349c589184118f6c4794e08c63256c40b46018eb21d445ab45e98b6a29aa2f0c4f111c1171e2c4976c8b632f345884439983210e22c8c01d1eb5161ec4788c10d1115fe8d0955e8ac31bbc2864557b11e2d5229ec19b1d9d10260478408897309f47aa44a18d5a474a220cc1d154510fe83b90d7053a3b4220fce8503ea036a20cc5012869102e50e918f238d0fae0fc8627293a367a1a3c3971bd90d06a44900c864304940f5988285f70e5cc7f42d986c22ab2156c7390e7a2bb2119c0190d2508c62eb854b28ba2714b2894331e6908361d183eb1281078e7cd98f0830f398c1a98ea4823b57bc55440d581aa022c358946d0e0a4ab427c86972aba18e43f2805d023a16d42058608823b3c0c2dc822d1e19035604586b109da184c9c495a501aa1f941f0811d0a5614c44f78e892b3239440c38b16823b022c27686132b4a4e243f283e100ba107c106811d2712569402e861303c508367468e8683c7083457881e2841b1d041168f3683c70834bc7411d86821ac49c4841f0ede569406a84ed0fca14bc118861313c601741f0841901161d041198e251c3e3c3449e8f37158a0d1c743811d1d12286c0f181e505b24e2423c894b0c26278c23f82ac85b31a6ca688706855b55ac19085010dda241c35e87011b020b6415682fb024a53840938b032a322be217dc9c705f50ab6156892b0c02172c4538a8524322962119c3e10c26022c3a0981d046652e2118c05d29f65984118893c883f0d0430993892b4a0354116872b09da1f940458e1f0b72061c7448a1a868f095c104984f30a50d06358938909da184cad287e513de152c06a9599045a276a0eec4e70f45047639a91ab023a387a06ac08b0c26035420c81dd27510ab649582ad14ae2a7454b873d0ea21eda156c74d23ad077674489ca824337645798a4d15ca2a7c39b945a81ab13b49c487e50b6a56941f086130b621064045874101aa07540ef85d9219a11fc4f1812103ba1b2c77a82ad0eee0d041cb813f0cdd0ab63b191ab1c3e607433741dd81aa4e24ad2805d07c2184c35886a113ce2b24ae394ce82434e24ad2805d0c261ac43a087010e061a8415691d103ba2bc41a3812088331ac497d86cd09ee4e2438287070fca17846ce43e5a43212e2158c1b9036a0444970429380ba105405242199c1a169c6e2418383060774359852116be029430993ea83bb0774052805900aa034c4918183003e013c02e82191b7e3fba147c51b185107763a086b103b908f60ad815d1bad060e0c180d307223bd4052801f00ba016402a8b3112462ed40fb81f101121aa4a0a82191cf650220c1c0d307223bd410580232b722e3449180a5009e007c0c1962515160a3c11e8391043a022459894ad03ca073ca4e853d05262a2436590a91b1215acab592050e2e229c5d08bc128be2eaa149c1e50046) (q (ReplayFast.packedGroup 6 0xb2c617801b1dea4cac0cf451192ae29a2143c38f0d660b1c16597c3050e387a286c6b12d2d142e77f817089b707ec0f986e92a8e036a26cc5dd0e61135698684cfaeea15a20bdd30d2eea05ea04fc09f167d132e40b8980899353846e644ad8bb62eda077c1b5298203e40774393a14225143958392892b38cc1584493a17e0ac2213c89d10861daa1ebc6e907ad100e3698e4287fb014c08881ab02750f5e30886ab1016533c31c437d886629ca195c54313a90b261ce80a90f1a0b22179c02b0112006404582450d5e1a9213fc033003e09120dec98d0b61067e21396a2832b06f498b8361033e2b0416c87730ee2065439495c717c1089e7f695a483db0c94bf741c9aeba56920cfcb3500462be439e8779106659c4b39821d2b4a2f820cacbe317d22f940cf8ac1032a06f6c478be6833f1ce40118af9044646ba0cacbe30d7e1ce43a89609256905de2eb866d05e61e6a09ecf851bb6056480d412789fa13cc24041178e961802084c003133a433a079c0c505ce4b62077c4c9216651a2072c8ef20fa207a06ec5eb0bc502661ce8daa808f635c4754041827e04f402c91b480532d3c5cf400b821e013406e400381de407c00180291bcd000e001908f01de407c02386032126424404c90910006423c077901f00163a4403c8f2b0036055c020409988fa15b484540478006423c59e80471e563a4423e908b01320cac848409981de407c8488003211e51f47b2856d212501a609f813b022a1592023c12301de407c84881571f16467400581d1292a011ca5081b6808f03bc80f80470006423c077901f001602646f380e503fa424476081631e5602b428f806881cb02646f380610006423c9e9908901de407c0dd81cf03aa074c0e88ff92126421c7c5807f02aa3cac9d880ad210a12a425f80e905a642341ec84e30fa652f204cc003211e03bc80f90bf00964f1c011851f2122127409f919d1e56055c7c54047835a3cac0238f8b02ae4242021d88f0d11000e00180ef203e010c85f8023212201ac7958157013101a602981ad02664722021c00301de407c0728f2b2426014c0d680ad1bce01a40218a7d23310396077901f01ca379a034c00301de407c68080691e5603960aa809982a23e2a034c0ad2426132c8de40439d82379a001c0471f16000c84480ef203e424476081571bce3cac0219276808f03bc0a8901e808711ecc774029a1223b040b193111e55000e00184632129000e75284b1008a0fcc28080030086011c034808b211a133c1ec83fd00461554014801912c605040948f2a80d30bdc6f380610962011407280ef203e33fc04c865f21b21eec3de85ef0f8e4d64469819725b60f040dd9087231626f415040478006379c7528855008d010e0018de7210a3a9448984b10f9221ac43f88d312b20a6484b90830d363ddc84640039d4a12c402280030032013c02690471e5642543148069210a252402187c90026270a034c4b1008a03bc80f809900d2214c2018559212101a625880e501de407c3e4887f26b2142c0cb819d0bde48fc7fc404182963e2a001cea50962011407290950006099482386290082425c377806910fe214c45f84030d16166c848404181de407c84a8021001601e400180991d4a099482380411ff218a40118071096201142808d0119fe2e9c84980f30ffe214cac5840300260f5c2aa8227211604a479593a7147503ce25880e50f9221fc9ac850b033a48142f887d902d5026626f84dd212e2e9c8494041a12a0084077901f039e010426b8dac808303bc80f81cf212a18a4258804501ca026402093590bde1f2496d87ff10a606a4ac584031e56004c0948226813303bc80f81cf00460fcc005819703fa17bcc67850b2b7621fc7958853024e100a001d09500463a94258804507e60394280908504da1bd40018ff901e6143443e87c726b202640cb82950532420cc6780a52b7651b452a8f2a81e7140426f84db09b2137484b908b211a424c1f385e90d1e1352001c6f5004212c407280ef203e002c079882112b21444286908d212e17bc26b84dd10da424c8438e8b175a0bb40cb8003210503ce258804501ca21fc43e88530f8e4d6404c8197033a0a5414c8f2b210604fc05285550c46100a077c0ef1f16056c84840efa61a3cac0b0909081bb008c0a040478f861fe2020c4b125424d62005c00b1bce424476081631e56030c922400ba122002c4858865211e037406180f301f63a9480f85f7008242242588047032e067c0cd8f2b1ff22384a2c908d0b4a136453d9590808f03cc7528865211e010484484b1212203ec80f85f701fa421448580dd26b21f3c44087a30a2101060209069211501060798ea501f6407c848800b10ca423c06e80472112010425484ad211a0f8448685e90b4a3fe40cd81bd01de05dc084810d25663e2a077c5f70fbe1fc40f6404190ca423c07d901f01e63a9484880c3156621f43e380411e5615c49228f8a808f03ec80f80f31d4a242c432908f01ba12c40228ab310fe21f442987c70ae228e402380971f16155479581972b3501a626f85608017002c432908f212617d480f80fb020209ca005d0930016422c0348ea501de407c07d8117092a423208bc0fb1bce00e440a8865211e137448590d90202421407d8de700fa019c432908f09ba242c06e80c309621a6c8449083059e) (ReplayFast.packedGroup 6 0x13424e45c9918e5fd412045b1a14a3fba2d4c5450be1154e2c486c885cb0b9478d437780460e020d8c02307ad054ea24966d0ace0f8c2a593028253049454a40ab824609f401181bd024a04a4344988f0d7602ac0a9868d0ad6105c0d894a1268a19ba0d8c1b10c15054ec478123004606f40948153024a1aec0558377184e154c0d9906307225f8449c8b748aa7048c01181bd02521a24092988f0d76054c0558377183605b4349945d181d0dde34487130ce20e5c0d9816d29420ddc60a856b23de2cf433743778e2619c43498c070da6514a055c123004606f40948125311e1c4c0a98377015619c488b40ab8246008c0de81250252054cc4780ab06ef09f434486bb0e26008c0de96250d9e1d642d88c270c1e07e40b4ca350646112c60d86df0ae2303c2a98b750b120c8c49c94f912e240e43ec88370b9a17240b4953306ee0d622b8d6e50ae216a437f46df8ad2514c29f86ff181d16c638986890ce207e460a85890da6514c2d88c068da7162401181bd04fa10445eb85558aaa378a367cb4b0e2619c45aa46a3981e16242e18eb52f6a16a46d443ed87da19f40a48ad087db05241f64153804606f40948689024605840a9815f311e09f438985670ad65dd46dc8fb504c21a8a35dd45715291a8e6dc8f9108f619347e3468d84fa416c344d88f295519b633e8712808304449dd81a9008119567c786551f8918fe338983e8c731ce43bc865710661c6a30ec1292cb11806c478aa88bef162449645f5804658920cccf7d0332470a2dac5850b6917c62c492968bd7623c4a94203859e080c95245e986464af44b645e3a78e014c09f849d217d175e1d197348b6b1424644455fad02259a2a9c391030a2cec4d9976480df0e74037448b93ee2a9a218d84514c1085e0688216829f03e44e741198232053a1f2c6a927450e663a686e08703623c58c437b83b20dea1b5c6df11f90d5609c9172863b1dfc1c042d98e5210c211dc44b047508be1cc822e855b3c9c24540bf817e3bb2143c12b0a8605bcbb389f11e85092e2a18eff0abd03be59480ef2f3e2e3c47c91e500462e8a077c0ef049618745b0424b84960a1c156873f1f5a03ba143c2ad06c229b4156831d252620a441f8b69064a0dac594923102de2e6c6fc827702da20d41d1875506aa091c07783350eea2ebc16c831b04fe09cc9cc8801009e46dcae1828713290dae156831d252620a441a82ad064a03bc5b48b290eaa0e8c1aa82472d590c76077821d262e0d84b5686a9289e290418e86d131460952156c363019d03be5948b6901de0dac15683e514da03bc2e08b692b5e0da45b043e5855a03bc2e08133032e0c7c0778b6906d7174c5cd42ad855a2e3c0998aed06460f92156cb8f01de0dac5d9813315da0c8c1cf88e914da0ab42da8ba4855b172c5b440ef826603bc156882d02662bb44d68a6c81df0dac5d9813315da2da401383970aa62e940fc80ef16c20e8c5b1983a81df49048f784f103f20e5c39f8ffd01de06140be92d68b6b0d848c6455382660ab45b48553215e2d822a9c5ef06d62ecc39f834112de1a342c48133055a4882125c02315d9029e053824a886b057cb2443b181fe0ec21ebd88f29122c2a1c9c6dd0ec256ac1eb41ab8a96514c754955b035661a2135d48904d50c4ebab819484d7623c5b8423798b2358c2298d5682ef2a8c0948ac681a33c4c2eb817701a207cc5d881fb01b61b943ce418d955e290c0bfc149163d05de0bb85d704d6036406380d702fe61d427685150fe613cc1c989cc82ff035c2eb826b03f2128c4e641778bae09ac2f1817f031a16dc25185d704d6178c0bf818d0b6e3c4c1ca8dab0e421e6c0bb866d1d5a2ec434d831330ea03e498c417f8bae3c4cad885e302fe16d41d6839504d6154c21a904d0b1604ccc0b98110ef61d0c11b455391ae3f0a0c6c72b0aa606343cd45e3a4a21c94c0845b58c4e1fcc181459789b6165c305410781b6148c03b81068b63224cbc3459b96122a1c4d68b3e85070a0c5544571aede5d822b0c125151d1556a7c88a68a7b1cf446e4529a17e49dc6cf4511a41a5e9224dc415289a125e02c8068880b054493183ce87df23d4049961e87632cf4a65863e8713057c4e4433180462bca143c003050e193453a9009204d0a1e807853d2061035618d80d50a4a51b206ac28709ca1ac4383870d0a6239ec49d81892b4a1d04a0a80d51da503ae6c9815d1cd9035614386b10e0e139438685311cf6184c744863710e603544f798330bc203aa143c2870d621d0470b80d4860b05bc39b428789ca28743678e9f143a1c04774418987524e12050d7131695026e05086b3093e0fbcae193090d4610140c486d11cf6145c04d42839b4a2d2a0cfc77d0e4e0e1a050c49f0d663ff404486b30e4a1df43938721136e16dc050819f09a1028639285b7136e1c84393877d011202840cfc5250a2e0ec49d440a18e4a5ff405086b32592474a050c6b3071e14440cf8b531dea53ac5e18311050e0b2c16180a105062b0c28b8708850f067c359838f0f023bd4a758bc316a614441438283055e1aea143c3110e4e0e3c5e186b3058e40f405088fb0e0d067e288838f0d6616d424b819f0f020e3c39383111cfa47ac1c38a27014214a4143419f8a22126c24b85b501160e3c359802f00360cc41c48e7d070e289c18282830142)))) (q (q (ReplayFast.packedGroup 6 0x277c9f78a34820f0e5c0118741020d0806011838b075616cc1008933030a5ff47ee83850d361e62100c97d00fe01f440993af2c6e27b20f3d21f141d041e409878080df1cbc2a7854b0a9a041c253806f0069074e0d088992411034e6508c930de6329a004c31b0012034c4ca838b2d060ea41d39429020607f451b8f091436143428b8423291255ac879988f0cc5002600480d3858a25ec354831b132a0af4520834b0a621b4403c849104d900260e9877712f60c6c556899514822cf440080090e6e034c09f863d1e7e3cc40068f51053228020e9c397315e50a40f7831b309239ec15e41b7803262f20b9c6b32529032e044808b019603340b941a984620b6208acc0d15c5044e5888a95180e2dccbcb9882820f00cc3578621020d0136044804c820f0a24026c6a1318a1a9200ad4e7047a1b4a009c6712a450026136800904e900460f787e28013098400880130012097c1e980fb07960bbc0e98015009a39446df404d8e16198436a84810466036a00ac25f167a2652009c0110012013412f82610046096ca44801304a6044cb76856b002a29441b683d30c7a3d447928f4b1eaa07cc314802108ce036c08a80ee802b15aca44801507a22fe4c3681a90c7a0d942498115020d06a62b58a76802b15aca44801501f62e640f7836b01b5045629189688227004c08980fb0022094c08a836b1f0104560098051022603ec03c804d20b60984004802329120454528863d192e4c9a08ac0232912004c0268051022603ec03c905b0022094c00481a90c7a06dc0f781148353004c0268051022603ec03c905b04c2522453b411586d627aa089c00904be09841e940158c7a29da009c0110012013412f82610046096c1288013002a0454c478112822b1b1c08a411394a25224719956b1ea241cc0bb401584b60044089988f04be0984011804d001209440098e33291200540d4895b022906a631e84c91e7e3d44792829d1401005612d80112b060944004804d04be0984011948906da0f4c1e581d304be096c00a4127992e1e02089c25b04be0984011804d0012004412880132912490c5fc80fb03a65694c478e33002b0054010809520e9005608a88170c7a13247ab8f551e7e3c9414e81e68027004c533811514a25224357956b1a7e46f2009c6af2ca50046004825f04b64564997988f0026004400e9159009a097c130802304b6522400a8113024e416c0d48f551e7e3cc4792829731d906a6055817720ea435414b90bc824f42fc13e81270971044e359967f069d005600991590012013412f82610046096c12394891c66005409380ab02265a0a093ce371d9e435485e94cd15460b3c09288fe82270044127802b003a0024130825f285203ec0e9807901b63a9c09386d907c62c3c8778f09149d005638984391eaa18045698aa30eb20324b41839f0bd1004e12d95a48023002412f8261227500260268261004652241cb838b02ea0e544b081130402095408a82f104be096cad28801035218f40048013002200347988f57002a3c92100c113072a0e2c4b083970efe013412f82610046096ca4481ff0c2e06a640081a9001a10e479f8f3101c6240a0d4c8010c7a15ac59e988f250202ac71b818d98222a8a089c251009a05d408a83950716258412f82610046096c08941158ad601445904113872a0e5c40094890c7a10e41ca948911cd013612f826100460134089811507a242c40c683d3072e0804c6785910ac62cf4b6f824d285d063612f8261022a0f4495890b102260134011825b031a0e5c1c583950402633c2c885e323b6158c59e96df049a182c1bd8e9d1486056c85c89a720364b4c810418d84be09841e9811582260134091825f04c2008c12d9489262203ec93b806b042a14fc39781150ac6050409d947d15de15341cb8a51035207bc109803504a2093c10880db070e0b040938ea7031a0dec28994c70d4d063616083992c4a290c71b81bd07da0634389843f23860c943219336842b097c130802324ee01ac988811304b6522410a877d072e0e2c1ca8201077615942c88689311e4eec4b08673167a416494083f1049a06346e88aa921862b5a1f8c961311e095417883f1155e2b4c0648afe87e3623c3898e37087e1aec5eb8647057f024c763421584be0984011927701f6044c026825b042608549bb804125c207bc017913b14a252241298a5b01b610f4407948907e2623c15f421584b6097c089821304c2008c93b80fb2622522433985652c4a2cf410a8591311e0f2c1cf81d305de5b7c52780db17a618141f185c11d4e373c93a835d1f4630ca10ad27704be098407d856520b22cf412d86730226084c011806b2622048c12381a903de196c128824f042a084406d838707960b04528874329120e7c87787690e6a0e648ad837b148638dc0de83ed087e1c4c2f48647050641ba1bdd489114a3fac199d88f15ad084e85d8a670121044e026825f04c2008c12d94890e66084c0898141066604ec874838b14ca54a41bd9277035a20f4044802114ce38dc2f5437b809a044c0a0813b07a23fc41bd865b0a511cde2b5804d319d1cc64ba89732c4e159a38dcb7b07051b9621c8e9d02ae290a370c1512a8a181a08cd77502321cd236fc5450c1e4cda369cdbd02ca3dfa24ac49530851b3ec538ae1106d1b264d796728d1b024c3a74689827e) (q (ReplayFast.packedGroup 6 0x6746b48cf50c0e1a6c78c8d1b0536320a0cec70107920d2c81d815f261a3d8a0bcc7f526c902e63be83ce816b5e0409f405589c602d486e84d7052a015404480b91dbe0a7483d820b023640ec011815f1ec6043c710411b83a2332205cc2ed011203e498f92332076057c7b180530046043c26a814080ab0a549b390c705320a5c76f907b00aa38a4356802316b902d634786970d36139c27182cf00e2135c2e080b902f202d408d41798d2e1a6c045810303a205e440b918f29ca52842dc411b9d3a419c811815f138e4694a508d9e81730f9c14a82ef07b902d605c85c120ce02d4771811b09763b649e687b902f23a4c0ce94a11d0506767588e9d02be271c95891a51daa065c14041798116040c0e88b7f2571046e7588ee31d3a0a548c794a12b32083c76c9389279a0d143dc89c70fbe05e408d85b8816b02d405c85c1053243240ce918f29420b8cacc820f88f227ba0a7c31f0232138c27582950b8244fc6bc833f221a43940a78ee50532083c86590430d2a250a0a7c14f24820af2107c4eb221a139c89b84d7052a0a640af829d21963da483f810f041e082c70f42bd857a3c6219fc4eb023217046bc84d7221a2a2419f434b87920f0c25e860729d90cfe9c786ad29da0cb61e48606863f13ac7ed84e31f9e0464273833f196e3ebc18f8fa507860cb219fd2b9023202d43208661067e00ec7c887fd00e61ee4925885b06950cfe7da82951dee3784735833f1f520a641a5c69b1f3d0cfe131869b0d1e0cfa1a2cafd068a5e9a19fca43271e29fc657411989ba3f4427384dd225a138c89e84eb228e4ae432e86591ade0462107c3e701160d14a5c8e2128fa082c10794be863f0c7c34d8f9c863f0a5414c82971cce3e1c177c055010505e62d294a1250e3a0c76a836702f10b8e0468e9d05324304a3e93cd0f721f7c17189c7021e2bf2171c5a50f9a5284801419d811a3a7414c8039095212ec72290c1279a1eec3e38097032e58148d29003033a271a167d12b21b60b3c76e82990d364312167c2950106015434d9079052e4312160c1490aad0a7e5e28f75055a19c4389425384a6435c37a910684a71bbc37890d0849f410441442478f1e1a7a11ec5df16261e7211cc79d011e18220dac4f1122906261cb83a902fa06240d981b51306538c50842318eaa4a8a10acc2b01a23052109c6631935084639e966e84031d043558ffc83cf0a2c30c84cb0462604a0d4c1e52709060e0c18cec831f048c164418b95ee295c0498aa282430d140db8059004a04fc2c8848f23a900961a2813f082a099c31a86330b22106c0348059027604443a191cd1502048cc0e80250a6608e4131818b0ec20b8c7888121118e19748d4869e8243105420d83f3043a04820c5c4151712106c29985c906823fac3b191cf0f1e458c18f85f2804b18d420a823904c60aa43a18ffd004a1d8a090c61f091a0482034c069068a125a034c345027e1d0c31a8dfb00b20d1409d8633027e1d0c540841b303a18d403481a90ec501a60348345027e126c13380d500b204ec0888743234a2a0410e81232de61844c0e87470ec2605412c93890d560fcc7fe82e3128637ec19f9143091a2434b5a869b0242079c0c586830702163c71a418b8316063c1cd83671b4637040ac8dc883cf3774239845f2189063e5578ae314c61cf4a2d418b96d62ccc1b48bdc80d30d1409f826700b21d0c8d280690c6a250c00a4035825e2bc4ae98034820f04fc3a18ef280f7623c03d40f78b86455c2a2875708661614b704083897e51a203dd48900f502061c58dec80ff47e40b8407d87565dca03dc20100f624cc041895100fe01f40408335102603dc1c589bf1d022114423881910ea1fb44f99411144227b41088d652c0503de04189510f0201f404087450ef61d0c3be874112fa27b451081e7103627ca041c07b126603dc03e8081072a611435789ed03ce211c08389bf08620a2c04187810e8a067c635897d0316412c0958c908107277c499807f010601f44fe93d911421fbca08897d031e111c3068613043a28841fd84b683cf01ec499807f00fa1fb4a0885ad12f901ee03d807f0102084c10a802312fa604439181e704632fc4096c6af025908564a8807d01020bec510802312fa4c2c4d042138402268407b862705ee01f40408323061a254414f822305f62882083ce81040103de08380f7291227f4011897d1026084c4f6821503d662a4499421581ee041ca4489fd01063ad2109c08300fe4f6444e91f92a7d041ea448a0e81ef5224011897d020e24cc50782131676277c40980f72b6628d207bc185072e01ec03f808300fa02047fe96670e4e33046638c6309ee1c6c34d80f701f21c22109c2131442008c4be89bf1d0220fc9f84213820e24ccc2f8a35004625f439e8a0f010601f410989bf167650744ef421380fe02049fe4107820e0806011897c820f01fc03e873d020e25443bc88dd28ea1fbc40e887713da06941088a0c820f1cf4b1c89ed2372041c507808300fa529451a93e113be01fc0408a2d03cf4ff44df410780fe01f401181e7243e25f410089bf1d022114423881910ea1fb408389332822069440989ed0246514c1088743237a2542108c3f3010601f404089f3144259a420d89de820f008c4be8201137e3a044228875103201f40408107144227cc4a883b3144a) (ReplayFast.packedGroup 6 0xc8c07a8bdb179e47a45e498a90d561abc5ea97ef157d03d60078361311e05240f287130732011c0fc83bf014a36d40f787930f321c843ce85c101c6013c0a883c5079203d42ef8f0b074e437c0818fa71faa04243788fd28213306c6138ad70b124dccb39410382920c8c39e81e5045641540818c1b184e5d7c2c4860f2ce62fdc41881690fb65e8a07ac00f06c2623c0a481e50e260e6402381f9077e02946da81ef0f261e643ce85c101c6013c191873d0e5205448cf82d9172e3d945a186ab0d5e0b048ac80f520aa040c3518c1a8207141cbf78c1481eb19547ea404fb11e008c56f804f15ed038e3548a2505b1013e01183d70b120e0428385f10e1e5e82023c0a5001e05441b08399311e1c4c1e283c9077e36d40f28023008e03440f987930f321e74395872d0e42176c3018781282a0e9c40186ab009e0e0456f818b029239c473486f31cc1013e0119625311e013c9278b55181e309c4b683230dbd013ec47804f14be2d2c1418108809f623c011975f009e2fbc39891cf0225013e191860f2fde2924565824f1359011e052800f02a20d84c4783c507920efc6da81e5004607f48dd92ed03aa073c97d879d0fea437c39580f5009e1abc55b869b0b7e038c1358a8f008e620c60140f587020f5c56f8af714ae1624283814919710296007815106c2623c1e4802303f6040c3c880a507020f5c56f8af70b12141cc5940a5801e0f24081879101ea07d40fd8361311e1c4c0f28023009e36cc35795e3043a038c0524109824a53ba071c09500b1029660d804729de305204ac73d0129013e39e8059009e02562c480952f422d5204ac5890e7a3becbd08a9880b32ccc5e78efb14f1013e0238b45151e2b344b680931849011e2b083d680572dcc1118ae2803314cc1158b892205003ec4780230ee6003c3a086ab0c26571cad2801904ca62547f480472ec603448bd94e106d1006600786ab2d6e614c3a0939b04e5003ec4787730e26003c1ca830d0d5e2ddc6fa83ad075e396c07d8bb70f262b6412a810925720f4a007d88f0ee61c4c1858023001e00647f490d5005601641398e33009e3b3c12280a501c607fc85e827b1205016610e90d504b608244b08e0f2b7242f4074827b12062a8c5698ad7040e53a2015d0d504ea09b483a8e3312c23b3c96a90bc8033003c3b9988f00460c6418383c1003241d404a82db05061cac396802b22b2095451f801d005e08f40578aff30ae2aba015c151269d0066007802304fe095c02c802b0032091202cc3c1060e623c3b98713069643ec08486e3174e4614329400fb11e1dcc389830b004609f402c83c1001e09fc12b82650006193413880d703e6234422480ab090a41447a64271863200843c98dad16862e12007c0590632623c185877331da09c40578e33001d09c601083c1060e0c643b9830b17ae623c389831722b2000c138864d057604243ce8b4314650aee185877304fa2f5c010988f0f261a6c0f781f311a20aec35d847b057d0c5e01082db0e521cb41e0988f185a008c0de81e50f0628fc16086e3174e1e4c8c281ef062e1aec055817f0126620c0068f81027e566409d42c18f3a3a2c353423d9f0208f4c2d4059b11e0c2c3b998ed1fd20b0413a826d1c6625844d380591d323ae2160c30b0ee602ac011988f1fd263b45eb81bd03ca087419e8829106220d43f682c116e60c941ee969b0d750f76c478397079662d45a542c18ee6008c0de988f1fd202ac10e833d105220d4c768bd70e2619c45ba83250582024c35d8397079662d45aa42c180461dcc1ee820904e605441608e331cc50f76adc8b8d00190b663cc879d1d5e11b416c43d389f6089211cc1f9123a189c1cd85db04710eceaa386e90ec2149c5ac85dd0fe90e9e3579025275a1e4c5db879887370e5c3f183cd1b2a36b20cdce6703363dc21bdc75713550da609f8a76841f07ac0b7869281e303c426e820e86cb0c8c4b68fcd1052170441a98b50f350d3e2e185f086972d0c224433f8d9a469a18fc21d00465a4c58040e58e82253a03dc07b01c90bbe03d8a0885cf01ec71c42e380f6429a05ec07b01790b3e03d9246857b01ec3e842a980f63f2214cc07b1159083e03d87d6841701ec91b41c789fe1e547244173acee23ec0b9419d907e47c40b786f727e5053e9b88712827704ec0a7988f033a487c607419d8276623c0ce8027243e1aa478781c70e261b344ee83e506de0aa4ba59189231e120c8ac810904d2121a0cec19d243e2e820cec6b12e96082c1b7414fb11e067409d814f243e083a140d1190ef220cc2cd420fb08a5f4a105c61327124b043f2419d8276053c90f819d029e009c90f80232232395c592419d833a080409d819d2b4a011e11693890d56184c30a8413008d067609d820b180e04ec1078677033a3012107d6851671082ec478b3f06462b2c11194e90e2606763b086dd242e203c3cc843b075625820a7c023243e2c24574819d004619f433b814f160a2c1cb0387610815067690f802316121d34011921f311a2c220a7c0230cee1b74583413bb11e5224609411982320a6c14e8d128233339414c8ce680b3269c84d829b20bd015627184e709ae0a542e08119063e053c02a819d020a0b9c011807121ee44040458e5107ce46140eb902d02be4dd47a88271021e378402c8d9f0275067638083c904c6))) (q (ReplayFast.packedGroup 6 0x4cc579873d13ae2cbc04d96d51571026e191839705160604357980f043a079ca74871280ff04cc04d8af2802f04cc579801700fe026e39e8e57165d01fe07a8ab8802f04cc5798325004e01fc1cb873d13ae0c343bc91ad12722124091821d05922eec9978b870456023405182892b4a26ec1f980170cc501fe03f82fb019d01fe0998af300fe2ae459782fb2d9603ba03fc07f07562f041cf802706822e2c077809b23be08740c0409b93ae1c4c096861917e101fe31381f90312275c4da8dac804f0cc404d8b2f01ee009c5e0875501de1ce403f8ba1066a0c8c0898b950a861e9c41488831f1a29cc3b3953f04962eac331852523dd026e08480f701de026c30790ad0e25044e08486b5165e03dc077926714e655bc41989ac82132cbc07b80ef1572008cb658af281ef2cbc0998af300fe2e8406a8bab290645940d78bc10eaa1714729878681372d9c59780cf067e03545d5807f01362e8207ac21b01dd026e5e0985f061e29ca03fc33100fe2ae407a80f701de088c084818501363c2433184230886060c0cf410980fe2ae407b80ef04463c5207bd85f01eb2cbc0e48a7300fe2ae407795cf143e2e5203fc33100fe03d41ce8ef5019d03d603f8a7316ce0c9447494a5172901fe1c7848b0d6a0a2c18a8de92ca9016619795d2808f1d043559070802703d400980ed008e1d843ae80230e26016403f830b037901fe0118af713722c4202cc0590eba03b4011801305f6062c4c384c8802703b4023801301a2008c3ae95d51d2e03d4c20875d0ec21c4c011807f1622183c56f87210e8e008c356917b1526295c57183270a1501fe06880230eba2c2456f82fb1526295c5718115064e01fc21340f58e8e3a8c02340edacf6011a052c88f106a0c8c820814906b219442bc4047808e1d74c478b37004603dc5804095801e247a02cc7292b8d011e00980d100461d74aea87610e8e623c389984116022cdcaff8bee8027004c02380230eba57549f34013812a03d402c875d008e004c59b8b4516661d740528b4b0e525cb41f9863b043a569a052c75d0ec21c4c311860f07f65e94b07888911062d5445a837b0c5e2c7c10e85e50505004e3ae87610e26011c0098195179e03b460d80a50c7e3052052c013032a1aac394863707e60292076c75d002603b419f8c1481db1d74009819500b20c8c3b08713008e183c36b8bc680271d7402c8095002603b477d8a251505040e007940e81db5d7c02c401380b20c8c081975f0eba2fbc5e4875d008e1d84389805928f22fdc283860f13d2008caea874700261b0c360898f2f4224b403a83a528d615242a385cd0092088407682ce82071d7402c802301ef575472b40a5808e554c44688330e2e016204ac0950eba610402380a5166e2d1459f8b330b8603dc2ad8883110a47c44539157124e12341b78b5481ef0fcc1fd9389169502963a3875d0ec21c4c02c98412016029404a875d008e008caea872901ee2f7c5f78bc90b8624b45fb831f214503de05280950eba1d84389878301ee301c09d8bcb0a0610cc3d08679067e303a07bc0a52be20162052c059012a1d74c2087610e26011c3a38195179e02943078c150eba300c0ca80472e9a4e22052c3231e0a0fcc1fd9389182902563ae87610e26011c39486ad012a0294a428d91067e303c1a08c1b08661ca42e180f7091a091c89940a5812a1d74c2080590ec21c4c01195d5014a306c5aa8c27181e0c8c30786fe814b0294356875d308201643b08713008e1d1c394869d0d9a2184013869f22b2123495c84330212427489b8b4502063052084c43301ee480484e8c07167e040e32783f906463c12052c09500b21d743b08713004657540ca8b3717ee2f7c5f783230d3a183c9058026812b1d74c2080590ec21c4c02387470e52025459b8323014a263c5f740a5832a2f7c2e186ed0d5a52145ca867b1b2214248998dd322590256356875d308201643b08713008e008caea8747012a02946038d85182902963a3875d0046575402387610e260164c2080950d5a1ca4a428103068e0294aed8a86814b170c6e380a52fe629ca081c7610d5a1ca4a428d910eba1c4c0238bab0cf25de2052cb4b290a2cba04ac7830c1e25e4052813b07e6025408185c32bb6402c52f93c12ae2123420c4103968a5eb446a889d111615741959562812b02545a28acd06460dd204ac6ad1b6101663ae87610e26008caea83d7160201641c080951622583c57b86ad01ea36c458440f58e521cac9ca878f2819038e2e18e3d2d565922052d5172aa50256011875d16021504023975a80b31d740118b01008e1ca402c8b112b52557202cc0230eba2c041eb87610e26011c39486cd0d521a7c246805915e61a741f28af7304e1404ba197a480b319d4315404f84fe16c2023c75d2ad500662c0876c801f003c98b800f0ec21b743cc83bf07760eac1cf8a2905b6030437489a90f22136c2e081e5311e008c00c81f5008e0f5c57b83810a0e34ec2fe404780b2008c3c881e5008e493c5aa8c1b15322dd43a78c090f59011e0f281511f46025488740198ec21b743cc83ab14520304c478f5d0e3a0062007c1e5001e0d84c47804703f20efc0528db503de1e4c3ce85c101c6013c07a8b55168a2ccc2c4855481eb07940078361311e1c4c02381f9077e02946da81ef0f261e742e080e3009e) (q (ReplayFast.packedGroup 6 0x1bc42359171052a2e3409381631a7d012e02583f3188e37fc2438016809701043a0877d0ef61d1413986610412012c6388d21188e350c9e68bf30f761f1c69f8559024e2e3414a931927921a6c69c404b84121d043a295b9045252da020c04100fe023c00b80ef0112012c27e93510306312a047c04b00820224b7d801f15cd022604480ef009601fc02087410e461c8439f866b04fa0c4438080a3189a3574132808f0169028e02580410e821cfc077827d0e0201fc00b845701463142044c07f011103be03f80f4809701fc025808984be0974623404b811201043a0873f0ef603dc134804b06b609f46a1404b8112012c02080170e821cfc077827d1a0e0c443898681159d03be07780f780fe1c8c3bd869f18b201fc02091a9189a005c3a0874308ae041407b8c50811305a4b4c407f80821c8c390877b00fe04546dd8089168e010400b810b08d234fa044c041002e042c235807f0ef646a408a8bbd1e4613349ab80310e4a06049e0808909de0c0c39382ab148a548415a812d0e86007c3a2814307aa36ec320877d0cc2343c3cf8ccb20c23472085c07f00821dec8d48115177a3c8c266935700621c940c093c1011213bc181872705562914a9082b5025a1d0c00f874502860f546dd86410392345464d8cc50cc2042c3d28d04830301fc020877b235204545de8f23099a02340c041c980fe05a6020877b2352502208ac7410e860104211816881fb34d42638c7080ff010400b807f1ac6022e22e8d7680ff010400b847308be357a025c041002e1d0439187210e861d1414a804b04fe0994b5182572dfa111408a404b852a01fc045804b01fa5d1c0c08c4b0082005c0cfcc590307119c629418181fa5d1c0b4417988e65e4a0b4c041002e1cfc3a198010277354c09cc46b1aed04b601f803d19d903f60258041002e03f498f8115846e04360828e2718990416228845f189503f66428c7908be30d2025c25f04d203f40828c710096020a082c7210e4619ac02087410e7e1dec6a1827d0e021a7a07ec10500822efa045c0fd0116028e1348d3c811703f403f808b0082005c0518c510203357422f8d7081fb01fc04582950082005c0478f170147010400b8f230481023e020877b1c66023c8d48f230999023e1348d3704d2010400b84571a85022e02080170e821d0c3bd8c7f011631d42118bbd09a231e41f084590852014461a408b8082005c2318c8480ff022c04682950082005c3a087430ef6028c07e808f016a2ef42118101021201fc625410988d6118c62841018e821d0c020877b011a0a5404580a301fa023c05a8bbd0846005c1348d3508ce118c6b740b5802e1d043a1877b1aba118c2388d4f016a3132047c041002e04040478d4f08ce357a07ec0a3011a03f46b1810185c20224020877b177a46a446f87f71b7e57aa07ec0a3011a010400b87410e861dec6b88d63177a108c6ab84611aed028e0208017085e028c038845f08a62c340478d568147028c07acc5901df09a46a140cf802e1d043a1877b1ae2316422680b51aad028e0468041002e1d043a1877b08a2115c0518d5118a202d62118139084a01445be40a38082005c22d8451085e354c047c10505c2022402087410e461c84393877d0e861dec211842509765dec34f80cf011e1c043258b7b03e639f41e6825d02f1022e0468041002e1d0439187430ef6022c2118bbd014603bc22f8425016a01441aa40b598860a6c61e408b81160104391877b016a028c8d486a481df33e414d8d1c816b010400b844f1a360a6c67a40a399de0a6c68b408b99da0a6c68a404180820226044877b0e46022c35240418e7e1d0c3a28041014609a405a813f0c7a322c61b8165194502d602080a304d203bc61d80b5294203d205ac0a304d203bc0208c3b1b4e02d407acc3902b6314a079d88f0e2503be02080ef01e602d4654815d19bd03ce3be8c8b03660554a508ca881df01043be815902be03bc0d994a1190d03be020816502b232f405ac77d0e861d14a508b2c8147010405180f3188e334c3be87430ef61d14077815f03ae049c08780b481e7350c391872104be000c0798d370c9a19ac39f87130b1e34fa079c73f0e8611f48008d3e81471cfc6a1804101e6028c07e825f00060424389810101e904260208d4301e6028c3a087230ef64984c288cb323fe04b41f640f38082028c07987230e42097cbe391fe8147334c3be877b188e03bc0af9245024d01061e480a30081040632686491a6e13f46a240f581ea036a051c7210e4a035c0ea81cf05ca35042dc80a303e20422020c7230ef6614439f87450792350c08087410e421df43a180db025a1efc09d80cf022a02ac6a08d3d024e0f1c0209311027e584c6388cc31966065c08683ed0f9634e424c861b1b1640d42588d34819f035c06380d90e461dec04780ce82771c8c3bd97ce825b035c063828e822b1c943d94113844657b2084c73f311e1ed2077c0ef1965028e3be873f0e861dec3a2813f014503de25d842281e71c8c39080d901e503d6391877b30a103be623815919a5033e728869e814718f4093409b9ae2316400b8b0d267211946ab407f88e2354200bd489002d009e35f875111f248b4afa95230f6e22ec46681cd07ea1be416e82a8802f623c0998af3002e29cc39e877910663b2200bc07f01de005c5b380270682) (ReplayFast.packedGroup 6 0x354c314809d0896012407480730f76214424384ef008220941ec8c8307fe100407c84a90a7201fc13782e901170dcc68d407f8042036c03f81f30c0d01fe4d4843519bd015e04e844b020a011423c8143021a015c629807f011635a203fc0411a5a33d43a0877d0e861dec1f084c3097601fc81a82cb190602dec47813a81170274225805718a60104696804519ea00f44bb87b910ae11e46af8143020a0f6cc5c84370c8200746bc4057820a027423c8143021a008402080b700ae022c6c381190226039c66889a901be34ba08cc0410efa1dec022812d263e0b0c082809d08f2244407c87410e86022c4c88057016e050c08680210e461c8439f8163007a04640b481791ac2059466c923302361464332829e82f313c40da901d0a7105a63a1874530b1058e23c87430e8a33bc08c803b30b23232096c08b1b0e015c05b8045020a027423c8067022604b46778c6700720462096c77b00821df416587410e862644225873f0e8a00f44bb87bb0f8e046463c829d25ee065c7b5988f0882327208cd8b90c82160c5f94113808a04140a1810d0082349c673803d06a24f42045c057016e0114082809d08f2050c086844b004201043a0873f0e8612a428f84c71192019c0dd808b1a4e339c01e93d1178a19c4156408b80ce022c6778c6709c200e415e98b905aa0b4c320856d19f633ac9af8cf6811700f44bb87b90f76213c3e389491f9631e202bc0b7013a112c022804100ae12a425d84c719e234a40458c7a80af02dc0228105013a11e40a1810d0896008402087410e86044c07c89110986015c6ad8cf11a5210ac01e897707aa1ee442b84371ada13cc29c89d102ca336a089c7410e86264405b8045013a11e40a1810d089601043be873f0ef61d1416581191ed6623c096816319ce31b464984f50316044c2204163808a623c3bd80410efa0b2c39f87430e8a13240828045311e0274225813b02c6323209dc7410e421cfc3a1874506e60a7422098ed24fe3242096c77b00821df4165873f0e861d146788d2918f6327c14e84408233019c020819700fe33c46948c7b27564aac97b407f8e821df43a183e100fe40d409640b7808a050c08687410efa1d0c05b8c4f07c2130c25d807f206a0464096d5a112ca06e2086c2f102d102de08681050082311404e8479025a008409d80f912224c7c29c80db032e0a542f789d11876181c05b81e1189104ee0228c3d008231143be873f0e861dec1658c35053a251a08ccc3d0082311461a829d0ef61df416587410e86264439f87451ed6623c2208c36821b027423c8c4d07b613840228c3d0082311425484c7186a52ec4a4409d820a1d0439f827d008a01041378251002e1d0c3a2810d0a66108c12184ef0cc214dc04e988f0c7a04fc109410d808a0104082873f0e8209bc13e80170efa1d0c3bd8745027613cc330810d1f32131c08c82cb3002101431e98431b86580209dc1050e821cfc13e8017008a010439187210efa1dec332817b2a5605e42cc82cb18a63c8c09d417b8e461dec2d18c530d3e12ec09d4179802e041402280410e821cfca95841d0b3233d46298d2d053a04ec2638c82813b0104391877b01f202741f586a08233327422f8c36811330f43148c4a8107010408c8c6d18ce0a5c635401d85e2041402280410e821c8c3be873f0ef6623c8ac825505861a9400e98ed01060464636808918cd05a6391877b05d21a820a1c045009504b66268c5309e215b462b4127889601043a2807302ca019c668816300d6324a082cc591aee1f9c3be877b020a058c3cf4105820a180c98881159af6042e2b78cbe820b059467040fd86e6347206fc04101d215b4693408b969a2522044cc3506e631aa033c04101d2037c636404b808209ba024c12d1896012461e404580821d0439187210e7e1dec3a2804b008a0174044807f04b219acc47871301ee13cc1798b5d0d4a4a1414a828501fa358c6b58c591a62343c03384e101d20b44045879b1a9a26a467081c10415022e025804504b21c84391805d011219acc47873f0e2603dc3a2874105e601fc3bd8b5d0d4a03f462c82af190a00e468780411a620b440748d631ad613849af8f011af633840e1808b057903f61f98bf30e8a1d0439f861d037903de68390b681df193438940b5993a19346474045808a02d402580410e821d0c6298d2d1aa603a49e687c1104e03bc6518259068a342c14a82d105f103be39f87430e8a18f40778155197903be3be817a808b02d402580ef1896011461b815702c230e40a88c3a808b010462287410e861d1412c8afd068a04fc620810f052a065c1688c3902b630ec0d68c35008a23fa077c0410e821d0c0ae80f704b22bf41a2810f052a32c465682d101dd03de0b2816302ba321c0a88c8a81eb01040b18c9281df03bc41187bd279a057465a40ef81d20be205ac04b0efa1d0c3bd8c591aee02d43cf8afd021e057465f40b59aee058c62c40a382be3382047c179027501fe3a0874307c212ec215404b8096311c69a805d00fe350c0448d37011e1904323916f1a89023e69a805d011234dc0208d2101d21d043be87430ef61d1404790a507c234e45509613024d023e0208d2101d234d425d80fd29fa34e2044c7410e8611e498e407f808209ca025c04b00821d043be877b0e8a34846238d4505aa00fc1398d430412))))) (q (q (q (ReplayFast.packedGroup 6 0x32fa01bc0410e821df43a1877b0e8a04fc1a281ad2fc60b1c1768df2800b0104003827301521cfc3a283810082007402297ff00ba012400387410efa1d0c01b82d1079e0bfc2ab839f10460c8c3de8805275601cc002803b007e5c34b0c8759105220d41ab8159199a322c66b9613027e0d145a090a4806f0104bff8d09199e01043be83cf30f600dc03987c10f86209c44082ff294623c405d8d111a1a143c47d87950bde28ba01bc7410e861d1401b803b007e00e401e8c8f1a0a31a46718141027e0ff41a2891b132102a6020801d008a5ffc02e8049000e1cfc04b83bf0aae02dc14a80af1a060b4c17f88230f7a1fe4039803b015102be3a0874505a20bfc41187bd100a4eac3fc8073000a00ec0578c8d19320b5c1a9814b190d02de02097ff0602208c3de88050ff201cc002803b015202bc64c835302a2321a057c7430e8a04fc98881ad18c2092463940a98e861d14634808b191d027601c94b50ff1025e020800704e501160228049003a025c628409bb11e609a04bc6f518b101fe56182c280bb001c020826f08961d043a1805d00fe312c00e8c512d460f7c626845718b101fe00e805d18a2118c62c405d803a017403f8d51021235c2045c1ad027d01fe00e805d089604043a08743000e0104471931c80bb2bd4025c0070095010e3a1874108461dec0214049803a01046958c452ffe001c0248cfc80af1d0c3a2813e809301243dd87c70f72018402080571926055465892631a460b7417395451a5d015e02087410e861d14b09813f032e015c636803926b2025c69284a92069015e3a18745027e0104bbf81ad021e33440ac8cb0809301043a087430e8a197c692804927561fe40398ce718da00ec6498d21068a584c09f80a920690126020865f1a4a1d043a1877b089611642118d2700873c8c5de402f800e00740208c511a1234ac67997ff0c8a5d02003c007003a01040178d2b00ba010c14b91591a31010e020801d000e00bc6b8805704b21df43bd8fb9011500be0218007009201fc8ac82950106026c01787410e7e1d0c3a280ab191a484c0298141199a043c0ac8caa805f0104c47873f0e821d140de8223184e1bd43778d3305e2095401780410e821cfc3a1874501565dfc649409b808234c467c82971a3901fe00391590092010400e80432ffe001c3be877b0586022c6988cf91a3a01fc225809b24f235f203fc041000e1df43bd80490586022c0218cf9003a5ffc9d587b9250601fa045c7410e7e0226c4798ec80ff01046988cf9294e347202bc049008209d2024c0070e461dec8ac916f0d41010e0218259188d010e0038c59311e1cfc3a08041188a007462886f5184e1d143be877b187a3ee4bf04007800e3164020801d00fe010c00386410efa1dec6b880891afa19846b18b0d00ae350c12c804881131c8c39086bd0116199203fc043000e007403f80890cc235c46be808b811633e412c8d4281171bcc16a87410e86022c22584651aae108c79184a9100e3212045c03d0e7e1d14379838105aa1d043a1917112ee088c3e18c2717da22043a695931df9022600e807f04a2010c00386410e821d146b19699161a015c5458cf9007a25dc3dc88572c6a35ac34d80fc80ff001c62c4057961a121400b4049859633e4261803d12ee35ac96e92ce8087001c0208d30800f010c020800704b23482021c0430082001c622801d1a5611c43208ce710ce161c3e040438082001c622801d1a5611c400b86ef1a66198424440078c82007402480070de21bd46b986611a7a00746ae845f002e121402097ff0e821df43bd825900ba00f49d593d10f76359c3e383e1098631fc165894925ee12a40cb9051016d001e0248641003a015c225807f05aa022412c804300825ffc32088bd109a215c3e180732756001c02e8cfb11b21984677408980fe0b543208049003a015c2258d3d01ce351445e884d0cc2215c3e18d3710ba001c46c407f8c82012400e805708960104bff8043117e1fea02eccf304b234f202bc7410e86005c084845f08e235746a8931d0cc2108c791805d1ae612a463f8cf305aa201a024c01d18a21bd4022cc530e7e1d0c1bf401d80821d0439f8743008a041404e805700923114629808904de00747ef8c5b0de23eac613401d808a0104082809d00ae0124622808904de112c3a0873f311e309c378801d18b50126082809d00ae121c0228049008201fc6968ce71a4a18a409387c1118209bc045804119ce18a4277844b0e821df439f87430ef64ae422482ad1a52007c28f852d104a31b48ac82c3015d022e225864101f101fe022804104de01fc04e844b008a015c02480e9020a01cc3e088c1011619047ef80e70de233ec6ac862901f3163c34340e78c82112c021408b80fe0274225804500ae012408287410e7e1d140de8bf3311e022c37882d5184e45c411180e681170414022873f0e822fcc3a281bd00fe015c04580e799da15646ec40df8ce219b2045c1050e7e1d045f98745037a01fc04e80570896022c8ac80df06e6345206fc5592a1d022e022809d0896015c02480e900e61ee4941820322b20274225801d1a3d01fe04e844b008a015c02480e9020a01cc3e088c1104e33d46a9862900fe35a40a180df01ce1bc46bc869b0115039e17e91591a35037e22586411fbe1a143788d7880ff011467a810500ae) (q (ReplayFast.packedGroup 6 0x1dec38687410e7e34b40228cf4807300ecc478003000a01043a0873f0ef600e41308d2d19ea35dc01e847d08f61c34022cd6f1aa61bd43148c26807b342c6bb87230e421cfc6af866b01dd00e601d800500821df439f87430ef61d1401c82cb007a04fc15880772ad6251c0f8808319922b0c302403d8ef601043be803905961cfc3a1803d128d00e639f988f0e821d0c022804b009e00e464686290a7500e601d873f0e861d1409f806b0072181cab5404f800a00ec3be87430ef61d143cf806b001633840ad8cbe808b001401d877d0e7e1d0c3bd8745167a01143cf806b2001012e002803b0e861d1464d806b0016335c0ad8cb4808b001400182610076623c02087410e461c8439f87430ef61d1459e847b0e1a19ac14f87130c1601ac05a403d80823234649829d001900ee01e8017311e000c00280410e821df439f87430ef61d1413390bf09260b2ca70805709923234649829d04c200ec3cf8349083900f600b988f0006001403880410e821c8c3be873f0e861dec3a280fb04ce49dc03c8233217e0144165803b02ee538404187ab05da1a6c0e789e509a639ec3188ba9046a09f40678d4e80771dec020877d05961d0439f879f191a324c64d800d0c520a745694039800a01042bf80b8805f15cc6ba401d9af635dc2b68d628007000cab48d3e8007350c0208003004200143be860b0c0a03ec47d83ca8007001439187210e7e007423e8d431a7e34dc01780030cd6193460b8712805f001400e8d4308fe34d469f87410e7e1d0c3a2825b19d218a42c78bef2cf62c4200ec005003a2cf469a401d8e7e00743a08d4304fa001407f80170082114469b86612fe100763a0873f0e8600742958525002e350c2118d350d9608ea002c0050e4200bc92a803c805f00e4002803b005e14ac020877b038e1c1a01fc0412b1100f6017803b000a14ac01c84f100821df49808e49079d00ee01e804b0076005c022845d08de001401f85251ab9012eab4803a808b005c022819f18950116017803b000a1d0439f874308461494ab5403b98a600e401d804526c2354a022c139002d00fe00b87410e86108c6ff403b9abe005c22f8d76807300143a0873f0e8600bc01c803b002e00fc6ff84230a4a55ac6af845f0fcd00fe01d803d802e00e40479747005d00ee002802f006e00fc01e802f000a1484225803900c21bb402087410e861d146ba8d2d1a92357c07482d3039a139c14c87b9090e35dc4c881dd00e601ec685803b0ae6337cc2c92ef190d00fe01e8005005e14bc020877b007e1c1c6b18d7b008a15cc65f403f807a00bc002852f00821dec0108707262a00fc65e8d75009315cc6af403f800a00dc017403d807200bc002803d007e012408a8d76809301043bd87070a3614bc010886d006e32f40ac8cde807f00bc002803f006e352201fc005005e11e401f80371aa500fe002802f007a012401f810b1aed00fe002802f007a0124020803f196215bc696403f807200fc002802f00920734390879b0e4a01043bd87070a4214ac22586ed0e821d0c3a280e905a6294c15e829509c61b2c02792b919e216dc314805a809300dc6ba403d800a01043bd802f0e0e11e429780390dda011401e8d2f1aaa35ec6a580e905a64f343e0882705fd0116a849314807b0014376802f007214bc29580410ef61c1c02284790a361c843cd803d1a8e348c66a8d4d01d24f340e8919b00421f0420f8827059a0bfa01ec0050dda00bc01c803d0a5e14ac020877b0e0e01140a3844b039a012401f804b1a5a03a4169917100aa0af2025c00500821dec01787070a5614bc01e80390dda1c9c3be873f0e861d140258ce11a62466c08d81e32fc6414c68e820d151a23dc687404b807200fc00280410ef600bc38385210a5614bc225803d0e4e1cfc3a180210096334408d8a8d03c603d48298d1319fa083405680672679012e01f81cd0dda03a416993cd057a1f0446086cb0e821cfc3a181e31eea173c36b868a809311e402087270e7e1d0cb268d251aa6335c010811b151a078c8298d151a0a083447b404588f201140b28d52808b01040b28d2d1aee00849e693150f8254dc6a4403d805e001401b8d3e807300bc6298005006f1cfc3a1956b0a566002017c005003b0104be240078de635c2002c005003a01140248007005e00dc37a80a2806f057c66e402f800e001400e804500921d0c3a2804b005e337465094b9021e056465d402f8efa1d0c3bd87450dea33843cf94b9021e056465f4007812e011402e8049000e00743a18745006e34240178ca1027e00e40cb81ad19e643b463f402f805e007401b87410e7e02ac6b8402f803a00dc04b804500ba1cfc3a18641005e00e4650803d2ad635ba01cc0412ffe1d043a18745027e0d140cb81ad052a027463f4037812e001402e80170092001c02087230e421df43a1877b0e8a1bd401c86670cd610f43f3826f007a1e7c09f97e303e207dc4368036807b1cfc3a1874503f218f201cc049000a1bcc37a80970082007402297ff00ba001c137877d0e861dec3a28d0f1afa00e43dc87f900e6321401d808b0f3d00e61688061007235ec26e82e7157a0a646a68ccb0396561c65f4039a4961df43bd81d526be13fc6a680370f3e00ec03987c1104e075416887410e7e1d0c3a2863d03ea0be456182951a3a0b5c10292b30492) (ReplayFast.packedGroup 6 0x1e2c7848501073e309c148850717a900f605b8035007902de05b80e500c62a52072c0e716e61e0c0748215000e039405b805b002e1e0c0748215000e15140738b7302de008c5888325024a16347a1976706720e7c2e088290f3653243a38713014a2d2a074c0b701ce2dcc0118b11035e309cb1280d30a7a016c44f80170a123aec2c2800714964882073c0bb016d02860508a9481cb008c5888bef00260a1a05bc0a1016e2a52050c02301422c42067c9ad012620bc49f881902da0a8c13b80e4816f02dc5b98b4b072e003c0118b11019e3054367839f2482177411c40e58756284206cc5f511f1012e011804a81430494050404b9622028409480358046012c0518397182a288c069854b01b22dcc59d8185026a5cec184803481b3033c60a404b96222d2c025975f17dd012e2f7804a819f0d8c0118b11019e034c06c8006809708542a5945d14ba25cc0918b11009620a48e18b7307220614a94805914c9012e1cb80971446152c4b9945d025e243c3a9883f22ca2974588947d01ca012c5c896b916e617042de878702da1af450293f281cb2974588854b12e6288c41e80e516e6061402c40e5906a0c9450c8b4a81b3152c2b38a5d0246543c58840d397de008cace8b1081a30e5c03f40cf96e60c8454a83250e7a46b40918589072e1c1205dc38b012d02e60118b10816f02dc0478c26816f02e405b8006817301045ea83ab004658943c180d1131224c410a82ad1fc502de1d5839100462c44b1280b70e5a03b41c18e3f02da13e418e40b78082003ca0783ab144612bc0c48dac816b088c2af40afa526470c10e818e815b034400340038006250a054c0030c49028e0019810813b000c8bd40998006497a04bc003264d023e00184428117000c70b408380064e0203fc003282901ee001824c80f3000c838407780064e3a038c0031ff9019e001870280b756b402d405d8eb65d1202dd88f0046016c35b80630822159482d98cf0e5e412202dc06700c6016c02e947f000e01c403580738d5a000c8de407187ae295c1078ae280d701440c681252d96297a028c0511bb1019e356905b1b32014c03180230939018e0018dd480c3000c3c0405d8d5a5b7202dcb111696305477d8a9480af0a0c5aa8b4b29de2b7a02ac22329dd0146b898282809f49140a6854f0ad1012e778839115ba4eba024c0d906f1001ea448006808b19e400b40438b3e005a020c00312dd00fe0018098800f623c00340398d961c2a003c0070d5e00e2003c0231612001cb668c06807b07e492091ef03124b5a01dc3f307ee27d400b400780061aac00340398006001e8bd8006806f1af435f814e805f141400b401d87f2005a005c0032831001ec47802329120a02002c0e50019000e00e8005000e000c23e969900821dec383800b0e7e1d0c1bf89a501ee09846a28d210de2350a003c01d005e002c3be873f0e861d14003813f2fc6120401b843d007640044e8956a806f00bc005801d0e86001c24087452c261cfcab5936b0c09001e002801d0006010439f87430ef61c24005837f01a624a4ab586051dd201dc0178741090213ec06d803b015635f40038d30805f001400e800308f65a64020877b0e0e11fc005873f0e860dfc4d280f704c2094c6a1401d800600143a08743006e007402884232afe10a200ec01d000600143a087230e421cfc017803d04f900be00e8005005e005c00580030e461c846ab844f1ac600f43fb402f803a000c00287230e4200e4017803d84c2199a01cc00300821dec384801700161d0439f969904fa358c22a8d70803b005c005801d1a6e116c6a1401d802e002c0218d3508ce350a005c00300821dec383801d000600143a087230e421cfc3a18d77001634fc65182610cce02aa00ec003000a1d0439187210e7e007401b8d7704fa199c1308d3e806f000c01f401d800601043bd8707197a000c6bc87410e7e35dc00e8d5f2d3200da00ec01d0072337c0ea800501f61cfc3a280031af201046968d770de20e0401080710e8211ec27d847d01b600ec0558d3f02d6099c3ec87dd008a519c476403b80061c8c390988a8073000c6bc80411a5a35dc378844b197a018c16a8005037e00e423d847d1aa635bc26f82e309620bbc64140399aee000c6bc873f1abe5a6432380f2806f0fb43238712803b001400e80ff197a35d4024847d177d00be0218017000601043bd87090e821cfc3a1827d28ee35f46988d711aae133437982ea803b007400180410ef61c2439087970e4a35e46968cbd0c0a35d46b78d5f05aa13ac03181cb01e21bcc4518c010b6e4ae432086c4803b00bc65e4003800a000c13380390076623c00280410e821df439f87430ef61d1401b803d003a11f423d8cf91aae15645808bef044655ac56380770c0a3ba403f401d807200f401b803b311e001402087410efa1cfc3a1877b0e8a5384ab581610b062c045f7807719f20074670822303e201fc0bb403d9aee00dec478003000a012c01b8261007900de0258003000a1c8c3908809009e00e43a0873f006e02aa027c0390096000c02087410e461c8439f877b0e1a013c33580aa809f0984002404b807200ecc47800508fa11ec022804f00821dec386873f0e8615640258bf719ce1bd4679404f80821dec386988f1a4a354437a989680971d0439f87430ab218a45f740458082))) (q (ReplayFast.packedGroup 6 0x8a407980350c1e037c011827f038e195a13fc05b006a09fc011805b006a183c39c80d11376195cab7818b1066088c0e1896d03ad09fe011860f04fd08a6a448415006a105c063802107e608a49e980f30c1e195c10e8bba845320f411482970512285a14bc05b0f062bac3758ad884ff07dc32b4275882a438a138c12304df02e42b340c787e6031c29584152912008c01a81c901e602ac05a98450191031ea4480c6824357ac05680b904b6028427886030e6214dc1cd8185245d031e07280c7081e108401086ab2d6e2d9459081212b49039607980e50069031e59e80c704de382c13d974721ed09be59e80c704de09d4ba38e04818f031c59e8e0f221609f4ba390fa818f441406390fb04fe442a063d351018e441488582711cfe383a148cf6f0b4e3eda0b2d1011c0e05940ae93a520510a3e2e985c302290a360b187eb02d1090e0b180d5006a00ec04d423d840a2782075c0a30176052c07d80f107021ab4075841b2c060914246825902de1f14afe929b0e22228401b8849153503ae05d814b01f603c4b12823d0f8a095a027c6050486028c4fc818b02c603ec07a80f10a020a340f998310aca1cdc02780b90ba603ac770428d9d2a174c4dd917501725ac2121c2430285068e051941b0c0a0a440d182850a2a147c822818307662edc07987f7051e099c819428581f61d4cb1582572459068e05181a302c6003c14241a3814618149e7818b283603c407d87790fde068c0b6828d03a10a4628080f501e206bc06a85250a56147429880fb006a058c0c593cf040a1ea443c87ef034e068c31e816d0306012c0b785d302962dec76b428f8306136c3ce814701e60544a69814904ce3ef2146d62b00950a0e0a3828302950a2e05c80a0850f03ec3aa878904ae1ab4c61807102950a160a380f501e212a404982830296593c1d5940f29423e240a48e64850702b4078816f1e7a537212bc0fb07021af435f80f304b22162126c259000d08963718257049a089200bc475002d0a0623b801684ff115400b427d88ba005a13dc45f002d09d622d801684e7142400b427188de005a137c473002d09b62c6801684cf10cc00b42658cfe005a130c5a50bd906462d2819084bf169491441938b4a064a003c5bb000d096e2de800684b3127c00342578946001a129c4a5000d09462ea8006849f1764003424d8bbe001a0c2c185000d092e2a8800682a71f8473940d7835e054a066c0d70199012635680488493028c4aa42478146370a05fc1af017d0026011800883ab0a540ea40cd819a1022122d82d0c3d090ec3080f0847b4f5c0a342378aa60e8c0a3423387ae172c1c083d7046e016c00b85b5046508de1c083d700b6005c2848035119603cc30c8783046e001c2a58b9c846f016c11b80168477016c00b867f2db600d20d5c23b07020f5c12188dd047a222c4558007035600a40a1955307e6100c8ec8a47037a140439795252a45090eb128ab12ba908f61c083d7047a005c2848a3c847b03cc11e98cb037908f611e8241b19600d211ec05b11f222cc46e88ab11e647c4356955907e6050c2a183d7005216aa11dc295071908de2849625147906ae27481ab01e60fcc20d9405006908d6283816284675bcc079403b835e00ea115c755028d029e1868d8d043a0a2c35c80350dda03cc55580a680fb1b7403e42218e7a062c63e4215ade600d2109d54d12d908361cf938484174f2c07942078afa5db2102c3f7002d080e1928323020907fe07a97130c0107f6959954083ef058c111816880ff0e5403f41f5a4ca005a0f8d5af000d07bec479572807b623c01e4035b11e00d2035d88f00d50146c47805083cf623cc684037b11e00da02bd88f00ad027ec47809e8057623c015418bb11e062a0f1d88f30710636c47818c83bb623c27a41d7b11e0a0a0bfd88f02fd0756c4783ee83a3623c26441cfb11e11020e6d88f06f90476c47811c8397623c47a40c9b11e03220e4d88f1799071ec4797e08387623c60841bfb11e2ffa0ddd88f045506e6c47840c836b623c1ae41adb11e4f8a0cfd88f22bd063ec4790548313623c9274183b11e25fa0c0d88f126905eec478a0a82f3623c5184177b11e2f220b5d88f166505a6c478abe82c7623c57b4161b11e2f6a0afd88f179d056ec478a7882b3623c547414fb11e2a620a6d88f1491052ec478ae2828f623c56f4143b11e2c020a0d88f166d04eec478ac68273623c566412fb11e2b6a096d88f183504a6c478b44824f623c619411bb11e2f7208cd88f16f10456c478c1e8227623c5ab410fb11e2fea086d88f16d5042ec478aae8213623c5ba4105b11e2c7a080d88f16dd03f6c4789c081f7623c58d40f9b11e298a07bd88f153903d6c478aa281e3623c52b40efb11e297a076d88f150503a6c478bf681cf47c48b296ff110d039633a801681a707e41d58189047102e62a5800680df0a341a6404d8a96153439786af009a01ba05bd453000d02862db800680975664003403d96de543c5804035809602840fc803d16e602dc6158b4b074602e41cb8ae1120a60ec0508035016e4472025cc15007a2dcc05b8c2b0bf62d2a01ec5f5007a012c003403d807a2a5405b8c2b0ba62d2c3a988f911e649d48f291f1073e48240b695a3135a2c4201ec035000e151405b911d169630ac5118149007a30542c480d30be2) (q (ReplayFast.packedGroup 6 0x220c0d2952f011a050c02d8001177a099c26a8fae8113052c2a291f1107e48242d783710b82123413b81e70f35019e07980710636019408481052f165d7c01a8ab102010196056854501e600448e18325105220cc38f819d00690176011830d2912007404e80ad002203d40a68601064625b441491f1106a20fc038810b3106302c0b793f3038207a4904805d0ba2019202ad489004603d4008860112da20c4445814d02e204ea024d75f02d5007600e86ab06360c3418380712d6e5dec62e401da91203cc186831b05ee008c0088035003a012403383f3022e015407d838101121afc48487870ba602e42b24055861a0c6c17b80232912004402a8089105e2424b3591c30666042caf985c10ba607c40634089916a1ec4a489759038d0126b12803500220224b3781bc803b00d40798011003a012404481bd01be088cb3580b5037220bc1f98819054e02340a24049ac4a00440559505009102ae01a80ab00ab04bc02a8126815700d44cf813b06661afcb5486f8803b03cc01a80e500ce00740a1899f0275019e01a9559116223340249259025e5d64199404981f65d641c04017804618f2008c023002e0044a44863c807705244c94039870200bc0b14017824607e41cb81b32942028c2ce80631c6619ba008c123009201fc00b859d03f20e5c0d9808f0072182498f856930ba019c0ec801080730124091801703f2023c1cb81b3123a167403f811f0ad20c6c31380bf02e653ea00bc0490012522402480d501ae00d401c85010a5604cc04c826d007602ac07980e504ce5564bd48016815725ec02440398092048c0558049063600e4a44804901aa00d406b8133013200ec0d781f700fe063407980e52ab2070c35488af028e036e03888351ffe052a06bc8e5009102ce44b85768133035c0b14049824602cc02480db03f607cc2b585671cfe1cac39780991b35035e092815a8143058c0c5802f1d95012609180db03f207cc06b80a109fe159c05c804904c1028606d81f90092036c1e280d72912008c0fc81fb016607dc13686bd014214fc05c81312fbe055c0a4873d028d02860fb812304da1af42b48e7f014204c42a297df02aa31540ab40a181421a3c030415783ee1d4c3db81318ba607da06dc1230ad6182c3038b3d101a19ba059c0db308a02ca06dc1230ace02e4397872b2912513401a856b048e0fcc01180db03e602640c48d9b167a11ec30280490b8207dc130869909fe199407940db8ace153c2b586070c1611fc0fe40b38246159c2a7856b0166181c30592b308fe19ba059c05b024615ac12384170166008ca44856701721cbc395944d2c4a00d41f981e5078a0f240f980d700c202640c683e30d22003c3728261043a18e402740d783e60f241e283bf03f6048c06b8133074215ac20b84070ace04c41178a130e5e082414982f50b16036cbfc86a681af52240fc81f3077e048c0c480d702ae09b42b58567082e101ca2683f30a7e1cac39780b922c200d4b1287991e2207dc3a985d327e250148bc888f01e612340e6857a81af07e4a448189024607cc1df80d70ad6105c203944d0ace0fcc01a96250a7e1cac39780b922c21e6478881f70ea6174c9f8940522f2223c079848d0aea0736353842f014661ba06bc1f9291206241e280d7039a028c07880f501d601840b186ab005e00d4b12823c839b52240fc8189308a063403086ab006a09943f540d783f20122055d44901ae0f24385404980460734a44814701e202b40518049072601f413c962502960e7c9aa4049a912028c0a381490eb603c40c180ad0a8a03cc055805b152601241368267029615e4193816f112256fc420889b0b820dc42d7904504ee12343fa81e78e524e32055d48901e6028c0c68123028e05243ad80f1015a15140d7818902c6062c00781e70ad651344c286e1015639ba0f3c12304da0fa40228267005e15e4448889510e2218c3d4828107e6133c1c441cda912008c0568545035e0624092818101de079c0ff8035164660541368613072603cc02280a5039a20a442f9671043a580ca2083f302b600bc00b41ffa91204940778323004606bc0c481ff106e54cc1cf9845031a5e2c13c80f283ff52244159673308a06320fbc0fb024a03da0e1c1250d9203ba0a9c265038d047601a873903ee075cb8980f513c203c207fd1570259032608e812e818f03d40e181fe8043522401080c704ea00d40798023037a0fcc07f80ab016a00fc06440ff81be04b40a78efb0aad00860118021291203cc0638501035e045407d807f025e03fc072841b30be046c07b868d022503fe01181af01f601fc09783f300b6105408d80350446259c45b88b910ee20cc3d4815301ed0086a4480f3018e0fcc01080ff082a00d406f812d294a008c1eb8139126e04a20a9cf0904060cda07fc021291203cc063850107e601140728023025a106c1eb985f02be605439e8159004b278409c4021a912031c11480e5083609d4c0a80e530be4f4c2f3802107e6091410680e50d625adcc2f93d30fc2008c07985e70042058c0ad91a7063650ec0a9853530a603fc0b58e5b004a130409281eb02da40ba122c0e50d625adcc2f802301e61cf40c5831b18ee14d413d864d30a603fc61f420d81e61d443c1850111ba21dc25991a7063650ec24686bd02a60914106922c8453522428083f3082a) (ReplayFast.packedGroup 6 0xf601e838b00465224b128035003a00540088627270a079402a940100ce05b439881a101da5a3c0ad4067ada60e0a02ac0f1031657ea01ed4890046004401e804901f6051c1d1814a807b522401185c12c4a004401e8045808a03ea00ec06311ca522400e8023028e00440398dd9235a075c0408202803b0074a4485c100460154033818301e21d6ca9881490286016c13697b502de2a4c0a540678176004404380672ebe15140428100810f5d7c2a280ed010b3f3402d826c80cf004446140558046522400e86ad00e200ec025c0f101f6052cc6180eb2ba90076356801c80770044b89401d815a17040119489002201c404f804901f6052c19383a30075006e00a94890012493400d801d1bea0f4492181e503f6180c03891d3091a012c02a801100910176b8980ee80ab008c07880fb029603ac12c95d50f89012e2e08023002202b4025805301e2052c0b781d280a7080c19c404b905247c48aa401d8036005492694890012008c008839f03c201cc00e80ad1fd20eb43ca926101222d64029820300960ce2029c3812186051a00ec023002a4934a44800900360e7c00e80eb2baa0a1200ec01b2912170400880bb073e00f200dc0150036031406181fb06da0f441c5801c809720a441a883f2a6603bc6058104803b0e7ca448015249a008c00883b500920a0a00dc015249a52242e0802300360e7c00e8183095a008c07d80a30162062c6378045845649d200ed489002a006c1cf924d0b820044051801d1152500401e812f023603dc1c580930df500f6a8788a9023100762ed82b28037493401180111bea0f4492180b103ca01c400d94012a1e042c086969b01f1006e078818b18de57ea00ac0232912004417b831b061a0c64183801d007a005400d804501ea03ec1c0804b016203c40c58c6f13b21de413b87ef034e06940f2816d00a6401c50883670295014e058818303c2178438a80a08097008c0c18319049246340b681db073e36b4bd98250808b522418680112e2600446ec821d2b4a075a00dc015003a008ca44801100960e2c6e78045079a0e7c00d80fb022606d4191950c80370054022805300960e2c1e683a9060e131400d4053a912008c48e80548037011400a804b07162ff418d803d00360c6401180530c1214dc1af84ed09e60484b6785d31f29011600a804b07162ff401e801d060e0c6c0119489002207cc1e080451b5a017403392770c0a07145d4835f010a06d41368784810b36bc7da827d1f5d01de3f580c680cf3d4c77781b50ae6576427e8f4c80bb07cc01194890782011418382de80970c1c01194890c0e07cc1e0804505be181c00880232912007401e801503ca07e41e0804502a201749dd81f31b5a014c1f1860524ee13b40e2804b02ca0a4410c81b502ba1e1202ecc951dde013ca87817e80a7522401180112482019200ad489007a007400d83190046097413183bd07920f0c6ca807700a6005434895a52c4a181c00881db049e09241c2804901f603c43e2814a802b006c12e83c9077a3654029826904c600f418c830d2912008c00886690c0e077c0ed82490c161404ba396ed002a12ac01a86290239014e1838dad019a19a427d90fe807b02eca44806300a607cc00e801b06320c3418d80230022025c1e183b900ba019c02d851f007a12843049001091a09642e08eea80cf008c01a8067261a280cc4886db02a604f2033cf491eaa09940cf81270746155a032c13f30023d4202ec0232de65bd4537813f300239fc55a405380a60ee404b4055810e02140c081b701c1014e00d8023291201141b58dac8093080c8d640458022060c709950f01f9007600d8319061a551c15984d92991006e02e86ad00ba007418c830d008a02c4a7d949b0492006c029805502fa15ac0098216808b0074a4480f3060e01142c9804880ab02b411c83ab04bd012618680b50299011600e899b015a5224079830d004600440cb804501ea0154300875912da20a42a280a505720192022c197003a266c056948901e60c3418d801100921d1c00980450a8a019c049816102d65e2c4b6803510522c8c13680a480cf00740cb801129120c6c186804900260114011805d015a03cc183800d0b222a049868255015600440a4808b1cc64dac196404581e6008c1c0818b028e00340a4930d1cde06f459380448093065c00e899b291203cc183830d00460044024818b028e00342c88a8104aa2db488981491cce63ec72e4049803a065c18694890046012402e80ad01e60c1c18d80112226019c049800d0b222a0412a8b6d011602ae3558056811725b40a488291cce3974328904080cf02b42a2816102d65e2c1b28065815600d2024c01d291203cc18c830d0046004c0328055016a01240e8406584923f94069821680930c34a44819703960154049804880bb022c00e805d00ce5224079809d016a0c3418c80b1002201c403b8065021a024c006817f13f5022e0339489013a0c3418c80b1060e008c008818b001a051c03b808b0b224c347618255030d02d601180ad06360044078814f01de25b4bc58829006a1d6401180f103021514baf80a501da02ae591826c80cf0174a44809d01e60c6c011807100ce03c40a780f9064a54b4bf780ed156200d2033c01d011601dc038805d0046522405680f30022019c0a5816f028e052419380890fd2)))) (q (q (ReplayFast.packedGroup 6 0x17bc011800f035e05841c0873d064a5a4447c821d23f200bc0748bc52c8a554cc638034805f00bc01181af0702003c1928271235900be00285ef004606bc1c0800f064a46b4091873d11e647c475d814f00ce0e543828bc5009a159a002c005035e008c1c0873d105a00140d78023005e0e040079293043a071c022402f807e00140d78023001e0e040c4950e8057099c89740058146003c0158325000204e400280352fde088c07992930ec21b744148799025220d472a40058056000409c815f035e1aac1c980f3005e089404e898702b2024c002986508925d8c29981bb04ce3b6a002c13902be056404981ef000900be01580010d56057c00783250a8a00bc0ac98a9062500be09c836301260c140ce819510de5d8c017402b804600041eb400f804600ac0d7800f020601f448f82f72c4a015c027838102c606f4a35404f8056003c48f803500fa028c02780ad008e06bc011806701be01da02bc02b02060bdc051804f015a011c01183d702be04e402b8158809f013c0158023012a011c0784095812e013c051802b0e7a026c0a688db116a01f40798f93012a00d204dc0470055025e027802b035e011c0a740058026008c30986ab130e0012048d3890069013e01580a30046040c00082f7009e057c09c83d700af033c094404f8056028c0cb81031f1200040078023035e015c01c804f028d015e0f581252e26015c8ba402f805e1ea425a83f3040a123401a93672c062c7450e402b8146042c011814b0e7a63e48f28203020a0cdc72b802a811f08741118044811722d43d8862d17a21bf2044c1770256056a043c33304e604e2042c3d704e60e02040c063029501e610283a480df075c01a80c9044600ac1d180fa80d306bc11181aa80cf04b40b0833300d2019c0a7406980de01a401a406f808e042410d833280d3011c113810880cf1a342ab406380ba1ce490289050d5a03ec04e80f1028e0e8c143405d81ea0d8c00081aa80b337e42eb8277006d011e023800680ab63cc01a404b91b6569443a821d2dde1d7c4a64025804a057a01cc04b07ad006e07d83d7005258fa003c041011e015401a80070036088c39c803902d6155c28380590b8e044a02cc07d026e03ca02ac001025200e601a80070036088c01c9670803700040d8804100aa006c78485450b86008c0a385f1009708d41c0401b807e012c00d818280ab01040008035004600a404d814302c6554c44288a7011e0f5c1c0960f0a0e03cc03e96b301f5012602d8133046603ea00dc9ff06520e440c2801b00b201bc1c34045ab4a00d2003c04500f2001c024803f0d5a1aa43558169031e00d409d81391402170c2884007809200fc09d813900f2034435686ab066605a40c7803507f62804bd288c5110a1234453974f000d013e2a2834e809301240238034809300fc2f580630096012402780f280970e440c280b9026a012a027c60f007e180401180f506461cf42b88138809300fc03181391e12063c30085eb00fa04bc024804b0b8a16a2025c391030a006c02c87492e7501261c88049030a02e409a4049807e01f4097806302723c240c786010722171402481350a7e17c2024c1393036180201ec6bd0d7e1234105403ba45a049a00dc24b04a6096a00ac12d02720f5c1118136801b049c2838114800f06140034003a3e2459430c812d01fe123434f98c90d7a4bf40934001808a00f401180a32912006c008800d208a025c356821f071605d400182b7002a051c0a58327007602b406082b30fea05bc07984490e56004c044814900b61fa41339215034a000404684d50ad2066c08881928077025c1c5814b01f6012c12b824d02da08c200ad489001a004404b838b00910036022803d01465224008805500ba14049e7800d0e7a0054300816b1bb2278410e98c703ad00560518045279e00ec006c0450146006c00a94890046004407d818b028e0034986814918be013c0d181e5073e0e8c9c2814a80bb006c30240578c02024c0b54055801e006c303404580364902001c01b0012000cb3b403da912008c078801100b900e6bf280348037028c00e9489003600e406a803500220b144bd80f301ca183c6f881690c0208141094039a912007400d8023028e008c0d780fb0486035401a86a9058a25ec07980e52ab2036c457401b803a170400a9489004600f402b8147003602b42ee81032a8a052c02a814901e2062c0c8816f130e396200dc03d05f65224011805701ea060c01e801d00360054008818b008a57544fc8b23001a00e403482210dce57ac4d48e91248a31942ff8c80808b008ca448057028e03ec01e85c1008a0e8c100814a80af522402b8015003a00ec2e0801101de05ac300809300ce02b42a2976702060412033c011022622a48d69401073e080c0d481a680af0bec01ed4890b8200540118011007a019c02b81f9281e012202bc0ad006a00442a2808101de015cbb380f300fa0412040c0ad0a8a0c8c4b68829106a0ae4a998aa501e5019e01e85dd24c202b4a448035003a170400a8023030603d40a383810eb615140a4805501e2062c03385971006037c737406782c6081401c826d0f5215dc447886e80ab052405685450eb607e4313940f073e0eb40a5895d314e09b4059883a807b008ca4496250b8200f41cf8045007a0e7ca4480350b8200444548211025d) (q (ReplayFast.packedGroup 6 0x1aac73a863730ca14cc0dd83f316560884005800711ba21dc259848d09ca28742478af100f5005ebb189870a66088200ac0432441004e4bd80088023046c0af816b0b420432005c11b03ea057a004c001000e002c02d80050046004cc548009001b03ec08a80f71df6044a004c00d0026002ca2786bd000e016c00280232ec6529407981172c4a00d400888f9245a1edc8f2828f03c6002405c83a30ace048cb3581468023004c038400d81e6001c0059763006a183c0119625001a00444799165002a04b41c0855725fa4a4419190410d7a0e7c05c83b72b2a0cca00ac011008e001c005805b2ec600d4011800d0026001406580f3014e2f6400a4011800e002c02d9763006a008c00680f30022007c00b801d007207b40c7401f80ce0e02008c00700165d8c0119625001a007c008812c803f008c003800b00b6001414a800d2ec603cc08b96250d7e1edc079800d000e002cbb1803501be008cb1285cb02f6009a00ec00700165d8c01a80df0046589400698b101e5005e00b81e311950036011800b000e5d8c02d8005003a0c341ca811b001a049c02f80fb002603cc01a860f022e589446e813727e2236c43b821d0116578c9978119011a09dc49084b527fa14fc2a2804e803b001c02d800500be03ec00e80348027001c0059763006a016c00280230d521abc00980fb00be00763f5812e8027001c005805b2ec600d401196250d521abc0798013039219c403340138046004c199899f0701004e01198b10072267c0c7400b801603cc22280130d561ab435480e5000214cc0dd802a803703ec1eb81470b42052a00cc0b904b2037400c4013800e004c005844501e600045c48ab101ca099c89a401984b20a2a009c00b088a004c0798001171214cc0dd82672259004e0028023000e529418d98a900022e243b180132e6e184caae8a91076240fc083802124761d92009c0f3004600d407280790519002e00f8031005a00cc0798023000e01b40028763015262940238b8107e6103c203803501ca0e92004c5cb0271001e051800700121bb4011800b000a01740a58147000e008c00c80f10016004c0a197050b8254c200cc00b000a008c051800700121bb41a38041010200d2005c00b0046000400380fb0ea6002437681432baa0f5c0148047240a172c10380f1120a1e1c01c80e304ad002e00380230286150400486ed0146052c005803500c6058cb5280010051002e01180070296002407d95d50d56051c3aa83a311e648b441f8f67006d001e051800700021cf409c87af0035001e047800b0002001c39e80092b4e0654076853d11f2481444f91e5120a043cb7192fd01e61af430c814106460cec00c8859091a455c12c4019800e10b443a881900020cd400481d500324f8457d82a48037001c19a813b039e523a003c03f000d003e08a80590251001e00398fd001d005e13585070219003e0238016800f001c0078017ab4e24e4080400f800e00d4111810b2a5a04ea004c00901a2003a004c023027e008c31e8017001e0004004801d078a020a00bc0010036005c00ed56b1e3e59240df401b801e01fca6b81e500460004aea81af0036008c007807f000218f40e8956b2c960772004c009001f003c00e8041029e6184074401d86ee042407480570212003c074873b0ef220cc424801d015e0dda00ec01d006a04240118381038e24e200ec347001d00462ab85a10211003e05180e90e76058446e888b0ef220cc0118381008a003c0848325002200d40e38336802303a40b0873b000a237444580230702011400781090aae049c3aa877910920e8c6fc8f610075003e0238def029d002e002800b068e003cb3d819501da3bec0a0400b806a59ec007800b0026008c0ca80110c7a03b4a87898b2e7a0402008c0050046011c080950f12724fc4091821d00d220fc164813a801f003c30385c10016004405685451f9a59240a0400f801e07e40028013004618f4032801d077e1e6a007c1e50016008c0fc863d001e25ac44691f90fba1fbc0b3814901de00140d3808d01b2147ca13400f815a151400983650281002eab598010b060014008950f0202002c09d8dd904460902002c0050bde0134017956b001d00be002804d005e008caea806111f247e40b181430b2a028c078854128e65e940e7804b0069003e026806100aa03b4002802f001e17bc01180192baa23cc41f88f923ca004c49697a10b821e6c1cf819880ab00142f7804d00c2008c00c95d511f247e42be85412a065e9402a401982ee0064044964880c3008c02695d5240a229c47c883911b61ec41cb806100ee058a030c04d000a17bcab5800f004600fc1cb802f2baa004ca96950f02ee5e840f291130929015eb08814e809f05b4246825a809b00142f7800f035e008c2c4804f00ae00e4078820f1fae58a40f580b9114e5894026981500c2062c4cb8c65078a31ba02bc04f00ae008c0028589035e1cf40488123031240ac1374091aa1e003a02bc00f0046058c04c950e809f008c02781630e7a00141cb858900ae1c141374057801e008cc5f8162809f015c4668837009e00141cb8589001e01dc39e950f02461c141384077800a16242f7800f035e008c1c080391bc6249c0f285c1028e0c9ca99839f140d015e02698a8809f62a4453804dabea1aac01a404587e60fec048402f800a) (ReplayFast.packedGroup 4 0x2c0119625051e004435788f300061de44249205120a47c400b85f7001d005e147826b02325c0c01e9154801b001c00b812300460034bb196250146002c028801a802f09bc003400d8012001c006800b0026008c0dd80190e7a005c07d4019800e02e400580230ef2006c419979700a5005e39e83d7046e052a006c36b0031002e051800d008e004c003801d001606ecbb180230041002e00b8013001a011c00380252ec6002c013938907e6007c0fa812f068603da013c12703ea04b2012c01d0046011c010401f804a056200ec017002600340118047070203ec1eb80f501e2058c025801e802f003402380070026008c39e85f50072005a006c013000e003439e8048801b0e2c00980090046001c006801d04290036003805b001a1cb40118013004e48144828029006a4a4497e80432c7e07d41cf81c1010e09cc4928179038e09dc05e82a08053001cb798008804f001c02d800d0e521cac0098009004603ec093812f008609cc11d8215000e2e0c453836b0bf20a3c00c401d800e016c1eb8115025204e40d682232dd2246403a88f307e6048c38c8569016e1ccc14780e6801b008c00e8047001a007eb129205114e008400f83d6804301ac01a401f920203c2006c0230019007600480130046011c00386112de6569411f822d2cea))) (q (ReplayFast.packedGroup 2 0xc00680130e7a003c09483a32c55003e39e828f002a09cc3b785568017000c006828f0016004c0118109029609ac003c273008651ea001c0072ec6008cb12800b0006006c01a800f025e5b2c089400f8046001cbb19625001a002c001801b04061de4419962b00de0cda001c013000e016c0049763001a) (q (ReplayFast.packedGroup 1 0x1cc004807d071900060008003001a0a3c0098023001603ec08a8007024d002e0058003001a0a3c6e780130046003c1eb8147010a010c773400f8016) (ReplayFast.packedGroup 0 0xa448001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38780 : (runProg 6 (evenMask 217) (s38780,get4 s38780 0) p38780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h96 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7334,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5820,Z1736,Z1736⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6839 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3696,Z7567,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z5018,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6085 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2680,Z6926,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z3880,(R (R Z7755 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5380,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2030,(R Z6410 u28 28),Z2030,Z2030⟩,⟨Z2914,Z7055,Z2914,Z2914⟩⟩,⟨⟨Z631,Z4310,Z631,Z631⟩,⟨(R Z1495 u125 125),Z5657,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u43 Z2245 43),Z6714,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7203,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7434 u28 28),(R u65 Z24 65)⟩,⟨Z873,Z4687,Z873,Z873⟩,⟨Z1758,Z5854,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6864,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z289,Z3741,(R Z7630 u116 116),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z5198,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6957 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z436,Z4068,(R Z7810 u116 116),Z436⟩,⟨Z1235,(R Z5443 u91 91),Z1235,Z1235⟩,⟨Z2068,(R Z6494 u28 28),Z2068,Z2068⟩,⟨(R u121 Z2949 121),Z7083,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4363 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z5685,Z1564,Z1564⟩,⟨(R u12 Z2261 12),(R Z6746 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3317,Z7235,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7484 u108 108) u116 116),(R u1 Z40 1)⟩,⟨Z907,Z4925,Z907,Z907⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2613,Z6889,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3799,(R Z7663 u108 108),(R u71 Z319 71)⟩,⟨Z1123,Z5270,Z1123,Z1123⟩,⟨Z1956,Z6246,Z1956,Z1956⟩,⟨Z2831,(R Z6990 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z490 u76 76),Z4216,(R (R Z7838 u108 108) u116 116),(R Z490 u76 76)⟩,⟨Z1325,(R Z5488 u91 91),Z1325,Z1325⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6558 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7119,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4416,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1640 96),Z5707,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2401,Z6764,Z2401,Z2401⟩,⟨Z3357,(R Z7263 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3653,Z7513,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z4967,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1829,Z6034,Z1829,Z1829⟩,⟨Z2658,Z6906,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R Z7727 u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5328,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z6342 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),(R Z7031 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z559 12),Z4271,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5526,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2162 u46 46),Z6642,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3055 121),Z7158,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4548,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,(R Z6802 u108 108),Z2443,Z2443⟩,⟨Z3443,Z7293,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R Z7355 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5827,Z1741,Z1741⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6843 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3712,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),Z5036,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6106,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2691 u20 20),Z6934,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z387,Z3884,(R (R Z7763 u28 28) u108 108),Z387⟩,⟨(R u84 Z1215 84),Z5395,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2047,Z6430,Z2047,Z2047⟩,⟨(R Z2928 u128 128),Z7061,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z641,(R Z4326 u91 91),Z641,Z641⟩,⟨(R Z1499 u125 125),Z5662,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6719,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7211 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7447 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4700,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1762,Z5861,Z1762,Z1762⟩,⟨Z2576,(R Z6870 u108 108),Z2576,Z2576⟩⟩,⟨⟨Z293,Z3760,Z7636,Z293⟩,⟨Z1103,(R Z5220 u91 91),Z1103,Z1103⟩,⟨Z1924,Z6174,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6972 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4084,(R Z7817 u116 116),(R u12 Z456 12)⟩,⟨(R u121 Z1268 121),(R Z5448 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z6510,Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z7095,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,Z4376,Z679,Z679⟩,⟨(R u96 Z1582 96),Z5690,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2313,Z6751,Z2313,Z2313⟩,⟨Z3322,(R Z7244 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7501,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z5994,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,Z6893,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3824,(R (R Z7683 u108 108) u116 116),(R u71 Z324 71)⟩,⟨Z1127,Z5276,Z1127,Z1127⟩,⟨Z1966,Z6281,Z1966,Z1966⟩,⟨(R Z2851 u53 53),(R Z6995 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4234,(R (R Z7849 u108 108) u116 116),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1336,(R Z5496 u91 91),Z1336,Z1336⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6586 u108 108),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3019 57),(R Z7128 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4474,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1649 96),Z5715,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u43 Z2406 43),(R Z6775 u108 108),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,Z7519,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z4994,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R Z2662 u116 116),Z6912,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3862,(R Z7738 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5355,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6362 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,Z7038,Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4276,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1464,Z5531,Z1464,Z1464⟩,⟨(R Z2187 u110 110),(R Z6658 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7169 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z769 12),Z4581,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1700 65),Z5773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6809,Z2451,Z2451⟩,⟨Z3451,(R Z7297 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R Z7375 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4668,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z5836,Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z266,Z3718,(R (R Z7593 u28 28) u108 108),Z266⟩,⟨(R u117 Z1067 117),Z5041,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1876,Z6122,Z1876,Z1876⟩,⟨(R u117 Z2749 117),Z6940,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3947,(R (R Z7768 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z5406,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2056,Z6446,Z2056,Z2056⟩,⟨(R u57 Z2937 57),Z7069,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z649,(R Z4340 u91 91),Z649,Z649⟩,⟨(R u126 Z1536 126),Z5667,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2253,(R Z6727 u108 108),Z2253,Z2253⟩,⟨Z3255,(R Z7223 u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R (R Z7451 u28 28) u116 116),(R u65 Z32 65)⟩,⟨Z897,Z4721,Z897,Z897⟩,⟨(R u43 Z1770 43),Z5868,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2586 u54 54),(R (R Z6879 u108 108) u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z297,Z3776,Z7640,Z297⟩,⟨Z1110,Z5247,Z1110,Z1110⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u126 Z2809 126),(R Z6978 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z476,Z4114,Z7826,Z476⟩,⟨(R u121 Z1280 121),(R Z5453 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,(R Z6526 u116 116),Z2076,Z2076⟩,⟨(R u121 Z2962 121),(R Z7108 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4396,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1594,Z5695,Z1594,Z1594⟩,⟨Z2332,Z6755,Z2332,Z2332⟩,⟨Z3335,(R Z7251 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7505,(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z4946,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨Z2629,(R Z6897 u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z3829,(R Z7692 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z6306,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2855 117),(R Z7000 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4247,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1352,(R Z5501 u91 91),Z1352,Z1352⟩,⟨(R u121 Z2126 121),Z6610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4492,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5738,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u43 Z2412 43),Z6784,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3382,(R Z7283 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7525 u28 28),Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z4999,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1837,(R Z6062 u28 28),Z1837,Z1837⟩,⟨Z2667,Z6916,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R Z7743 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5360,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6378,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,Z7044,Z2885,Z2885⟩⟩,⟨⟨Z615,Z4288,Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z5570,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u43 Z2198 43),(R Z6682 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7181,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z788,Z4586,Z788,Z788⟩,⟨Z1706,Z5778,Z1706,Z1706⟩,⟨Z2459,Z6818,Z2459,Z2459⟩,⟨Z3469,Z7309,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7393 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4676,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z5846,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6858,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3733,(R Z7601 u108 108),Z270⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨(R u117 Z1900 117),Z6134,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),(R Z6949 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4056,(R Z7799 u108 108),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5415,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2061,Z6474,Z2061,Z2061⟩,⟨(R u57 Z2945 57),Z7073,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,(R Z4350 u91 91),Z653,Z653⟩,⟨(R u126 Z1544 126),Z5680,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u12 Z2257 12),Z6733,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7227,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7472 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4726,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1792,Z5962,Z1792,Z1792⟩,⟨(R Z2608 u116 116),Z6885,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3783,(R Z7647 u28 28),(R u7 Z315 7)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨(R (R Z1950 u46 46) u54 54),Z6213,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z6982 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z486,(R Z4196 u91 91),(R Z7830 u116 116),Z486⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5482 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2080,(R Z6546 u28 28),Z2080,Z2080⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7114 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z704 u110 110),Z4410,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u96 Z1634 96),Z5700,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6760 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3351,(R (R Z7255 u28 28) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7509,(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z4951,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R Z6022 u116 116),Z1825,Z1825⟩,⟨Z2651,Z6901,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3837,Z7697,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5311,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6322,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,(R Z7012 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z551 12),Z4258,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1365 u28 28),Z5521,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2151,Z6626,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7141 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4531,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z6794,Z2431,Z2431⟩,⟨Z3433,(R (R Z7288 u108 108) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3679,(R Z7548 u108 108),(R Z189 u76 76)⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨Z1845,Z6074,Z1845,Z1845⟩,⟨Z2672,Z6920,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z364 71),Z3876,(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5375,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2019 71),(R Z6394 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7050,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z625,Z4302,Z625,Z625⟩,⟨Z1481,Z5586,Z1481,Z1481⟩,⟨(R u43 Z2213 43),(R Z6698 u108 108),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7193,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 Z800 96),Z4632,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1726,Z5787,Z1726,Z1726⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6827 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3473,(R Z7322 u28 28),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z7339 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4648,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,Z5821,Z1738,Z1738⟩,⟨Z2489,(R Z6840 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z5019,Z1051,Z1051⟩,⟨(R Z1866 u108 108),(R Z6086 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2683,(R Z6928 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z369 71),Z3881,(R (R Z7759 u28 28) u108 108),(R u71 Z369 71)⟩,⟨(R u96 Z1210 96),Z5381,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2041,Z6414,Z2041,Z2041⟩,⟨Z2920,Z7056,Z2920,Z2920⟩⟩,⟨⟨Z632,(R Z4314 u91 91),Z632,Z632⟩,⟨(R Z1496 u125 125),Z5658,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6716,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7440 u108 108),(R u65 Z25 65)⟩,⟨Z882,Z4688,Z882,Z882⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨Z2560,(R Z6865 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z290,Z3756,(R Z7633 u28 28),Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z5206,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1911 117),(R Z6154 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6959,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z440,Z4074,(R Z7812 u108 108),Z440⟩,⟨(R u57 Z1239 57),(R Z5444 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,Z6498,Z2069,Z2069⟩,⟨(R u121 Z2951 121),Z7084,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4364 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1566,Z5686,Z1566,Z1566⟩,⟨(R u12 Z2262 12),Z6748,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3318,(R Z7238 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7485 u108 108),(R u1 Z41 1)⟩,⟨Z910,Z4927,Z910,Z910⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨Z2614,Z6890,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z320 71),Z3800,(R Z7665 u116 116),(R u71 Z320 71)⟩,⟨Z1124,Z5272,Z1124,Z1124⟩,⟨Z1957,(R Z6254 u28 28),Z1957,Z1957⟩,⟨Z2832,(R Z6992 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z491,Z4224,(R Z7839 u108 108),Z491⟩,⟨Z1326,(R Z5489 u91 91),Z1326,Z1326⟩,⟨(R u57 Z2089 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7120,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4418,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1643 96),Z5710,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u43 Z2402 43),Z6766,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3359,(R Z7270 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,Z7514,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z4977,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,Z6038,Z1830,Z1830⟩,⟨Z2659,(R Z6907 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R (R Z7728 u108 108) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6350,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2865 117),(R (R Z7032 u108 108) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u12 Z561 12),Z4272,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨Z2171,(R Z6646 u116 116),Z2171,Z2171⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7159 u108 108),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z754,Z4562,Z754,Z754⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u107 107),Z6803,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3446,Z7294,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R (R Z7358 u28 28) u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4665,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5830,Z1743,Z1743⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z6844 u28 28) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),Z5037,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6110,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2692 u20 20),(R Z6936 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5401,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,(R Z6434 u108 108),Z2052,Z2052⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7064 u108 108),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z644,(R Z4328 u91 91),Z644,Z644⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5664,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u43 Z2250 43),(R Z6721 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7448 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4702,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z5862,Z1763,Z1763⟩,⟨(R Z2581 u54 54),(R Z6874 u108 108),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z294,Z3762,Z7637,Z294⟩,⟨Z1105,(R Z5221 u91 91),Z1105,Z1105⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6973,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z459,Z4096,(R Z7819 u108 108),Z459⟩,⟨(R u121 Z1270 121),(R Z5449 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,Z6514,Z2073,Z2073⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,Z4380,Z683,Z683⟩,⟨(R u96 Z1583 96),Z5691,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6752,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R Z7502 u28 28),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4936,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨Z2622,Z6894,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z325 71),Z3826,(R Z7684 u108 108),(R u71 Z325 71)⟩,⟨Z1128,Z5290,Z1128,Z1128⟩,⟨Z1969,(R Z6286 u116 116),Z1969,Z1969⟩,⟨(R u117 Z2852 117),(R Z6996 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4236,(R Z7850 u108 108),(R (R Z540 u76 76) u91 91)⟩,⟨Z1337,(R Z5497 u91 91),Z1337,Z1337⟩,⟨(R u121 Z2115 121),Z6590,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4486,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5730,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u43 Z2407 43),(R Z6777 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3376,(R Z7276 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R Z7520 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),Z4995,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨(R Z2663 u116 116),(R Z6913 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3863,(R (R Z7739 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5356,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6366,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z7039,Z2876,Z2876⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4283,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5540,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6666 u116 116),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7173,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z771 12),Z4582,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),Z5774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u107 107),Z6812,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3454,Z7300,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7379 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4670,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6849,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z267,Z3719,(R Z7594 u28 28),Z267⟩,⟨Z1070,Z5044,Z1070,Z1070⟩,⟨Z1893,Z6126,Z1893,Z1893⟩,⟨(R u117 Z2751 117),(R Z6942 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3966,(R Z7774 u116 116),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),Z5409,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2057,Z6450,Z2057,Z2057⟩,⟨(R u57 Z2939 57),Z7070,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z650,(R Z4342 u91 91),Z650,Z650⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5669,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2254,Z6728,Z2254,Z2254⟩,⟨Z3256,Z7224,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,Z7454,(R u65 Z33 65)⟩,⟨Z899,Z4722,Z899,Z899⟩,⟨(R u43 Z1773 43),Z5872,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2596,(R Z6880 u108 108),Z2596,Z2596⟩⟩,⟨⟨Z298,Z3778,(R Z7641 u116 116),Z298⟩,⟨Z1112,Z5248,Z1112,Z1112⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6194 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6979,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z483,Z4115,(R Z7827 u108 108),Z483⟩,⟨(R Z1282 u91 91),(R Z5462 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2077,Z6530,Z2077,Z2077⟩,⟨(R u121 Z2963 121),Z7109,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z701 u110 110),Z4398,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1595,Z5696,Z1595,Z1595⟩,⟨Z2334,Z6756,Z2334,Z2334⟩,⟨Z3337,(R Z7252 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7506,(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4947,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,(R Z6014 u108 108),Z1822,Z1822⟩,⟨Z2630,Z6898,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z329 71),Z3830,(R (R Z7693 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),(R Z6310 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2856,Z7001,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z547 12),Z4248,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1358,(R Z5502 u91 91),Z1358,Z1358⟩,⟨(R u121 Z2128 121),(R Z6614 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7134 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4502,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5740,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u43 Z2413 43),Z6786,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3384,(R Z7285 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3674,(R (R Z7527 u28 28) u108 108),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5000,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1838,Z6066,Z1838,Z1838⟩,⟨Z2668,Z6917,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z3873,(R (R Z7744 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5361,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6382,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7046,Z2888,Z2888⟩⟩,⟨⟨Z618,Z4290,Z618,Z618⟩,⟨Z1475,Z5575,Z1475,Z1475⟩,⟨(R u43 Z2207 43),Z6686,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7184 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u96 Z794 96),Z4623,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1712,Z5780,Z1712,Z1712⟩,⟨Z2461,(R Z6819 u28 28),Z2461,Z2461⟩,⟨Z3470,(R Z7310 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7401 u28 28),(R u65 Z21 65)⟩,⟨Z859,Z4682,Z859,Z859⟩,⟨Z1755,Z5850,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6859 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z3735,(R Z7610 u116 116),Z286⟩,⟨Z1082,Z5055,Z1082,Z1082⟩,⟨Z1902,Z6138,Z1902,Z1902⟩,⟨(R u117 Z2761 117),Z6950,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4058,(R Z7801 u116 116),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5417,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2062,(R Z6478 u108 108),Z2062,Z2062⟩,⟨(R u57 Z2946 57),Z7075,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z654,(R Z4352 u91 91),Z654,Z654⟩,⟨(R u126 Z1545 126),Z5681,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u12 Z2258 12),(R Z6738 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7228 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z7475 u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4730,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1794,Z5970,Z1794,Z1794⟩,⟨(R Z2610 u116 116),Z6886,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3787,(R (R Z7648 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1118,Z5257,Z1118,Z1118⟩,⟨Z1951,Z6214,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6983,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4200,Z7831,(R Z487 u76 76)⟩,⟨(R Z1312 u28 28),(R Z5483 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2081,(R Z6549 u28 28),Z2081,Z2081⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7115,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z705,Z4412,Z705,Z705⟩,⟨(R u96 Z1635 96),Z5701,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6761,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3352,(R Z7256 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7510 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z4954 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1826,Z6026,Z1826,Z1826⟩,⟨Z2652,Z6903,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z3840,(R Z7714 u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5312,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6326,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,Z7017,Z2860,Z2860⟩⟩,⟨⟨(R u12 Z553 12),Z4260,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5522,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2157 u46 46),Z6630,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7154 u108 108),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4536,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,(R Z6796 u28 28),Z2435,Z2435⟩,⟨Z3437,(R Z7289 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z194,Z3689,(R Z7553 u108 108),Z194⟩,⟨Z1028,Z5014,Z1028,Z1028⟩,⟨Z1848,Z6078,Z1848,Z1848⟩,⟨Z2674,Z6921,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z365 71),Z3877,(R (R Z7752 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5376,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7051 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z626,Z4306,Z626,Z626⟩,⟨Z1485,Z5653,Z1485,Z1485⟩,⟨(R u43 Z2215 43),(R Z6702 u116 116),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R u126 Z3204 126),Z7195,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u96 Z804 96),Z4642,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1729,Z5788,Z1729,Z1729⟩,⟨(R (R Z2477 u46 46) u64 64),Z6832,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3488,(R Z7328 u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7349 u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,Z5823,Z1739,Z1739⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6841 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),Z5020,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1867 u116 116),(R Z6094 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2689 u20 20),(R Z6930 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R (R Z7761 u28 28) u116 116),(R u71 Z370 71)⟩,⟨Z1212,Z5391,Z1212,Z1212⟩,⟨Z2042,Z6418,Z2042,Z2042⟩,⟨(R (R Z2925 u116 116) u128 128),Z7057,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z635,(R Z4316 u91 91),Z635,Z635⟩,⟨(R Z1497 u125 125),Z5660,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u43 Z2247 43),Z6717,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3231,(R Z7205 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,(R Z7444 u28 28),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4690,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1760,Z5856,Z1760,Z1760⟩,⟨Z2563,Z6866,Z2563,Z2563⟩⟩,⟨⟨Z291,Z3758,Z7634,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5210 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),(R Z6162 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z452 12),Z4082,(R (R Z7813 u108 108) u116 116),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),(R Z5446 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,Z6502,Z2070,Z2070⟩,⟨(R u121 Z2952 121),(R Z7085 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4366 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u32 32),Z5687,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3319,Z7241,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z7489,(R u1 Z42 1)⟩,⟨Z915,Z4930,Z915,Z915⟩,⟨(R Z1815 u107 107),Z5986,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2617,(R Z6891 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z321 71),Z3818,(R Z7669 u108 108),(R u71 Z321 71)⟩,⟨Z1125,Z5274,Z1125,Z1125⟩,⟨Z1962,Z6262,Z1962,Z1962⟩,⟨(R Z2848 u53 53),(R Z6993 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z492 u76 76),Z4227,(R (R Z7844 u108 108) u116 116),(R Z492 u76 76)⟩,⟨Z1328,(R Z5492 u91 91),Z1328,Z1328⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6566 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7124 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4470,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1644 96),Z5712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,(R Z6769 u28 28),Z2404,Z2404⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,Z7517,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z4991,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6041,Z1831,Z1831⟩,⟨(R Z2660 u116 116),Z6908,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R Z7729 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5352,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6354,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2866 117),(R Z7033 u108 108),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z564 12),Z4274,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1459,Z5529,Z1459,Z1459⟩,⟨(R (R Z2183 u108 108) u110 110),Z6650,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3071,(R Z7167 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z758,Z4563,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u107 107),Z6806,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3447,Z7295,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R Z7359 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5831,Z1744,Z1744⟩,⟨Z2507,(R Z6845 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z247,Z3715,(R Z7591 u28 28),Z247⟩,⟨(R u117 Z1062 117),Z5039,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u117 Z2746 117),Z6937,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3907,(R (R Z7765 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5403,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2053,Z6438,Z2053,Z2053⟩,⟨(R (R Z2930 u116 116) u128 128),Z7065,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z646,(R Z4330 u91 91),Z646,Z646⟩,⟨(R u126 Z1533 126),Z5665,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6724,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3237 u61 61),Z7220,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7449 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4704,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,Z5866,Z1764,Z1764⟩,⟨(R Z2582 u54 54),(R Z6876 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z295,Z3763,Z7638,Z295⟩,⟨Z1107,Z5223,Z1107,Z1107⟩,⟨Z1928,Z6182,Z1928,Z1928⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6975,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z472,Z4100,(R Z7823 u108 108),Z472⟩,⟨(R u121 Z1271 121),(R Z5451 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2074,(R Z6518 u108 108),Z2074,Z2074⟩,⟨(R u121 Z2957 121),(R Z7103 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨(R u96 Z1588 96),Z5692,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6753,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3331,(R Z7249 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7503,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z4940,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z326 71),Z3827,(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6294,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2853 117),(R (R Z6997 u28 28) u108 108),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4243,(R (R Z7851 u108 108) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1339,(R Z5498 u91 91),Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z6594 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7130 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4490,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5732,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u43 Z2408 43),Z6779,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3378,Z7277,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R Z7522 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4996,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1835,Z6058,Z1835,Z1835⟩,⟨(R Z2664 u116 116),Z6914,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3864,(R Z7741 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5357,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6370,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,Z7041,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4284,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),Z5544,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u43 Z2194 43),Z6670,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7176,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z782 u32 32),Z4583,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1703 65),Z5776,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u107 107),(R Z6814 u108 108),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3456,(R Z7303 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7386 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4672,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5841,Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R Z6852 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3721,(R (R Z7595 u28 28) u116 116),Z268⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨(R Z1894 u53 53),(R Z6129 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2755 117),Z6943,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3967,(R (R Z7792 u108 108) u116 116),(R u65 Z422 65)⟩,⟨(R u96 Z1223 96),Z5410,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2058,Z6462,Z2058,Z2058⟩,⟨(R u57 Z2940 57),Z7071,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z651,(R Z4344 u91 91),Z651,Z651⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5670,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u12 Z2255 12),Z6731,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3257,(R Z7225 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7457 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z4723,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u43 Z1782 43),Z5954,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2605,(R Z6881 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z306 7),Z3780,Z7642,(R u7 Z306 7)⟩,⟨Z1114,Z5250,Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),Z6202,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z6980 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z484,Z4116,(R (R Z7828 u108 108) u116 116),Z484⟩,⟨Z1288,(R Z5466 u91 91),Z1288,Z1288⟩,⟨Z2078,(R Z6538 u28 28),Z2078,Z2078⟩,⟨(R (R u121 Z2964 121) u125 125),Z7110,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z702 u110 110),Z4400,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1605 u91 91),Z5697,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2336,Z6757,Z2336,Z2336⟩,⟨Z3339,(R (R Z7253 u28 28) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7507,(R u65 Z67 65)⟩,⟨(R Z969 u91 91),Z4949,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1823,Z6017,Z1823,Z1823⟩,⟨Z2632,(R Z6899 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R (R Z7695 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),Z6314,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2857,(R Z7005 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u12 Z548 12),(R Z4254 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1363 u28 28),(R Z5506 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨(R u57 Z3031 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4506,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨Z2429,(R Z6789 u108 108),Z2429,Z2429⟩,⟨Z3385,Z7286,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3675,(R (R Z7529 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5001,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1839,Z6070,Z1839,Z1839⟩,⟨Z2669,Z6918,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),Z3874,(R Z7749 u28 28),(R u71 Z362 71)⟩,⟨Z1177,Z5362,Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z6386 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,Z7047,Z2897,Z2897⟩⟩,⟨⟨Z620,Z4291,Z620,Z620⟩,⟨Z1478,Z5584,Z1478,Z1478⟩,⟨(R u43 Z2210 43),(R Z6690 u108 108),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7188,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u96 Z798 96),Z4624,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨Z2463,Z6822,Z2463,Z2463⟩,⟨Z3471,(R Z7318 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7407 u108 108),(R u65 Z22 65)⟩,⟨Z864,Z4683,Z864,Z864⟩,⟨Z1756,Z5851,Z1756,Z1756⟩,⟨(R u121 Z2548 121),(R Z6861 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3737,(R Z7614 u108 108),Z287⟩,⟨Z1088,Z5056,Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z6142,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),(R Z6955 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4060,(R Z7806 u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5419 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2064,(R Z6486 u116 116),Z2064,Z2064⟩,⟨(R u57 Z2947 57),Z7076,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,(R Z4358 u91 91),Z657,Z657⟩,⟨(R u126 Z1546 126),Z5682,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨(R (R Z3261 u125 125) u128 128),Z7231,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R Z7481 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4732,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨Z2611,Z6887,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3793,(R (R Z7650 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z1953,(R Z6218 u108 108),Z1953,Z1953⟩,⟨Z2825,(R Z6988 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),Z4206,(R Z7833 u108 108),(R Z488 u76 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5485 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2082,(R Z6550 u28 28),Z2082,Z2082⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7117,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4414,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1637 96),Z5705,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6762 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7511,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z4959 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,Z6029,Z1827,Z1827⟩,⟨Z2656,Z6904,Z2656,Z2656⟩⟩,⟨⟨Z334,Z3841,(R Z7719 u108 108),Z334⟩,⟨(R u7 Z1146 7),(R Z5315 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6330,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2862 117),(R Z7018 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u12 Z555 12),Z4266,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1433 96),Z5524,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2159 u46 46),Z6634,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3045 121),Z7155,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),Z5752,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2437,Z6799,Z2437,Z2437⟩,⟨Z3439,(R Z7290 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,(R Z7561 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z1851,Z6081,Z1851,Z1851⟩,⟨Z2677,(R Z6922 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z366 71),Z3878,(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z5377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z6406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7053,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z628,Z4307,Z628,Z628⟩,⟨Z1487,Z5655,Z1487,Z1487⟩,⟨(R u43 Z2243 43),(R Z6710 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3206 126),(R Z7198 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z806 u76 76),Z4643,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1734,Z5817,Z1734,Z1734⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6835 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,Z7332,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7353 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z4651,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1740,Z5826,Z1740,Z1740⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6842 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨(R (R Z1868 u108 108) u116 116),Z6102,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2690 u20 20),Z6933,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z386,Z3883,(R Z7762 u28 28),Z386⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5392,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7058 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4322 u91 91),Z638,Z638⟩,⟨(R Z1498 u125 125),Z5661,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u43 Z2248 43),Z6718,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7208,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7446 u28 28),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z4698,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1761,Z5860,Z1761,Z1761⟩,⟨Z2564,(R Z6867 u116 116),Z2564,Z2564⟩⟩,⟨⟨Z292,Z3759,Z7635,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5219 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,Z6166,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),Z6971,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z453 12),Z4083,(R Z7815 u116 116),(R u12 Z453 12)⟩,⟨(R u57 Z1248 57),(R Z5447 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z6506,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z7087,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4368 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),Z5688,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2310,Z6750,Z2310,Z2310⟩,⟨Z3321,Z7243,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z5990 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2619,Z6892,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R Z7674 u108 108),(R u71 Z322 71)⟩,⟨Z1126,Z5275,Z1126,Z1126⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨Z2850,(R Z6994 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z493,Z4228,(R Z7845 u108 108),Z493⟩,⟨Z1331,(R Z5494 u91 91),Z1331,Z1331⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6570,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3018,Z7125,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),Z4473,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2405,Z6772,Z2405,Z2405⟩,⟨Z3373,(R Z7274 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R Z7518 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),Z4992,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R Z2661 u116 116),Z6910,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3861,(R (R Z7737 u28 28) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5353,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6358,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,Z7037,Z2868,Z2868⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4275,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1461,Z5530,Z1461,Z1461⟩,⟨(R (R Z2185 u108 108) u110 110),Z6654,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3092 u64 64),(R (R Z7168 u108 108) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z759 12),Z4564,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1698 65),Z5772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u107 107),(R Z6808 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3449,Z7296,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R (R Z7360 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4667,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z3716,(R Z7592 u28 28),Z263⟩,⟨(R u117 Z1064 117),Z5040,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,⟨(R u117 Z2748 117),Z6939,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3927,(R (R Z7766 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5405,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R Z6442 u116 116),Z2055,Z2055⟩,⟨(R u57 Z2936 57),Z7068,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z647,(R Z4332 u91 91),Z647,Z647⟩,⟨(R u126 Z1535 126),Z5666,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6725,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3254,Z7222,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R Z7450 u28 28),(R u65 Z31 65)⟩,⟨Z895,Z4708,Z895,Z895⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨(R Z2585 u54 54),(R Z6878 u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z296,Z3775,(R Z7639 u108 108),Z296⟩,⟨Z1108,Z5233,Z1108,Z1108⟩,⟨Z1931,Z6186,Z1931,Z1931⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6976,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z473,Z4102,(R Z7825 u116 116),Z473⟩,⟨(R u121 Z1279 121),(R Z5452 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2075,Z6522,Z2075,Z2075⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z690,Z4392,Z690,Z690⟩,⟨(R u96 Z1589 96),Z5693,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7250 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7504,(R u65 Z64 65)⟩,⟨(R u84 Z944 84),Z4945,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨Z2626,Z6896,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z327 71),Z3828,(R Z7690 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6298,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2854 117),(R (R Z6999 u28 28) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4246,(R Z7852 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1340,(R Z5500 u91 91),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7132 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4491,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5736,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2409,(R Z6783 u28 28),Z2409,Z2409⟩,⟨Z3380,(R Z7279 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3671,(R Z7524 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4997,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1836,(R Z6061 u28 28),Z1836,Z1836⟩,⟨Z2665,(R Z6915 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R Z7742 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5358,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6374,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,(R Z7043 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z609,Z4286,Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),Z5549,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u43 Z2196 43),(R Z6674 u108 108),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7178 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u96 Z787 96),Z4584,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R Z7390 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4674,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z5842,Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6856,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3722,(R Z7596 u28 28),Z269⟩,⟨Z1077,Z5049,Z1077,Z1077⟩,⟨Z1899,(R Z6130 u28 28),Z1899,Z1899⟩,⟨(R u117 Z2757 117),Z6947,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4054,Z7798,(R u65 Z424 65)⟩,⟨Z1224,Z5411,Z1224,Z1224⟩,⟨Z2059,Z6466,Z2059,Z2059⟩,⟨(R u57 Z2941 57),(R Z7072 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z652,(R Z4346 u91 91),Z652,Z652⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5671,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2256,Z6732,Z2256,Z2256⟩,⟨(R (R Z3258 u125 125) u128 128),Z7226,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R Z7470 u108 108),Z35⟩,⟨(R u84 Z902 84),Z4724,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z5958,Z1788,Z1788⟩,⟨(R Z2607 u116 116),Z6884,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R Z7645 u28 28),(R u7 Z314 7)⟩,⟨Z1115,Z5253,Z1115,Z1115⟩,⟨(R (R Z1949 u46 46) u54 54),Z6206,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6981,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z485,Z4192,(R Z7829 u108 108),Z485⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5471 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2079,(R Z6542 u28 28),Z2079,Z2079⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7113,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),Z4404,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u96 Z1633 96),Z5699,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6758,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3341,(R Z7254 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7508 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z4950,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1824,Z6018,Z1824,Z1824⟩,⟨Z2635,Z6900,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R Z7696 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5310,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨Z2858,Z7006,Z2858,Z2858⟩⟩,⟨⟨(R u12 Z550 12),(R Z4256 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1364 u28 28),(R Z5508 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2138,(R Z6622 u116 116),Z2138,Z2138⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7136 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4508,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,(R Z6791 u116 116),Z2430,Z2430⟩,⟨Z3388,(R Z7287 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3677,(R Z7530 u28 28),(R u84 Z186 84)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨Z1843,Z6073,Z1843,Z1843⟩,⟨Z2671,Z6919,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R (R Z7750 u28 28) u108 108),(R u71 Z363 71)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7049 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z621,Z4294,Z621,Z621⟩,⟨Z1479,Z5585,Z1479,Z1479⟩,⟨(R u43 Z2212 43),(R (R Z6694 u108 108) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7192 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z799,Z4628,Z799,Z799⟩,⟨Z1724,Z5786,Z1724,Z1724⟩,⟨Z2472,(R Z6825 u108 108),Z2472,Z2472⟩,⟨Z3472,Z7320,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨Z869,Z4686,Z869,Z869⟩,⟨Z1757,Z5852,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6863,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z288,Z3739,(R (R Z7628 u108 108) u116 116),Z288⟩,⟨(R Z1097 u30 30),Z5196,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1905 117),Z6146,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6956,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4064 u91 91),(R Z7808 u108 108),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),(R Z5429 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2067,Z6490,Z2067,Z2067⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7078 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z663,(R Z4362 u91 91),Z663,Z663⟩,⟨Z1553,Z5684,Z1553,Z1553⟩,⟨(R u12 Z2260 12),(R Z6744 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3263 u125 125),(R Z7234 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7483 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4921,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1803,Z5977,Z1803,Z1803⟩,⟨(R Z2612 u116 116),Z6888,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3795,Z7652,(R u71 Z318 71)⟩,⟨Z1121,Z5266,Z1121,Z1121⟩,⟨Z1954,(R Z6226 u116 116),Z1954,Z1954⟩,⟨Z2830,Z6989,Z2830,Z2830⟩⟩,⟨⟨(R Z489 u76 76),Z4211,(R Z7837 u108 108),(R Z489 u76 76)⟩,⟨Z1322,(R Z5486 u91 91),Z1322,Z1322⟩,⟨Z2083,(R (R Z6554 u28 28) u108 108),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4415,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1638 96),Z5706,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2347 u125 125),Z6763,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,(R Z7261 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7512 u28 28),Z88⟩,⟨(R u84 Z1002 84),(R Z4964 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,Z6033,Z1828,Z1828⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R Z7723 u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5325 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6334 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2863 117),(R Z7023 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z557 12),Z4268,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u84 Z1435 84),Z5525,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2161 u46 46),(R Z6638 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),(R Z7156 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4547,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6800,Z2441,Z2441⟩,⟨Z3441,(R Z7292 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R Z7563 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z5016,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z6082,Z1857,Z1857⟩,⟨Z2678,Z6925,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z367 71),Z3879,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5379,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u71 Z2023 71),(R Z6409 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,Z7054,Z2907,Z2907⟩⟩,⟨⟨Z629,Z4308,Z629,Z629⟩,⟨Z1490,Z5656,Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z6713,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3208 126),(R Z7200 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1735,Z5818,Z1735,Z1735⟩,⟨(R Z2479 u64 64),(R Z6837 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3491,(R Z7333 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38780 ok38780)
