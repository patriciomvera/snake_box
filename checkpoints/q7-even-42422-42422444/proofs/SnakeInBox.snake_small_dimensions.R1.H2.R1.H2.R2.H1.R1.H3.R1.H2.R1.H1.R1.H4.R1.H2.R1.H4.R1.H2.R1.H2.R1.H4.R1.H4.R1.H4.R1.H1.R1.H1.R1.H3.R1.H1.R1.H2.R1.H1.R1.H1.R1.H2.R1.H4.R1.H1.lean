import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837753102903230488) (lf 57349) (lf 57349)) (node (lf 6375596059) (lf 918833285802065972) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 1103473178103300116) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269275294) (lf 7453250294686092181516) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1253513) (lf 1053944574500093959) (lf 1253513) (lf 1253513)) (node (lf 56628540203047) (lf 100062404050998) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565910645915652) (lf 1103486373316771876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906480301) (lf 891813891356016662) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 774702704831594520) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1008918473160179788) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336164282380) (lf 138001461477438) (lf 42336164282380) (lf 42336164282380)) (node (lf 991320) (lf 8191210149419573297200) (lf 991320) (lf 991320))) (node (node (lf 47832447049751) (lf 954848889621086236) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 8053981284) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (lf 3326235))) (node (node (node (lf 1138823) (lf 819740903416971292) (lf 1138823) (lf 1138823)) (node (lf 15100797085) (lf 98964100268084) (lf 15100797085) (lf 15100797085)) (node (lf 105015911309487) (lf 1103512760522489876) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272273) (lf 6124994653782087483412) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 116557292945492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 8633995063081749282874) (lf 12416508041) (lf 12416508041)) (node (lf 13893165251) (lf 1103478676869480486) (lf 13893165251) (lf 13893165251)) (node (lf 131407344681134) (lf 6494019610548032061466) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10134659219) (lf 7822257240352062128152) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 116556286312532) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103490773108179006) (lf 6376005711) (lf 6376005711)) (node (lf 7382745150) (lf 999913478834339920) (lf 7382745150) (lf 7382745150))) (node (node (lf 48929945329673) (lf 810742496698466348) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 1103475376321282056) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 855785093397463048) (lf 52232775720983) (lf 52232775720983)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880251736216) (lf 837769593094619190) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 141300197744825) (lf 1130517865746268182) (lf 141300197744825) (lf 141300197744825)) (node (lf 55531914428452) (lf 828755799856988180) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 139271) (lf 128649974726663) (lf 139271) (lf 139271)) (node (lf 58827026571307) (lf 1008908579166224442) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564237449) (lf 1103478677137915946) (lf 14564237449) (lf 14564237449)) (node (lf 2056437) (lf 7969849213937586257956) (lf 2056437) (lf 2056437))) (node (node (lf 29138736029701) (lf 954846690732048408) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416605713) (lf 6845841494) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 1130522266879852612) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 14564139161) (lf 918828890037256236) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 1103500665089097736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 6124985642184786214924) (lf 53332287332377) (lf 53332287332377)) (lf 3260743))) (node (node (node (lf 73735) (lf 954863185621057590) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 954863182601158710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 1130511268944838682) (lf 6644392003) (lf 6644392003)) (node (lf 60480320978986) (lf 828747003898052630) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302667) (lf 128650914381831) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 105561170067520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 1103486374122078256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 7231979452087373643814) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190661) (lf 1008889887468552216) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1053965465221333082) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 1130525565817438282) (lf 123709085556881) (lf 123709085556881)) (lf 3178773)) (node (node (lf 837755303000948874) (lf 1008900882584829996) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576115739) (lf 134702523580428) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154083914) (lf 7231799293808627335180) (lf 51683154083914) (lf 51683154083914)) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 83572212580376) (lf 286727) (lf 286727)) (node (lf 1302683) (lf 918833288083767348) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1103478675661520916) (lf 4362592287) (lf 4362592287)) (node (lf 14966964382) (lf 7969786150348663422988) (lf 14966964382) (lf 14966964382))) (node (node (lf 352267) (lf 102262098051079) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 100063612026934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867589) (lf 1130512369127571492) (lf 14295867589) (lf 14295867589)) (node (lf 7584211051) (lf 7305766419586253045782) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940557) (lf 810731501582188568) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907596) (lf 1008918474234003532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 134703731900490) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 8781650074967428808752) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 85768752775196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 128650914431082) (lf 1482805) (lf 1482805)) (node (lf 48384216432660) (lf 828744803935240200) (lf 48384216432660) (lf 48384216432660)) (lf 3309861))) (node (node (node (lf 1204363) (lf 85771235803164) (lf 1204363) (lf 1204363)) (node (lf 10537345169) (lf 8634085131775761973300) (lf 10537345169) (lf 10537345169)) (node (lf 864796144299327646) (lf 1103473178237517846) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 8191029990041315360788) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 116557293224020) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 954865383100809274) (lf 11879620745) (lf 11879620745)) (node (lf 1630405) (lf 1130507971215212582) (lf 1630405) (lf 1630405)) (node (lf 62129856716849) (lf 999900282681540634) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 8633913979596758794264) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8634085149367948017748) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1130517868430622782) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633159703) (lf 134702523547656) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1071957875511640072) (lf 52232641372183) (lf 52232641372183)) (lf 3326257))) (node (node (node (lf 4630683653) (lf 837768496066019380) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 7822284278442500816950) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 1103512760656707606) (lf 12953526449) (lf 12953526449)) (node (lf 65428391780423) (lf 855785094202769428) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 253963) (lf 8053800967) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 102262635282490) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712265) (lf 1103486373719425066) (lf 1712265) (lf 1712265)) (node (lf 2056439) (lf 6494019617145101828134) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 83568924213272) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 1053965465221333078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 1103492972668338246) (lf 62128917192781) (lf 62128917192781)) (lf 3178765)) (node (node (lf 50031738724379) (lf 954857686519414828) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1130534357481406472) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601495457816) (lf 7010429357724455305228) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3195211))) (node (node (node (lf 1122439) (lf 100064886997046) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 954863184077553718) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1130522264061280282) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245291) (lf 828753600967917590) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 9329115248) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 1053947873035337792) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1103490772168654896) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147479) (lf 8781623047872106397734) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1053925883742339096) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 7517028442) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1130525566220091472) (lf 5839167571) (lf 5839167571)) (lf 3326229)) (node (node (lf 1946370068) (lf 94566053888044) (lf 1946370068) (lf 1946370068)) (node (lf 34088820293658) (lf 1130512367516958732) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826911) (lf 8781325796003048243212) (lf 1826911) (lf 1826911)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 1053925885017407512) (lf 548883) (lf 548883)) (node (lf 10671579287) (lf 954862083894837300) (lf 10671579287) (lf 10671579287)) (node (lf 4228309039) (lf 1103486372243030036) (lf 4228309039) (lf 4228309039)) (node (lf 6510329944) (lf 972878683977744396) (lf 6510329944) (lf 6510329944))) (node (node (lf 1400971) (lf 105562176667712) (lf 1400971) (lf 1400971)) (node (lf 819750800901554310) (lf 864793389076840506) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284410613892) (lf 1130517866685792292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211023) (lf 7674755344256643710998) (lf 7584211023) (lf 7584211023))) (node (node (lf 1712273) (lf 810731503327019032) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 1053954471044661324) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 134704671424600) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754267570412) (lf 999903583229689918) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 711652314142883974) (lf 85769960849436) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 29140413874196) (lf 1130484879457419272) (lf 29140413874196) (lf 29140413874196)) (node (lf 1098997070630109380) (lf 7010456377123196321800) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260711))) (node (node (node (lf 1597587) (lf 85771236081692) (lf 1597587) (lf 1597587)) (node (lf 15100780689) (lf 1053941276905127988) (lf 15100780689) (lf 15100780689)) (node (lf 1581121) (lf 1103478675795738646) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 6272631656766815633428) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 123154362794070) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351817) (lf 1053944574500323386) (lf 1351817) (lf 1351817)) (node (lf 14027382921) (lf 1130514568285077542) (lf 14027382921) (lf 14027382921)) (node (lf 974947) (lf 7010528450110397169700) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 864774699392434200) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 116556286427220) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1130525565012131902) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 8191246185913173721150) (lf 3252619) (lf 3252619))) (node (node (lf 14563877015) (lf 837764094731173932) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 1103489669972656136) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 98965106901044) (lf 13221568645) (lf 13221568645)) (node (lf 3422871587) (lf 8633941017687197483062) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231119024) (lf 1103473178505953306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 531485236082262086) (lf 936849887495585812) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 647199) (lf 123154362990688) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 918839885153534016) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 1130514568553513002) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 855785095410728998) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371454885892) (lf 1053925882802651160) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124835161333678096) (lf 7517012054) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540220432) (lf 1130522267014070342) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 1053936877918928940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 1103472078054785036) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 7674512144379207122956) (lf 123709622493337) (lf 123709622493337)) (lf 3178833))) (node (node (node (lf 1122313) (lf 1053942377691824182) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 1053942375477067830) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 131407411765419) (lf 6494019608349008805910) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 702645111598841880) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1053947873974894656) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 1130517867491098672) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 974903) (lf 1071957877793341482) (lf 974903) (lf 974903))) (node (node (lf 7822122132367603810436) (lf 810733701679185948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 8053981274) (lf 3691405347) (lf 3691405347)) (node (lf 5839151123) (lf 1103512765085892696) (lf 5839151123) (lf 5839151123)) (lf 3277079)) (node (node (lf 10537361557) (lf 8264961099116549947444) (lf 10537361557) (lf 10537361557)) (node (lf 105015911211163) (lf 1103503963892465676) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 828747003226963980) (lf 6510338127) (lf 6510338127)) (lf 9329115143)))) (node (node (node (node (lf 1138821) (lf 83572212826136) (lf 1138821) (lf 1138821)) (node (lf 14966579351) (lf 98962087002164) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 1103496267847827476) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 8781623033578455236620) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217674757) (lf 105562176946240) (lf 42334217674757) (lf 42334217674757)) (node (lf 1368229) (lf 864793390553235514) (lf 1368229) (lf 1368229)) (node (lf 12027664488512300269574) (lf 1103512761596231716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927759) (lf 828752501724708890) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 7822239225953552613400) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 116554944135252) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 134706147819630) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449862207) (lf 972885284000301124) (lf 7449862207) (lf 7449862207))) (node (node (lf 1253401) (lf 1053928082765594652) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1103472077786349576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070629994644) (lf 828753600028393480) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195179))) (node (node (node (lf 872488965) (lf 94567328858156) (lf 872488965) (lf 872488965)) (node (lf 15101075609) (lf 7822257256844736544822) (lf 15101075609) (lf 15101075609)) (node (lf 4362584112) (lf 1130507970141470742) (lf 4362584112) (lf 4362584112)) (node (lf 128658095751330) (lf 7969732111551181389844) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 7527046280383705464964) (lf 9060679766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515657) (lf 1053944574500356154) (lf 1515657) (lf 1515657)) (node (lf 14564335813) (lf 1103503965637296166) (lf 14564335813) (lf 14564335813)) (node (lf 811059) (lf 909828290805055524) (lf 811059) (lf 811059))) (node (node (lf 46730922074131) (lf 954846689658306584) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 1053958868554301524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1130512371275055172) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 8781650082664010203198) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 864785694508711980) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322647) (lf 1103492968507588616) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 8781623031379431981064) (lf 66526963769431) (lf 66526963769431)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 98965107179572) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 918834385582129206) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1130500273828397082) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 8781505944386189901844) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187975) (lf 128649974824971) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 105561170034752) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979607107) (lf 1103512761998884906) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 936849888703545382) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 1053925882802683928) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 128650377510998) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 1130534361642156102) (lf 123709085573325) (lf 123709085573325)) (lf 3244303)) (node (node (lf 102814874558611) (lf 94566053789740) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 1103475376589717516) (lf 12953526425) (lf 12953526425)) (node (lf 52232909905995) (lf 6051207673089068548108) (lf 52232909905995) (lf 52232909905995)) (lf 3178841))) (node (node (node (lf 1188963496369373188) (lf 102263641817146) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12148056197) (lf 1053942375477100598) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 1103478676735262756) (lf 55530505150531) (lf 55530505150531)) (node (lf 9224435015574619766954) (lf 7674638250666331865110) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 6862963498122637312024) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 954875278034370636) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1130525564072607792) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023606) (lf 936849889374634032) (lf 2023606) (lf 2023606))) (node (node (lf 7822230220957885309060) (lf 819740902141902876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 123153356292192) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 86321998758028) (lf 837768494790950964) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998013082) (lf 1103464382010146836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087583) (lf 6272640659568023879692) (lf 6376087583) (lf 6376087583)) (lf 774702708119928856))))) (node (node (node (node (node (lf 155653) (lf 954846692946640920) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 8265060178308352278580) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 1130494775867523092) (lf 4362592315) (lf 4362592315)) (node (lf 15034212510) (lf 7969759128750899150860) (lf 15034212510) (lf 15034212510))) (node (node (lf 1138699) (lf 1053944576446644282) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 100063075139638) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758931139) (lf 1130507971080994852) (lf 13758931139) (lf 13758931139)) (node (lf 130307833036972) (lf 972878684648833046) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 9731940489) (lf 8264916047727113371672) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 112158239801420) (lf 130303739076749) (lf 130303739076749)) (node (lf 43985633050636) (lf 134703329247300) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056427) (lf 8781505959779352690736) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 954848889755303964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 128650377511014) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547396) (lf 6124985639985762959368) (lf 48384216547396) (lf 48384216547396)) (lf 3178789))) (node (node (node (lf 1204359) (lf 837755301926486044) (lf 1204359) (lf 1204359)) (node (lf 12953313433) (lf 1008905279020679220) (lf 12953313433) (lf 12953313433)) (node (lf 105015911309471) (lf 1130534358286712852) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248821465) (lf 6272568606372032331796) (lf 17248821465) (lf 17248821465))) (node (node (lf 81000834017453136398098442) (lf 116557561380948) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515687) (lf 918836586618650682) (lf 1515687) (lf 1515687)) (node (lf 113263053914246) (lf 1130500274633703462) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407344681134) (lf 828755800259641370) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403094675) (lf 837753099346460696) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 1008922871206723668) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130512370872401982) (lf 7449747535) (lf 7449747535)) (node (lf 17248821441) (lf 999917876880851032) (lf 17248821441) (lf 17248821441))) (node (node (lf 48380189523988) (lf 810742498980167724) (lf 48380189523988) (lf 48380189523988)) (node (lf 34638307680295) (lf 1130496974085505032) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254343) (lf 882806691161735176) (lf 65426915254343) (lf 65426915254343)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 94567060668460) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880251736208) (lf 8633913996089433210934) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953575601) (lf 1103500666028621846) (lf 12953575601) (lf 12953575601)) (node (lf 6778552356) (lf 7010528441314304147476) (lf 6778552356) (lf 6778552356))) (node (node (lf 253969) (lf 128651921014874) (lf 253969) (lf 253969)) (node (lf 32438613270563) (lf 102262635266106) (lf 32438613270563) (lf 32438613270563)) (node (lf 1613961) (lf 1130500274902138922) (lf 1613961) (lf 1613961)) (node (lf 2007267) (lf 8781505953182282924068) (lf 2007267) (lf 2007267))) (node (node (lf 46730922074117) (lf 8634031073187070640152) (lf 46730922074117) (lf 46730922074117)) (node (lf 62126769446957) (lf 128649974726742) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1130525565414785092) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 7969822186296669536392) (lf 954857684774584364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 1103503963624030216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 6272559594774731063308) (lf 66526426865689) (lf 66526426865689)) (lf 3293511))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 8265096208204882935862) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1130512368456482842) (lf 13356277955) (lf 13356277955)) (node (lf 60480320782378) (lf 6272631657866327261206) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433739) (lf 128651921129578) (lf 1433739) (lf 1433739)) (node (lf 8633913991695816810634) (lf 1008911877701107776) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113813212455107) (lf 1130507971886301232) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023543) (lf 7969849215037097885734) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 83570937593880) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 123153356161114) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 1130534361910591562) (lf 15101206673) (lf 15101206673)) (lf 3195157)) (node (node (lf 837756402512576650) (lf 94566053871660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576050203) (lf 138001058463756) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083866) (lf 7453160222693544607756) (lf 51683154083866) (lf 51683154083866)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 1008889888743620632) (lf 286731) (lf 286731)) (node (lf 1302679) (lf 954862082821095476) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 1130500273425743892) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 882806691430170636) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 102262634921991) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 1053942376416755766) (lf 11745419427) (lf 11745419427)) (node (lf 13758931077) (lf 1103492970386636836) (lf 13758931077) (lf 13758931077)) (node (lf 62129856929871) (lf 7453367393773962166294) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187977) (lf 8264952076524132401176) (lf 1187977) (lf 1187977)) (node (lf 1062944631225090188) (lf 1008918474770874444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 138002266783818) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 891817192172601406) (lf 2105589) (lf 2105589))) (node (node (lf 100615582834835) (lf 85769960734748) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 1103458883646619656) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 7305586267904576503816) (lf 119311307530389) (lf 119311307530389)) (lf 3162407))) (node (node (node (lf 1335435) (lf 85771235835932) (lf 1335435) (lf 1335435)) (node (lf 12953297049) (lf 1008905280631341108) (lf 12953297049) (lf 12953297049)) (node (lf 864796144299262110) (lf 1130494776001740822) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 8781325800401094754324) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 116557561659476) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450149) (lf 954865383637680186) (lf 1450149) (lf 1450149)) (node (lf 13356277897) (lf 1103490771497566246) (lf 13356277897) (lf 13356277897)) (node (lf 7584202832) (lf 6272640672762163413028) (lf 7584202832) (lf 7584202832))) (node (node (lf 12013723795) (lf 837753101628162072) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 1008922872280514644) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1103500668712976446) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7969876249829001691198) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 8633895976193365557292) (lf 101715094462613) (lf 101715094462613)) (node (lf 531454995955236886) (lf 138001058430984) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 4353854988144777773078) (lf 7969849198544423469064) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211583))) (node (node (node (lf 4630814725) (lf 918833289358835764) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 864791190053584950) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1130534358420930582) (lf 141300197695665) (lf 141300197695665)) (node (lf 65428391780391) (lf 882806691967041556) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 385035) (lf 8053800971) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 1053944574903140410) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777801) (lf 1130507971483648042) (lf 1777801) (lf 1777801)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1008889885857857560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678124) (lf 123152819290198) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395921) (lf 1130514570432561222) (lf 53331750395921) (lf 53331750395921)) (lf 3195149)) (node (node (lf 50031738740763) (lf 954857687056285740) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 1103464381473275916) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900407449987498008) (lf 7231790286609372577804) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244363))) (node (node (node (lf 1237127) (lf 1008906381418037302) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 954863184614424630) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 1103503964831989786) (lf 13624729795) (lf 13624729795)) (node (lf 130307900334283) (lf 7305658333195195957270) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695879) (lf 7822122132363240767512) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 105560633294912) (lf 26941055131685) (lf 26941055131685)) (node (lf 927853687049044106) (lf 1130512369932877872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 7010555475006696325162) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 83570937692184) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 8053899354) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1130534362313244752) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 1946370060) (lf 1053936878321745964) (lf 1946370060) (lf 1946370060)) (node (lf 34088820228122) (lf 1130514566540247052) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690034775) (lf 6051225687487578062860) (lf 53332690034775) (lf 53332690034775)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 83571944325144) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 8634031088580233429044) (lf 12819095707) (lf 12819095707)) (node (lf 4228309023) (lf 1130507970007253012) (lf 4228309023) (lf 4228309023)) (node (lf 6510329936) (lf 999900281742016524) (lf 6510329936) (lf 6510329936))) (node (node (lf 1663115) (lf 1053947873035026443) (lf 1663115) (lf 1663115)) (node (lf 11879637157) (lf 864793389747929146) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 1103500666968145956) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 8781623039076013375510) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 810731503863889944) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 112158240014412) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 138003206307928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986864223) (lf 1071961177267748926) (lf 7986864223) (lf 7986864223))) (node (node (lf 819738705199775878) (lf 1053928081826037788) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557064724) (lf 1103464381204840456) (lf 3557064724) (lf 3557064724)) (node (lf 1098997070630109332) (lf 6272631650169745866760) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309863))) (node (node (node (lf 1597603) (lf 810742500255236140) (lf 1597603) (lf 1597603)) (node (lf 15101075613) (lf 98964100481076) (lf 15101075613) (lf 15101075613)) (node (lf 4362584112) (lf 1130500273559961622) (lf 4362584112) (lf 4362584112)) (node (lf 6913024035) (lf 6493992585651732906004) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552966797) (lf 123154631229526) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 102262635151418) (lf 12416589961) (lf 12416589961)) (node (lf 1777863) (lf 1103496269055787046) (lf 1777863) (lf 1777863)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 7822338305145354944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1053958868151615572) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1103512763341062206) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 8191291221909447508030) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 8633913990591875072044) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 1130511267736879112) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 8781541966586139164680) (lf 53332287348821) (lf 53332287348821)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 98965375369268) (lf 10000375941) (lf 10000375941)) (node (lf 6644097059) (lf 864791191529979958) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 531485236082262054) (lf 972878684514615316) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 647215) (lf 123154631426144) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 954868679890862144) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 1130517867088445482) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 882806693175001126) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 83570400608280) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 8053882966) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298487312) (lf 1103503967784779846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326221)) (node (node (lf 85232590957989897477251082) (lf 94566053756972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1130493675819008012) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 7969660049559096819724) (lf 14564368537) (lf 14564368537)) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 100064618807350) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 100063611895862) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234498250) (lf 7453250300183650320406) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7600842271574581133446) (lf 702645112269930520) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299309604) (lf 105561170247744) (lf 26391299309604) (lf 26391299309604)) (node (lf 1053955576127045770) (lf 1103500667773452336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798679) (lf 8781505956480817807402) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309074) (lf 810733702350274588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959840803) (lf 123153356193888) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 1130534362850115672) (lf 6107586627) (lf 6107586627)) (lf 3293463)) (node (node (lf 10537361549) (lf 8633895980591412068404) (lf 10537361549) (lf 10537361549)) (node (lf 102816351084699) (lf 1130525561656688652) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338079) (lf 828752500785184780) (lf 6510338079) (lf 6510338079)) (lf 9060679691)))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 1008905279020646452) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 1130517865612050452) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321425) (lf 8781650055176219508748) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217805837) (lf 112159514902604) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 864793391090106426) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 1130534359360454692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 7010501423015074758682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 819738700836945944) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 116555078352980) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 138004682702958) (lf 1695823) (lf 1695823)) (node (lf 7919747166) (lf 972886383511928902) (lf 7919747166) (lf 7919747166))) (node (node (lf 13745439023113) (lf 85769960947740) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 1130493675550572552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775721043) (lf 7969741112153366380552) (lf 52232775721043) (lf 52232775721043)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 1008900883591462956) (lf 1409359877) (lf 1409359877)) (node (lf 15101075601) (lf 837769592020877366) (lf 15101075601) (lf 15101075601)) (node (lf 532528) (lf 1130512368188047382) (lf 532528) (lf 532528)) (node (lf 55531981545509) (lf 6272640663966070390804) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046286980976582794) (lf 8053768203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 102262098313274) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712325) (lf 1130525563401519142) (lf 1712325) (lf 1712325)) (node (lf 679987) (lf 972878685588357156) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 954846689926742040) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1053958869091172436) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1130514570298343492) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 8781650096957661364312) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 918828887755554860) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 1130514566271811592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 5534689831825006821388) (lf 53332287348761) (lf 53332287348761)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 98965375615028) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 918834386387435574) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 134702523695130) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 9060679782) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 1008911876090445888) (lf 129205167055019) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 1130534359763107882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 972878685722574886) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 83570937511960) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 128650914381910) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 1130517869235929162) (lf 15101206735) (lf 15101206735)) (lf 3260687)) (node (node (lf 6862900449933387776138) (lf 1008900881376870444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864792845495992472) (lf 1130496974353940492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232909905947) (lf 6272568601973985820684) (lf 52232909905947) (lf 52232909905947)) (lf 3227993))) (node (node (node (lf 1188963496839159814) (lf 102263910252602) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 810742502000967812) (lf 100063611928630) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 1130500274499485732) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444022773874507946) (lf 8781442895090918227990) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957261) (lf 7527046284777389129752) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 954875278705459276) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1103512762401538096) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139288) (lf 972878686393663536) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237015) (lf 837755300651417628) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 7517028452) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 1302559) (lf 8633941016587685855284) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 1130485979774369812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376054863) (lf 828753600296828940) (lf 6376054863) (lf 6376054863)) (lf 810731504870522904))))) (node (node (node (node (node (lf 286725) (lf 954846693215076376) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 918833286741590068) (lf 6375596055) (lf 6375596055)) (node (lf 4362592311) (lf 1103475377126588436) (lf 4362592311) (lf 4362592311)) (node (lf 123160269275294) (lf 828759097855049740) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 106507) (lf 1053944574500093963) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 100063612010550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295802051) (lf 1103489671851704356) (lf 14295802051) (lf 14295802051)) (node (lf 1957999) (lf 999900282413105174) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 774702706844860440) (lf 1187981) (lf 1187981)) (node (lf 792728653582860428) (lf 112158239834188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 134703463465030) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056379) (lf 8191327243009885143088) (lf 2056379) (lf 2056379))) (node (node (lf 84023517438318590189256710) (lf 954848890426392604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 128650914381926) (lf 12550824099) (lf 12550824099)) (node (lf 48384216547348) (lf 828743704423596040) (lf 48384216547348) (lf 48384216547348)) (lf 3195173))) (node (node (node (lf 1335431) (lf 954848891969896476) (lf 1335431) (lf 1335431)) (node (lf 15100797081) (lf 98964100300852) (lf 15100797081) (lf 15100797081)) (node (lf 7084410014100092207262) (lf 1130488178931875862) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821457) (lf 828744804740546580) (lf 17248821457) (lf 17248821457))) (node (node (lf 95117487743109) (lf 1008922873824018516) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368201) (lf 954865381355978810) (lf 1368201) (lf 1368201)) (node (lf 14027382981) (lf 134702523793446) (lf 14027382981) (lf 14027382981)) (node (lf 16040706222) (lf 7010528444612839030810) (lf 16040706222) (lf 16040706222))) (node (node (lf 12013707411) (lf 837753099614896152) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 116556286345300) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 17248813248) (lf 1071975470918910040) (lf 17248813248) (lf 17248813248))) (node (node (lf 48380189523976) (lf 7822239236948668891180) (lf 48380189523976) (lf 48380189523976)) (node (lf 34638307581975) (lf 1103478674856214536) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 891813890416492552) (lf 48934106488855) (lf 48934106488855)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 94567329103916) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880251703440) (lf 837769594302578742) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 141300197744817) (lf 1103503964563554326) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365607) (lf 828759098391920660) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 128652189450330) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 1053944574500454458) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777873) (lf 134702523826218) (lf 1777873) (lf 1777873)) (node (lf 2007251) (lf 8191327236412815376420) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 954846691403137048) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 8053801046) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297862) (lf 1103512763743715396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293449)) (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1130525561388253192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 6493920523659648335884) (lf 66526963769369) (lf 66526963769369)) (lf 3342663))) (node (node (node (lf 319495) (lf 100064618528822) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 954863183406465078) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 1130514567479771162) (lf 13624713411) (lf 13624713411)) (node (lf 58830449360938) (lf 6493992586751244533782) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695883) (lf 128652189565034) (lf 1695883) (lf 1695883)) (node (lf 8633913990596238000266) (lf 105559962189888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 1103489672657010736) (lf 129206509478091) (lf 129206509478091)) (node (lf 991351) (lf 8191210143922015158310) (lf 991351) (lf 991351))) (node (node (lf 117110136316053) (lf 83570400739352) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 8053882970) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1103500669920936016) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227925)) (node (node (lf 1286173) (lf 1053936877919060012) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 1103486371706159116) (lf 32439015923739) (lf 32439015923739)) (node (lf 51683154018330) (lf 7674521151578461880332) (lf 51683154018330) (lf 51683154018330)) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 83571944226840) (lf 548875) (lf 548875)) (node (lf 1564831) (lf 8265096207105371308084) (lf 1564831) (lf 1564831)) (node (lf 4228341815) (lf 134702523645972) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 909828289194442764) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 102263642062906) (lf 1155211) (lf 1155211)) (node (lf 12282290339) (lf 100063612108854) (lf 12282290339) (lf 12282290339)) (node (lf 14295801989) (lf 1130514568150859812) (lf 14295801989) (lf 14295801989)) (node (lf 7584211047) (lf 7674728322658879438870) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 810731502521712664) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 112158239916108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 134704134553680) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 936853188446388286) (lf 2105581) (lf 2105581))) (node (node (lf 100615985504407) (lf 85769960767516) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557179428) (lf 1130480481410842632) (lf 3557179428) (lf 3557179428)) (node (lf 117112149942421) (lf 8191029983444245594120) (lf 117112149942421) (lf 117112149942421)) (lf 3211559))) (node (node (node (lf 1597579) (lf 85771235917852) (lf 1597579) (lf 1597579)) (node (lf 15100780697) (lf 98964100382772) (lf 15100780697) (lf 15100780697)) (node (lf 864796144030826654) (lf 1103475377260806166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 828747003763834900) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 9060434006) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 102260621885498) (lf 12416491657) (lf 12416491657)) (node (lf 14564335815) (lf 1130512369261789222) (lf 14564335815) (lf 14564335815)) (node (lf 7584202800) (lf 828753601907441700) (lf 7584202800) (lf 7584202800))) (node (node (lf 14161207443) (lf 7822284261949826400280) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 1008922872817385556) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1130522266477199422) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 8781532989073698357310) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 819749698234925100) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 1103486371437723656) (lf 105015777091751) (lf 105015777091751)) (node (lf 4353827965996922093590) (lf 8191210127429340741640) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 864791190724673590) (lf 2885984291) (lf 2885984291)) (node (lf 17248559289) (lf 1103472078994309146) (lf 17248559289) (lf 17248559289)) (node (lf 61029808136231) (lf 891813891221798932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 9329115226) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 1053944575440011322) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882010476680) (lf 1103490771766001706) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 83569595301912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126800) (lf 123153356161110) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192721) (lf 1130517868967493702) (lf 62128917192721) (lf 62128917192721)) (lf 3244301)) (node (node (lf 50031738707987) (lf 94564040491052) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 1130485979237498892) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987481624) (lf 7305577262904345001996) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3293515))) (node (node (node (lf 1368199) (lf 1053942377423388726) (lf 1368199) (lf 1368199)) (node (lf 10773132750418740527108) (lf 100061598629942) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1130525562596212762) (lf 14161600707) (lf 14161600707)) (node (lf 130307900334251) (lf 7674593214670058078230) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1433759) (lf 702645110525100056) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 105561170165824) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 1130514568956166192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974951) (lf 7969786166841337839658) (lf 974951) (lf 974951))) (node (node (lf 117110136283269) (lf 774704905868115996) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 128650377511002) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 1103503968992739416) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 15944663597068) (lf 1053936878858616876) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 1103496267310956556) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510338139) (lf 6272586616372495335436) (lf 6510338139) (lf 6510338139)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570936971271) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 954862084565925940) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1130512368053829652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 1071957875780075532) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 1053947875249963072) (lf 1155085) (lf 1155085)) (node (lf 12416508069) (lf 864793389882146874) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 1103503965503078436) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960527) (lf 6272631660065350516762) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 6863008534118911098904) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 116554273046612) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 134705074077790) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986864191) (lf 909834889216999492) (lf 7986864191) (lf 7986864191))) (node (node (lf 819742003801809030) (lf 85769423994908) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 99517816152213) (lf 1130485978969063432) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 6493992579054663139336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 819749699509993516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953264273) (lf 7084387493895012302902) (lf 12953264273) (lf 12953264273)) (node (lf 4362584112) (lf 134702523662358) (lf 4362584112) (lf 4362584112)) (node (lf 15772442819) (lf 828752501322055700) (lf 15772442819) (lf 15772442819))) (node (node (lf 6346382602072256233604) (lf 9060532310) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515697) (lf 1008908577555562554) (lf 1515697) (lf 1515697)) (node (lf 14564253833) (lf 1130517866820010022) (lf 14564253833) (lf 14564253833)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 918817893713018904) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 116555749572692) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1130534361105285182) (lf 14966989007) (lf 14966989007)) (node (lf 3285391) (lf 8781587032269226901566) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 837764096744439852) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 1103490769484300296) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 7674755336560062316552) (lf 66526426882133) (lf 66526426882133)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 11074117765) (lf 11074117765)) (node (lf 3422904355) (lf 864791192066850870) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 1130496975293464602) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 999900282278887444) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 9060679780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 954868682172563520) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 1103503965905731626) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 891813892429758502) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 83570937479192) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 128649974825046) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771728) (lf 1130525565549002822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 1008900880974168108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288703129) (lf 1103473177566429196) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 8191020978444014092300) (lf 15101272217) (lf 15101272217)) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 100064887242806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 1008906378532306998) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 1103475378200330276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234498218) (lf 7969759134248457289750) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187857) (lf 702645112806801432) (lf 1187857) (lf 1187857)) (node (lf 24741830492172) (lf 954875276960628812) (lf 24741830492172) (lf 24741830492172)) (node (lf 1679437) (lf 1130522265537675312) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 8781650071668893925418) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 810733702887145500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840787) (lf 123153356210272) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 1103512765488545886) (lf 6107586579) (lf 6107586579)) (lf 3326231)) (node (node (lf 86322065875085) (lf 819754096281436212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078634) (lf 1103512759985618956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087639) (lf 7010501415318493364236) (lf 6376087639) (lf 6376087639)) (lf 702645113813434392)))) (node (node (node (node (lf 1335429) (lf 810733703893778460) (lf 1335429) (lf 1335429)) (node (lf 10671595673) (lf 98962892308532) (lf 10671595673) (lf 10671595673)) (node (lf 106115691372719) (lf 1103500665894404116) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248821471) (lf 5682272796012252938260) (lf 17248821471) (lf 17248821471))) (node (node (lf 80999653353768227677749252) (lf 112159246712908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 918836584605384762) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504854511622) (lf 1103475378334548006) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040935630) (lf 6272640667264605274138) (lf 16040935630) (lf 16040935630))) (node (node (lf 3422773267) (lf 819738703118647320) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 1053958868151484500) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1103489673596534846) (lf 5436465227) (lf 5436465227)) (node (lf 7919747134) (lf 936859785516154954) (lf 7919747134) (lf 7919747134))) (node (node (lf 48929945346069) (lf 6715425585324827770924) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098977826827436180) (lf 1103473177297993736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106587207) (lf 6494019600652427411464) (lf 48934106587207) (lf 48934106587207)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 1008900883859898412) (lf 2483101701) (lf 2483101701)) (node (lf 864778000343957648) (lf 837769592289312822) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 106115691389105) (lf 1130514567211335702) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798148) (lf 828753600833699860) (lf 6778798148) (lf 6778798148))) (node (node (lf 7527046286980775231620) (lf 9329115222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 102262635184186) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 1103512761730449446) (lf 14027366537) (lf 14027366537)) (node (lf 64877763379250) (lf 999900283352629284) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 29139004497941) (lf 8265096191712208519192) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 116556286525524) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 1130517868833275972) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 14563877013) (lf 918828888023990316) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 1103496267042521096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 5682263784414951669772) (lf 66526426882073) (lf 66526426882073)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 837769595577647158) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 918834387595395126) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 138001058578458) (lf 6644359235) (lf 6644359235)) (node (lf 58830516477995) (lf 8781623037976501747732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433745) (lf 9329115238) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 1053947873035239488) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 134702523875376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 999900283486847014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339658901) (lf 1008889886260592664) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 8053981270) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 1130522267282505802) (lf 15101206733) (lf 15101206733)) (lf 3293455)) (node (node (lf 711654513434574986) (lf 8634085127377715462188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1531963) (lf 1103478675124649996) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 6493929530858903093260) (lf 52232909840411) (lf 52232909840411)) (lf 3277145))) (node (node (node (lf 1122437) (lf 1008908580441292858) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 8634085132875273601078) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 134702523777060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726093) (lf 855785094336987158) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473609) (lf 7822194189957278826520) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 954875279242330188) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1130534360165761072) (lf 44535388872717) (lf 44535388872717)) (node (lf 991350) (lf 999900284157935664) (lf 991350) (lf 991350))) (node (node (lf 30238650343447) (lf 864776898415689756) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 8053899364) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 6272523563778688778248) (lf 48933972369477) (lf 48933972369477)) (lf 3277083)) (node (node (lf 2080595991) (lf 864790092555223092) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1130488178797658132) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 6494019602851450667020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 810731505138958360))))) (node (node (node (node (node (lf 548869) (lf 83571944112152) (lf 548869) (lf 548869)) (node (lf 6375858207) (lf 918833286875807796) (lf 6375858207) (lf 6375858207)) (node (lf 4362592303) (lf 1130496974890811412) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 7010555458514021908492) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 221195) (lf 1053944576715079738) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 1053942375477198902) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 1103490771363348516) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 1071957876451164182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 7822230218754297856024) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 1008918473562914892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 138001998348358) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105595) (lf 8781623053369664536624) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546404981246148614) (lf 954848890963263516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 8053981286) (lf 12550824083) (lf 12550824083)) (node (lf 46734747664404) (lf 6124994647185017716744) (lf 46734747664404) (lf 46734747664404)) (lf 3227941))) (node (node (node (lf 1597575) (lf 954848892238331932) (lf 1597575) (lf 1597575)) (node (lf 15101075615) (lf 1008905279289163828) (lf 15101075615) (lf 15101075615)) (node (lf 864796144299327662) (lf 1130493676490096662) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214564909264) (lf 7010438369321756573716) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293082253) (lf 1008922874092453972) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 954865381624414266) (lf 12416589989) (lf 12416589989)) (node (lf 14564253893) (lf 138001058676774) (lf 14564253893) (lf 14564253893)) (node (lf 131407344681134) (lf 972878684917268506) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14161191059) (lf 8264979098121896673304) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 1008922871475208276) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103496270666399806) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 1071978769453793374) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 819749695953223724) (lf 10268893333) (lf 10268893333)) (node (lf 65425170161703) (lf 1130500272620437512) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 972878683709308936) (lf 52232641470535) (lf 52232641470535)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 819754097556504628) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880117485712) (lf 7527136373262611120182) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 17248559295) (lf 1130525562327777302) (lf 17248559295) (lf 17248559295)) (node (lf 56631493189671) (lf 7010555462912068419604) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 9329049690) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 102262098411578) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335753) (lf 138001058709546) (lf 14564335753) (lf 14564335753)) (node (lf 2007219) (lf 8781623046772594769956) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465157) (lf 954846691940007960) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446929) (lf 123152013983830) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 1130534361507938372) (lf 1712209) (lf 1712209)) (lf 3326217)) (node (node (lf 50029725442067) (lf 8634031084182186917932) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719541) (lf 1103512759717183496) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438565912) (lf 828743704692031500) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162443))) (node (node (node (lf 581639) (lf 100064886964278) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 8634031089679745056822) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 1130517866014703642) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245347) (lf 8781388851895389683734) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1302663) (lf 9060679792) (lf 1302663) (lf 1302663)) (node (lf 8633913991695749628042) (lf 105561170149440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 1130511270421233712) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 8781505954281794551846) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 83570937610264) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 128649974825050) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130522267685158992) (lf 1728595) (lf 1728595)) (lf 3277077)) (node (node (lf 15944730714125) (lf 94565517017132) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 1130507969470382092) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033282596890) (lf 8191029985643268849676) (lf 50033282596890) (lf 50033282596890)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 1053925884748972056) (lf 286739) (lf 286739)) (node (lf 1826975) (lf 954862083760619572) (lf 1826975) (lf 1826975)) (node (lf 4228341791) (lf 138001058529300) (lf 4228341791) (lf 4228341791)) (node (lf 53332622901328) (lf 936849886958714892) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1269899) (lf 102263910498362) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 7822284280641524072506) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1103496268921569316) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897071) (lf 8191237156723686408214) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 810731502655930392) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 112158239932492) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 138002669437008) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007277) (lf 972881985465417790) (lf 2007277) (lf 2007277))) (node (node (lf 6715326495144419672198) (lf 1008892086491807772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557179412) (lf 1103463281693196296) (lf 3557179412) (lf 3557179412)) (node (lf 119311307415701) (lf 8781325793804024987656) (lf 119311307415701) (lf 119311307415701)) (lf 3227943))) (node (node (node (lf 1335443) (lf 85770967646236) (lf 1335443) (lf 1335443)) (node (lf 12953297041) (lf 98964100399156) (lf 12953297041) (lf 12953297041)) (node (lf 860289795624386718) (lf 1130496975025029142) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 6125057704176870785044) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479093893) (lf 9328869462) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515685) (lf 1008908577555529786) (lf 1515685) (lf 1515685)) (node (lf 1712327) (lf 1103492970520854566) (lf 1712327) (lf 1712327)) (node (lf 7583957040) (lf 828755800930730020) (lf 7583957040) (lf 7583957040))) (node (node (lf 12013756563) (lf 864774697110732824) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 116555749556308) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103503967247908926) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7969885257028256448574) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 7527109346167288709164) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 1130507969201946632) (lf 105015777091735) (lf 105015777091735)) (node (lf 4353854987594686316566) (lf 8781505937789120135176) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3309887))) (node (node (node (lf 10000343173) (lf 954862086377865268) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 864791190858891318) (lf 2886000675) (lf 2886000675)) (node (lf 17248559281) (lf 1130493676758532122) (lf 17248559281) (lf 17248559281)) (node (lf 65427854647335) (lf 909828289731313684) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385055) (lf 123153356161031) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 102262635364410) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1130512369530224682) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7010555472807673069606) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 83569729519640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91882494649641645491191824) (lf 128649974808662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396644407632502292496) (lf 1103500669249847366) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260685)) (node (node (lf 85231410240267290920763402) (lf 1008900880974135340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719513) (lf 1130488178260787212) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 7453151215494289850380) (lf 15101272277) (lf 15101272277)) (lf 3342667))) (node (node (node (lf 1630343) (lf 1053942375476805643) (lf 1630343) (lf 1630343)) (node (lf 10773348923200854310916) (lf 1008906378532274230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1130534358689366042) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962027) (lf 8781397859094644441110) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 702645111464624152) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1053947873438023744) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576194228362) (lf 1103496269726875696) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 974935) (lf 972878685991010346) (lf 974935) (lf 974935))) (node (node (lf 6641530511650192507012) (lf 810733701544968220) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 128650914381914) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1130525566756962392) (lf 5839151171) (lf 5839151171)) (lf 3227927)) (node (node (lf 1946320908) (lf 94566053969964) (lf 1946320908) (lf 1946320908)) (node (lf 105015911276715) (lf 1130517865075179532) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 6493947545257412608012) (lf 6510338135) (lf 6510338135)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 83571944390680) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 954862085102796852) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 1130514567077117972) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321433) (lf 8191327223218675843084) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217707533) (lf 105561169854471) (lf 42334217707533) (lf 42334217707533)) (node (lf 11208532105) (lf 8633941019886220738618) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 1130525563267301412) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960495) (lf 6493992588950267789338) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 7084369463003828371480) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1008922871206690900) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 138003608961118) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986733119) (lf 936856486981271620) (lf 7986733119) (lf 7986733119))) (node (node (lf 819742003734659206) (lf 85769960865820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973625493) (lf 1130488177992351752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 7010501413119470108680) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162411))) (node (node (node (lf 1089541) (lf 94567328825388) (lf 1089541) (lf 1089541)) (node (lf 15100747921) (lf 7527109351664846848054) (lf 15100747921) (lf 15100747921)) (node (lf 532542) (lf 138001058545686) (lf 532542) (lf 532542)) (node (lf 15772442787) (lf 7305649324896429572116) (lf 15772442787) (lf 15772442787))) (node (node (lf 7526974222789667537028) (lf 6845808651) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450121) (lf 102261427224634) (lf 1450121) (lf 1450121)) (node (lf 1630345) (lf 1103500667102363686) (lf 1630345) (lf 1630345)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091))) (node (node (lf 29138736029715) (lf 918817894920978456) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 116556286443604) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103490773510832196) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 8781623061066245931070) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 8633941012189639344172) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 1130512367248523272) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 8191327221019652587528) (lf 48934106603545) (lf 48934106603545)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 1008905281906409524) (lf 13221601413) (lf 13221601413)) (node (lf 6644129827) (lf 918834385313693750) (lf 6644129827) (lf 6644129827)) (node (lf 5033730115) (lf 1103478676064174106) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 1071957876316946452) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 9329115236) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 105559156768832) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979639883) (lf 1130525563669954602) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 1008889885857890328) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 8053899350) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448525) (lf 1103512763877933126) (lf 14027448525) (lf 14027448525)) (lf 3211535)) (node (node (lf 102815008792731) (lf 1053936877918961708) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1130494775330652172) (lf 12416622745) (lf 12416622745)) (node (lf 123159866671256) (lf 8781316788803793485836) (lf 123159866671256) (lf 123159866671256)) (lf 3342673))) (node (node (node (lf 1188959098322862084) (lf 918836587893719098) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185285) (lf 100062403969078) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1130496975964553252) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 8191120063133374562326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 6715389545532692463640) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 8265096220299510841420) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1103503966308384816) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 855785096081817648) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 7822239228152575868956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1053965466160939104) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1130534363252768862) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 10537312397) (lf 8633913994989921583156) (lf 10537312397) (lf 10537312397)) (node (lf 1126004372998078618) (lf 1130534357749841932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087631) (lf 7969732107153134878732) (lf 6376087631) (lf 6376087631)) (lf 702645114081869848)))) (node (node (node (node (lf 1597573) (lf 810733704162213916) (lf 1597573) (lf 1597573)) (node (lf 12953313437) (lf 1053941275965440052) (lf 12953313437) (lf 12953313437)) (node (lf 106115691372703) (lf 1130525562193559572) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441489) (lf 6051207677487115059220) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000833945388945089052676) (lf 112159515148364) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450151) (lf 918836585410691130) (lf 1450151) (lf 1450151)) (node (lf 98531217821735768159698950) (lf 1130496976098770982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040935598) (lf 828753601236353050) (lf 16040935598) (lf 16040935598))) (node (node (lf 5570256915) (lf 7084387477402337886232) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 116555749441620) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130511271360757822) (lf 5436465223) (lf 5436465223)) (node (lf 7919616062) (lf 972891881070067792) (lf 7919616062) (lf 7919616062))) (node (node (lf 48929945346057) (lf 7527082324569524437036) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 1130494775062216712) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232775721031) (lf 828755799051681800) (lf 52232775721031) (lf 52232775721031)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 94567328956460) (lf 4630585349) (lf 4630585349)) (node (lf 1008893188419813520) (lf 837769592960401462) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12953575609) (lf 1103496267982045206) (lf 12953575609) (lf 12953575609)) (node (lf 6778798116) (lf 6494019607249497178132) (lf 6778798116) (lf 6778798116))) (node (node (lf 139275) (lf 9060532314) (lf 139275) (lf 139275)) (node (lf 32438747504683) (lf 8634085135074296856634) (lf 32438747504683) (lf 32438747504683)) (node (lf 1777861) (lf 1130534359494672422) (lf 1777861) (lf 1777861)) (node (lf 2023669) (lf 7231979450987862016036) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 954846690597830680) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 6711623766) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 1103500669115629636) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 12416393353) (lf 8265060173910305767468) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 1130517864806744072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (lf 3227975))) (node (node (node (lf 1105927) (lf 918834388870463542) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 954863182332723254) (lf 15235113123) (lf 15235113123)) (node (lf 5570650179) (lf 1130507970409906202) (lf 5570650179) (lf 5570650179)) (node (lf 60480320979018) (lf 6272586621870053474326) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695889) (lf 128650377510919) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 105560633196608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 138001058758704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 1071957877524906022) (lf 2007253) (lf 2007253))) (node (node (lf 117108525703317) (lf 1008889886931681304) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 123152013983834) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 1103503968053215306) (lf 14027432081) (lf 14027432081)) (lf 3326223)) (node (node (lf 837756402579759242) (lf 1008900882047959084) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576115755) (lf 1130500272888872972) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 828744804203675660) (lf 50033349713947) (lf 50033349713947)) (lf 3342681))) (node (node (node (lf 1187977) (lf 102263641915450) (lf 1187977) (lf 1187977)) (node (lf 56628540137507) (lf 1008906380142968886) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953940561512599404548) (lf 138001058660388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726061) (lf 882806692101259286) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 774702704563159064) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 112156226535500) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099844) (lf 134702926594110) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139288) (lf 1071957878195994672) (lf 8121139288) (lf 8121139288))) (node (node (lf 47832447000599) (lf 918820093944234012) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 128650914381924) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 6493884492663606050824) (lf 48933972369429) (lf 48933972369429)) (lf 3293467)) (node (node (lf 4228112411) (lf 7822338320538517733428) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 1103472078591655956) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212558) (lf 7010528436916257636364) (lf 15034212558) (lf 15034212558)) (lf 819738704393715736))))))
set_option maxRecDepth 524288 in
private def p40099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca832d06501a92bbe3f5876e95d71c0c577869315d541a63b790678fd61d62832c75b20c73e2c0c146d185321b42830c0d50d520d3e3ae834f0f4f1ce43d3505fa0ba31b41028c24a0bb07f41008c46a0b7001c24d4009862e1c0c1a48fe50f42002403180670e5230bc61d87971f2e0b2432d8c3ca0a7021c0448c54a08b040407e8bbe8da30ccc046903f00da10a438487050daa1b4c1839045041a10ac2178431075a0edc08280f320823f6c0999053198e30dc66f8c5d063a07f4043851b011a1b4c36880631fca040407e8d0f17560134298853301723e1c2858474a0ab415482b82eb20b331640fe8c32a0af31540fe8c2ea0ab309c0fe8c4ea0a7337c8298c7e9fb702340fb8fdaa0a70bac66350518f9213723b5c7ed0ed5413e039904d81aa3f7e7ef873ca09716a40c450498546331a823c7e90ef941161998705051a410e106842ea07f1c14381825b05cd40ee382843d075a109a7e5c3a1086240e2214c429203a33f2214cfcb08521c2419d8307065e405468d50358626019438280d51fca1d642188731084e1e3c1d082829f9708347e5502f9fda10c41d08426a00340043c550079fba3f946b58fd91fe53f2e8038199206a4104637903f074240ec5e4806108520bfc67e82fb19b60c4481787290ed61e2c7f68cbf076e312c7e5903d83fa060a817d007033240fc81a842905fe33f481d8bc901fa018417d8cdb06220ba438286d50d921cf43d08073207a0d2401d8431184610ac0dd83330781401e81f83a1206a10a417f8cfd20762f2407e806105f6336c188902f0e0a401c215823d066607dc65f8c231fda00ec3c587290e7a01cc68d819b075e312a820c1f3203140fe3829007084d40f60308199034e01cc01d8c22a0770ab468d503986923e4c14150378fda1e2a81ac429203a40c2819c7ef0ef140c638487050e060c241868091065e40b2817c4290e121c1438180d701b60374215835f020a0c24186902d84b20b9a815c20d0e0a18242ff80f1046610aa814c4f50e063e5c28485071ab2351c6b58455204635dc813c53b0c1140963f687baa047147c033820101aa1d543ac87290e621f443df854f0bd61262810c779203f1fbc3ab501d841a1c14194901b888610aa214c4291a353ff67fe875ca0331c1480bc08f03bd3f5636a86c900d601b41e08fd4885310a480ac705041a404e21f842aa023084c7e344298e0a10a47f7500d8242063a214c0dd01c63fd466d8429065233f41758c9b05da2fdc02a80b5066632fc1d083af189607cc0fb900ca01f1dc43f48790a01b31bc08d81fd00ca308c1568bc9033600ec07e900b830601cc804c76b20031fb439e4fe98fde1d8a214c705200e109c214820d200e3fa47fa8cdb07fa312c80086ef0e39401e21f8d1a9feb1c1438180911fe9401628384eea00703c43045001a0023f2e08a811b1f953e160498f84a003018c382842708560e841878333031232fc7ffc773049e3ff61418ffb8e721e4a7fcc62d0cbd3fde3c980d50e721d727f3c7051fcd3fd619782e29fe73d946bb4fe99fd231bc0fe8c4b1a363fc638283af1fdf10fc2134fe983f603240618705011e077c0f881e503e6308c5fb8041013a1d2c39687a303f6033c06187051fd210ac2188443069233f27f6c24f05053fa60fd80e301e23fa47f5c6091aed3fa638282050402312c6378fe78252078a7f2c3491fc703547f0c7a11fbf1fb43aa4fdd8e0604041a487a10e521d5406a851d0a3e3f5a7edc05301693f66381852b0a4e3f5e6ac8f971ac53f5638280e701d210ba7e9c70501b63f4606e842e9f9f16c437d4fcd8bea274a7e5cfc718dd3f26376871c9f8f1c147e2c08f03c53f0e29f86089f831b9c37e4fbf8a7e189a7dec6e50e3910a61d78d1a884f10a407684269f771b7c2448590815302a428c4fb98dce1bea7dbc1c903d13ed6372871e9f5f1b847d74fb3867610d237fc5b90dfd3ec62b485849f5f0ddc1cd4fad8b7618427d5c6ef0e3d3ea6378871e9f4f1b7c1bc8165073518e601780310c713e9637b85bb02fe16aa7d1c32f05bd3e861a3843a9f3f0cb417045758ad615d47cec47d002a1ecc3f687269f370fdc1fd809104b20cbc1704f998a7e3dfa7b6c46b1ed93e5e049853908d613ca7cac6e107a60e627c9c78b1f231fb43d043fb8e0a0fea7c7c0df01de08fa000c0070006000428f85a5093206147c6c7c11f171fa43b84f8986f20e627c3c0e501d600d27c2c53b09e53e0e085820b035a08f27c0c54301e53dfe10786009efb00c4233846902ee0e5436e4f7b8216082c0d6823e9ef33d947b447e18fda1f827bbc1a7048f04840b84241848e036c1204f7581da090a7b9c10f06c53dc62a787bb0fda1f427b7c32b0d493db6049853909d53dae31287108c3318643884f69977617745e24ab18e061c145584f67847a08fc7afc7230e21180e04984651ebd17fe30180ef0bfd3d961078f638c363d8629a86049ebf141429884ea9ebb1bac2e286fe9eb713542f04f5984b60b7a362c6d30d8a3d5e34087109eab13542f34f538ab6158c0794f518dca1bf27a7c6e90b7a1bfa098c13103b92cae7a78b2b0b6a2d2a7a7c5b90b7e2c7a7a6c6eb0dfd3d2e2bb857900693d2635a838c9e8f0dbc1ff83e69e8b3ce4798864d1dc93d0e12d832d05213d062f58f3f8ada178279ec34305e5) (ReplayFast.packedGroup 6 0x411484b47398e723de629890048e730c5c38190b70e7203f45cb8bbb1ef2196c5b350b78a5214b46a54739a1221c143818739195a318c6a58d410cb61e3c5628b67216b1cc40e590ac8e7342d46a0879312ca1ce45dd87c3211142d6382870318a632c432d8459158a2d9c24d81cb0e771f1406a873b0ebd25963c587930e521ce439e87c312c942ce36890ab011a424410b8fe708521cd418b8c9f199e2e8c29680fd213e042485980f1200a334422c849b0f761f0c39487390e7a1e4c03b8005050942ce10b8fe718aa414c0358705085e03cc1d08535050e335c858c78f040242be39890ad8eb20352855c08d042e1c14381832f05c610bc17d83af0575427e82283170e0a414c62a8ccf19a62e8c29686a916d22b1c0e5905b81aa1d543ac87290e621cf43df8965a0b601da063c08d0da2085c7f384290e6a0204063909d0992427c4b250a98fd61efa853c32f198d423610b8fe70e0a10ac217843107420d443d087290eaa1e2c06a82872119429617d82e2a147085c850c06b075e06524b2c08112ca1b4c36082b90986132c2c88b87166a170c689509f842e01ac38287030d52334c19782e7005e064284ec4c9212d426e3c987e30f85425e0449091062e27ac84b8d410f161e3c39487310f421d6484c86a91a9a319c6b4852d0402035284cc7050e062e0c56382c50699425e04483170e0a1c0c65a8c531976148c354820117062b1c06a82c50eba1e9c1a6509180ca019c65649eb81120c5c382870313d6148c3548b8316d22b1c162834d0f421ca43aa878b01aa3504846c1cb18a527ae65a8d4d1a8214b484840c782060234368821708521cd418b80c1018e04044f5908d099232d46a68d4121231e4c39c87c3093611648138d5aa11b3d9410b806b0e0a334c65a8d4d065e10bc07983a10a760a1c6ad879308b241ce39c87c3093527ae08080c1011a0c5c38287031ace41cc4f584c919a632d41978285210309241735073899235a26b3cd6720b33fc468b4d6781820c5c4f58d411fe2329a6a0c24f050927ae08080c701821e4c39c87c313d63fc468349eb8936127422a859f13d612f42638d4093d734f42608d668e6b1b442148ca300ca0c8484089eb011a416439a8217211a330c1279073035a424467c9097050a1e4c39c87c3096e33ac24d849d08aa167c67384c119e9425e32684b719d5424610b806b064242443e187390f26420c84ac3a10329424684080650c1214fc29d8ceb19da423e326908988b2126a839cca3042e4234661824f1fce316407a80bf064201945d380ff19e23fc47b282bb19f20154839872d0f1a0a1432684af19d541ce04690810f321f24839900519da196c2ee82c909be0ba4815c4f501714016046870320091cd682c80f5018627ac21486d119460c840328c33041a4234661824f21122e9c820902b18b20a0c08d87910e6a1dc40c181990336337c605843f03ee08f2844c2b919bd421622c85a9093d416610689eb011a1b44651842921124234661908f01e2424482c9084a123093c19080650e063f9c62c9091050a19346758f9719da196c3048cf9212717743468b6ca1233f9c62c9081064201943c787310eb20354100860919f1423e3688ca3085227ac8468cc3049e023484490810642019438287030daa1b24215842f079a0e847ea810507820a0c0798fe70f1e3164398875901aa080467c853f0a7633ac676864d0cb62b140e58b66a11b02348408ca3064201943828703065e0b8c17d842b085e0b9c1e683a104920aec14187930e72130c25b87c319ce33ac22a908b8c9a126a844c7050e06021c0448c5919863f1c1979087805e0b9a842d0810642019406a87590e621e3c815908380ca1c1438182831fda0924661832f05cd40ae38283a1205541668209058a0f308cc30249eb93d61c14815c427087e337a4f5c6d1085208348158cf1194640c47fa8cc3049e0c8403283a105061e3c39887590f1a1cb43e48bdf010a420436a86c913d6035407b8ba720f20ae41e050818e0614a4296907f99da3e5c67550799fce316403590311fea330c5ef80851eca044467c852f01aa03dc5d381ad20e641e420e907d81e600a40c85079835a3f9c0358f8303f204840c850738a5e14c42998ced19d6196c22c85dd09c127ae4f58fe718b208047b28cf8a057328c8188ff51986093c190806507420a0c3c787310eb22f7c04280fb0a4603540fd89eb1fce3164100902b19f13f9e0478fe6a0570194042852306421e3c398875901f603540fd878d0e5a1f24304853b0a7e33b4675865b09f2116426e49eb83f630cc82c8205203240ac67c46d188521c1419986d1206241e483f81fb085610bc1e683b719be10c40fd80c3063a02240368be305da41f41a487a10f461ca439687970e9627ac7b2811120be03cc80c81f10a62079404e800500820b2432d8c1693d707ec4f586a9188207f414c8c67192240640f2907293d71c0c4f3869313d541fe21490790da240c47fa833300da1c141069015085610bc1db8cdf17c610c417680090a36148c297907d01e6044411d86051ad141f638188410d2620fa004c08905da03e4004507b9f2e355283cc6d120623fd48245077822a046c8088c54a0eb01cc0018182a0c304042919060869f0d3c06a507381f2010c838c09d06921d2c837c7ef0f4541b6049906b8a62)) (q (ReplayFast.packedGroup 6 0x182466b50cd9fea03d408080fd01f2334c5d18bdb041a10fc0df804d011a02e42ae8244a1933fd486690c920ad433681a824b21970abc63b50c99fea084c7e38123180e40640f28065062e1c1421f9041084e2f6c1d08041013a1d243a587290e5a1e2c3d182870d1a0d32858cd130e1242c4862c2af060d42c606386d111813f4e6898ff10852031c39a86d11fa641e64608c2e9fa7022c18b865b049e0ae41578b95184e03f4175908d05921a343cc906f0699344e0638c370da2031c1a580f1041a1c1436486d50782109c68981fd040a317483c8d169a271b44063834b065e038c38286c90daa0f042138431041a3f4c7f884290a52022c39a83170e06331c32d800917c6410462e811b21623d9468b85dd218a03f45d584c71a26431e2d08b42a18b093c032903501aa0ba4175875718fe1cb402a8779016a07940e850b188521b44063834b065e331c32d8ff10a52022c39a83171a1e040435490b0a1870bac5e94ff18da23fc465350c1807601ca85fc1fd040a314c65d9079a0f240627f8c4290da21cd406388c1193e196c3848703055e0c1c63982eb1ea227b2460c32f06971c1436a86c9041a40541e0842e818f1b442148705042e031c1a5832f118210bc1d78d070c9a329a5acccb10c9a352a1a5c0c7042e3f9c21486d120a63fc45ac9093069632c434988dea17b1fbc3a54fe39fc60d3246fc6d10e6a42cc214868d11bd42ce08080f9196a3de45eb48df88521b443818f97195a14b48488735062e237c1a687a10e5242cc5b648df85d631cc1578ca6869710a436882171fce031c5ac90931fe2414c39a870306963e5c46f90bb85d632341578d0a869710a4326824f00ca1cd418b87051a9642ec85e82c90f2e1e64394872d0f421e347f683a1084e10c41a583490d5203e46a68f7917d142f63498428a17710a43268735062e0bac1768c8917d20ac47bc8d4d208a148c35486932163093c03287050e062db456590b103961ca406a87a10eb20d4439884310f1e109c84bc3a11fd9424e3818c5318ca19347cb8c6296b33fc410b8fe7018e1b4421487030cb6424c629864d18c63f0c636868d16da17d45ac509388523fc410b80c70da20ff484b9092a17304047b28cb4a127196c8498cbb1f8632b485ac6490e3d42ce3aa879705920b2c12681cb18e6035415880fd173d425e21480c707fa192c84b871ea1631d543cb80d503960b32855cd4d1f8635a284bc0c708523fc432d90938e06424a7f8c2171fce414c06384290e6a0c5c36887050e06327c62a80650c9a333c7cb8fc3212e334466b85290402177406a87550eae1d64394872d0e621e843e4878f1fe20a0c84ec3a1084e10c434683509fe31c0c3268ccf1f2e334429480130d2613821a2c0550169031e10b8fe708521cd418b86d10e06031c7cb8fc3068a230464f8cd718aa3344297808b212e019410b8fc319ae1c141008ff101aa3f943ac84310e62109c3c783a1050d3fc610b8fc319ae1774100808b00ca3fc406a9097820203f466984b117453fc6174808b00ca1c143ab87590e5a1cc43bc87c90f1e0a1c14283a1001e004c7e9842f03a2136c07181e509ea026c05d8bda918312dc7f84345842e031c7e18fe708521cd418b86d1068a237c32d908d18a6230465d508d811201941278d4120cf0b24815c78d13af1fbc3cc48c188521b4439a80c7042e0d1446f865b0a520af404483170e121c0c10085dd1182275c18382af056240ac06a87590e62329c3c78d40a05703f45d548df8112085c7e187031f2e3f9c6328cb11ac20804127852f206a040407e8d5b09622eea1a2c0891f861c0c7cb8fe7062e0ba417582ed11be1aa41a18345205631946588d61040201946a0852f1fed4146833878ea0571c0c294865b20564144032909711814146294865b2056022484690510e621e3c6a084af1969414604687030eb2035410085f30bf2313c6338b6115ba01540848233016940ae0448bf3192e32ec6b4808d00aa019408480b91a8213d4285878d1a861cb422b905091bf3f0c7f38317205614a432d869b0fce1cc43c788df197601946a048df8e06237c5b68d41212f1774629502b85da0bac17480891f861c0c7cb8fe7062e2fac6328cb1191a35840328d4100aa14bc100878d0f1e1cb439887790eb21f9c06a869b02020b146ad808d0e063e5c7f38c65021214cc05a860903ca358410081cf02323f6c60b469185d60ba40449091062e1c0c35489e7068a0b145b390970d2204247bc902b01aa072c2fc8f6518d940ae046808921221d5c3ac872d0e621f243c78d41195a32c4639845909ba015481550978112424465a8d4d18ce350429690b50f1d42360448bd7179e2fcc8588d40a063035404f90058eaa1fb43a44ff18e0a1c0c048832f05c642ac8184d67811a013405a49e78e0a1c0c3448ac4932b1c145b48ac70392265239cc04d009e07e2063c6d12122085c7f384290e6a0c5c38280c720623fd4829873917b6327c66780f90a5a1eec5d184c919a61aa45b48ac7211a3fc485347bb8072259403b82850e7a004c39487bb09351ce610b8fe7018e40c436884290e6a0c5c38187391ace427480282ed13ca1a244f35005a1222f5c5f48b8d1a8214b44b24d6781fa03e45c68f651acd1ce684b810101f22fba063c6d1042e3f9c39a8429018e42ac82990b30e72) (q (ReplayFast.packedGroup 6 0x78c820812317ce304c07b819b0ec53f9e1088fe68ec7435c03082e900e61cf439f87ed0fde1e2c3b18fed195243645f382ef05da320c1498ce2a1b3023c38290d51826052c0f281df03c2036c00d80b4a1ab023c38290d4a1af023c382803900762f9c60990d5824607d40f050d1857a1c1486590cd21a2434e106842aa1a31c0c62e90cf879a0f4c4f950cda196084c8618ff1203a337a865c33721930ca406350c384263f9c36a86c90e0a0cec06383371fe210bc1e0904105321cd2860c36f081a0fa27edc1051fb542fe3818337216714dc35150b18ec61fbc39f509d86d20fa284ccc550cb63192846c56b0d793da67b48b968bf3146c29e85370a8617e47f281011ad2356c2ee8c668bf3072c2fc8c6c9f9b3f344ec50798a821a9a83bc7030d4d41ce29b80f2a0c7150c30250578676031c19b8feea097018c66b8ccf20ee0814825505588b2005281ac705042e0ebc21750138206359a808c12320213fc638290129fdf1c0c34f479186d20e3234cd06300ca1d6c3c880d50d320a226aec7ed0f2d1cd639a90c317b535463818cd11f2e333a689c091065e1c1438182e305ce0ba4124903498ef10c41a84bb38fd61e3a5c1cc2f180e2e8c5aac19b03052ba607e80f917191cd617882ed18ed1cc63f587408e531c0c5dd8f97176d1a6e03290c08d23196c65843a980c603548348188818f1b4421487050e061cd418b80c71a260ea46588c2b2166024c7cb8063195a14b434d8691193e022439484270742083480a80f109e600c48088c5303fa046c06a87590e621dbc0c487e78b52182465d472987521b446898cb108521cd4063843f0d371c0c7cb8cad0a5a30ac03190b3062e1c1436a86c90782109c106834b086203c419790bf193e00240448bd701aa3de43aa8cb50e521aa43d083508753031c2148735062e1b4438287030daa1b2403283a90782109c1a580e301e20cbc34d8f9709e600c422990110fce30ec617852d0c9a350483987928fcf414c3818f970862019418b8cc71a0e3174127852d0c9a07f414280090f1e2f8c3988f790eb2343c396c10101a91a6e1d48d131a150ea615783a88d23024c3828703065e0b9c01984f301de404a1d4d0c900ca1a4468980c708521cd418b870305720ea47cb8c3d191a2eec12580fd007a1a6c39687e7069a0d243438431050a1e2c394873d00e6067c6ae820d13c91f9e03287050f421ca43c5828307423fba396c0fd00ca0c5c6ad86a9069a1e84394878b0d260a1234dc2e905d63fd466843a98572019468980c708521cd418b872d0d3632346448b9b118214b432687e719221aa44b28287170e0ea437e47e7973632240328f790f762f4a34dc4290e6a344c03283170da2092c3f38bbb16b242dc6a580fd0d35279608888df8c4209123f3c4290e6a031c39686910d261cd44608093049643240328429062e1c2438182850f161ca439e87e7176e00f4039819b033e30546a8820d202a10fc06e80f1047a091427984ef03ee188446cc4650a31230607e80f9208a3de45c647e7885214b43c587290f421d2404987350e0625944608f790a62180c5c684ef1766021417880450fcd23062148735062e2efc354834d21320ba47fa8ba28fcf13d4050472d80ca0c5c6138b951876092c07e852d0c9a1a6e4b282848d23344c06384290e6a0c5c36887050e061b543648691084e0f0434d872d185630f47cb82af1876309c32682eb21191cb63688735018e344c348869b057a022436486d50e0a109c1e083a108521c2438180630fce024c39682af202a0c1c63980f105d613cc4f2803111be4044629472d8da21b2438184290e6a344c3828691084e0e8436a80c707821a6c03187e71f2e0af40448317049e3fb43c6872d0f320b2417582ed05720abc1068bd319122e6c820852d01fa415484e47e781120c5c658824f1fda1e34396879905920bac1578c8c8d3723045c180630e0a109c1d08429062e1c0c0498f9716aa03c419784f3193e333c018852d0c9a404457488d9050e415c3c787310eb21f9c06a83470d352d563818f9701261c1421580ef043613cc01982e716aa327a460c7050e0630f46178093065e0b9c215803301de13ca348c0c70da21a4483c86911a26031c368842917063fc44608c9ea14f03bc2174ff18daa1b2421f83c1214e1c0c7cb80930e0a10bc077821b09e600cc1738b55999e335c32685a916a92e0e4608cd08d23344c21f8d0b0da2031c21f834b01e2038c21884290e6a1c0c27980312022329c3818f97062e1c0c7f88c3b0c9a2e0c846869105da2f327f8c2bd062e1c0c6838c5d0a5a19340fe8009170642343488be29fa71c0c0498f9709de2fa42838d4c9a27344c21f8fd31fe242c412784290cb601940458735062e1c14381842707423fb43c6872d0f320b241a0902f9ea22bc27e9c4292162196c7e98d131fe214a40458735062e42740fd81fd205e0bac17682af189e41045e94aeb8e062ba43468aeaa05f093c032870505921e5c3cc87290e5a1e843c6902f0691432638283d907a2109a84ec065062e1c1406a87550eb21ca439887a10f1e350484e8feca16310a439a80c7011614a47f88d131fa642c486690c91fea41dc03283170e0a083480a843f01ba03c421383d1047a0794867904117b60bc486550cf8116415c62a80d50eae1cb43bc81d10bba) (ReplayFast.packedGroup 6 0x3d941028d308f9b2f9c0428ce319960c44164824f049a32a464182951a011d061738cca8bf33f9c38387090e821f342fc888108a2082482082af06191f3642086d50d921c241e283bf051e40fc14a83cd060e21b23a0c8410daa1b24384843110da09f41e283bf051e40fc7f8427d88621c0c382874082832944381870518be09f40a084310e831f343a04141867a294462f827d0bf20d0462c83150e0e1c244408451028231548298885060e314c156824f172e0b2407e886f8f2e3e441a441418682294462f827d0282316419e832d0662314c6378065136e0c54381840d081e1c644378c6d20c2224e7b28c6691031c0c382888084fb05041a08c5914a2317c18a833d0daa1b241d0828f18a60ef403283cd04fa0cc46378c59062a1c0c4db8403081e1c646368f6518ce224c83049b798de316438187050e3231b47b28c6713671aa4565488386d20fb2436c7030e0a26cc20189b684fb019462a9053049e419c7f6414194a2317c1a0833d0e0e220c629814104fa11441e6886c9107317c42087070e061c1481f8885110626cc20189b714f30f3422848838e12220a442cc5f0e1217e4441c307052a3172440c7cd152d17e63818705110226ca13ec33d06822104528870704fa05042188451079a0f642fc48418e121c0c048808d06122102436c7030416083c1138c2518da0e9453c85ed14f917e6032834118b2294462f8315067a1c0c441888510da21bc53c90d10f161fb43d0834901ea04040798c670bf23d944fbcc6f112b1c646364885910629442068c5e91070d045288c5f067a1c2438187051366220c52183a5184a063c01782e7218905066298065068231645288c5f062a0cf438487030e0a433c44a8ab91366221c4428a97080a290c8688c5d0f261e3c1e483d10fc61fac4fb89290e6e1e6c1658c5505ce00cc1248259061a041411e81f701662ff42788aa1028204dc63284d3002922568678a51218601ac629834118b2317c19e86d50d921f341de83d1112a03d408080f9048a319c5e7808d1ea522563e683a1062a100c44a50d180ca1c0c38290d0912b01943818705112a0d243d287eb0f1e43467f6828321023152867ca510416430e6298c5f0daa1b243818705184a0f141d287cd148529461a08a5120ae31627f8c295060d294686582131fe2415c66f4373887a31721a0c33d203a0d0436a86c906e6317c528835b0f9a0ad486d4a5186e6317c1a086d50d921c0c201840d136e26ac1e690da910310344d547cd881a1c0c2018a5086e70ad47f383410daa1b2438183bf06e60d6c3e689aa86e71b5436483bf06821c0c1b98a510f9b103468043738682100c68043418daa1b24381870513660d6c54b901d21b23f9c15a83bf21c50cf61a0901d06790d0619e8373068243623a0c40514850d0636a86c90e061c147f382b5077e290c1a090e1152d0d0638187051106221c55c870906b20d841048acb03be41040798233157e17b468b85350a761454687854915410cf61b986d50d921c0c38290c30f9a3f9c872833d19c61d041a08a968e830ba41ba8cc31fce30cc67190e50e061c141e68a43041243441d2829519450cf687287030e0a221c19e8a97079a0f645218acd125208240ef82331eba2afa19ed0e51fce1b5436487030e0a0cf41a0c40507d6290a19ec341067a0ba41ba8fe70e0a1c0c44288811872332c86782eb05da32a46418be7049e0ab486a82cd175e304c3cd90d703361fac3a08072a1cb3f9c36a86c90e0e1c0c3828451077e2a5c871ca4321c3101468047cd98ba31641b990c318be1c0c382888705d2438406e80ed01e21f3462782eb05e231545e782e50662007463780b50e3231b43028acb068608cc54b47cd86e6430c62c90e10e061c1444382e9052a1f3407887030d3a0ce2870c7050e060dcc44382e905c6315417582af189d430e86590c3202a3172861d0cb05d23fd410990c31fe2337a86fc6ef0bde1c7a867c2950536320c1758ce293f734942948d3486eb023c381870506e91f3612c82e48ec7084c217437585ca0b8c01780ed1f8d0dce36a86c90e060dd41fe876307da0dcc1b783690f9a3f9c20189fb21be0a5486783c514a1437e7f3808f0d821b5436487030e0a0efc4f9839b0412048c0f149fb8daa1b2438189fb219e3e541df89f293f71b0436a870313f629441e483988f9b0ba4381870518aa024417282e3003a00cc12c825b01ba03c41878325066213cc6278c5318b231bc63282f100ca0a0c0458529179e1e4c05c87e309ea1d743e684dd08ae31842858c670202103c06a50db853e0ef23b1c76321b643761578c5ca1b7313c1758c5921b30ad462e4763881a1d8a868c2bd0892410439a8bdf05de31ea3b1cfe707be0ff436a86c90e06100c3b1826321a20a541e28a51071a433a868cfe70daa1b243838703077e2944866c2ab08a11d8e7f3808f0d821b5436487030e0a1b4c3b183bf14f2294410481e303be048c1198a7d0bda178c308856b0b62164c53347638daa1c0c3b183c91f2a29423b1cfe70e061d8c4f9838d05d60bbc15a8bdf041241023b1c6d50d920fae15183c486eb0fa41f5837506de0da415f82bd0ec643448668b9718ba0acc1568c5905d6313a868c2e918be2ebc8688be7020607cc6b350d185de0bb464182a919c51d8e38290d118be023c7f38c390412)))) (q (q (ReplayFast.packedGroup 6 0x35dc08d8fd901aa1d5c3ac87ef0fd61de43df81d50bba358c7cb84f31ab2114c2d48498a25f018410480090da2436c88d912920a607ec89791370cb644d406a87590fd61efc89a87190d26083c07780e100c21c0c6b08f9709e63554229849aa26b1c0c2979134a25f414c0a0912f226f083c898c71919ad44be0fd870307c61c5438c912f22621e643f7875701aa44d6296820f200d44ce7cb8d60a2631c0c38282cb06862b2a897c7030e0a2ae429485df01aa1d5c3f78799059a44ae12b82550d7944a686d905303f643fe1078c5f1a6a332c698820b21f230e406a811b0eae1fbc3bc87c921fe196c2ee84e108be075423087138e260f9435e50ff83f643e43818d2521fe3e5c1d08d23224f16a41d450b7a16e35642928d62a24b1d5406a51239ef2349288ec00500ed446e8828315199500261058008a22b093c2194fe19fc20d4287cc7030a4e14ac692907b9f2e348a833d06706420c8c6545067997e0c7c69a5007a0f635827fbc73d00ed169e2d386bc99071c646654a758c9a350251ac65b157213841a2c3e50e260d121d3c3a707470e8c35e47418cb62ae2219cff70509002600480ef01da1c0c21986a7189510ce004820f188e03b438c834b18710d1622f84610d79002636a86c902f64454219800907fa0f143a08c83041e0e9451a811b074a0c7c07780ed01c201843818705068a0f8c53a828304921a9c1738a7d8e32336a53ac1fb0f261f8c3b981890bde17d488b822714e928d63828d1719f2112488b8a7d1469320e88a843300120e940bd86d50d920ff41e2874100c203f483a8c83041e35dc043831f0e061c148038cd707c6448c521500783f603bc07680e10e061c1417382e300660ba42798fe50a523582641c061063e0e9407e90750e82021c10481fb01da03841a287190e061c1480390ed05d20b8a3a0c20901de03b4381911d0e321a8c63743458e0a446c51e40098412449c62f911502f61b5436483c501da083c892843320ce3404004834520ea34d21a2cd010412317c043874102f607ec2978345056a43da575c65b19950d16190806101fa03543aa87590fda1fac3d0878f06a20a143438aea8013082462f808703f6036c07680e100c21c0c382821f089243dc07e831320ea34d42978fe505d20b8c665800905d62f9c1a28c82886705ec10480ed21f2083c219834b18bd10ce076817b21f2449488a80ef0e06449c89487410236021c0fd80ef01da018438184331a5203fc29080d50eaa1d5c3ac87ed0fde1fac39e872b0ef21f243c782850d4e34d43268d231f2e34942ee81d103ca44ac896c00700ed44ae06d80e100c2005426d8037007213d405b8be688671d04030912b050a1e4c3f187c3225a34942938432a25b03bc07087031f2e13cc69184530b5214ac24f512b81de03b438186a71a6a19342578d228867021c0fd80610eba035407e8432a0cf1d0408d808703f60184381912b05061e4c3f1875d0ee6419c0c4819f0b5234b46918f971a4a149c2ee80d501fe17bc694862114e944ae07780ed0e0644a619086a31a69449e0bd80ed069544961a58d30a1f344540bd820900c21b5436483fd063e0e941e2827d21f24474043820f224233e407e912383f603bc0769123050e1e4c3f1875d01aa1a5483b8d76a24703bc07687030d261a9c6bb5121856a345a53ec087063e03b407080610e061c141f181c919ae0b9c17190eb04920ba45f9828301ee00e404e8a7d0f25447e12783e305d20b1a88ec20f18d943e61d290f90806446e38285f51475446620290f8a22b03b40778703222a1a8c65f51178e0a292c2068a90a22b083c65d80ed02f60d2c38c8ca8a2170184885511387c61052888c7310f491d0607680e10e061c14124824f0e81443e030807aa21b182c2ff510b807a01ca884ccdb21a2326a883c061209d441618d831119c521060308840a207196c6b050d5807200ec5eb90d5180544061918cdaa1ff03bc07680e701c21c0c69284f300660a4287ecc9b052a346a83ac0ef01da41da805c06120ea1f8c3c98283001e0014805507580c21d143b99074a1f714bc7ec5051a0a20a1a87cc705080628f287bcce3074a30ca87ac70506521d8a879caef0ef5407e00a80d5203e1caa3cfc7e30f3d40b6381870518f6330c048902ca1e3048487750eda1da31ba868c25921a143be0358219032143b61f18cdaa1cf07fc04390e68f6f1fac3db47c58f621f12875c08d0e061c1417c82e2a1d30cac35150e7882a073c3d787e30efd439680280d4a1c71d5c06a502187c6035481081cea1c3330c1f18ce2a1b7024444250d18e061c1404882f705c9431603080f72189433e0cd8c0ea18b027403a90c38e621d32833c11b030541862b685eb0bc540fe3828213065210aa7f8c089058d3f7e19282e6910b1c0c38288849f231f5c3d88752952f1e7c53ec7e30ea12946046810705fe0d124dbd01d18b1221612d832d05cd22063cf80150fc61cda436cc470e32312a420cfdf00e91f363ae80d48f2f317c7f38c38868330dc19ecfe718b9077e1b4838e82830cf41a08a5103be05022fccd0105722eba0efc8410bf23f9c61c806319c61c0c382820903c6077c820802f0062048c0f28be71826021407c8041013a1d2c3a487ef0fda1d5c3d187970f9a0b9c078830f066213cc1a68d351a4a1aa42948d2901aa) (q (ReplayFast.packedGroup 6 0x422628e80612111460e030849aa30310f468b517fa03a33e2440c0610e061c1444282e71976096418f8881192d45f607e80f717bd45462ee8201010e01848b38d5101ee00e4295914c95632ac407890c78e061a7282ac7d10aa12ac638190b320ee2ac482a85dd0402021c00487050a36150429e8d4b1a4a431c6ad842f22ba03fc1d0811b0b520ea4188901d19d941562ee82010e061a8c04380090e061c14072851b0a7a34946ad8cd1085603fc44282e31962344c1ad8cec95631c0c8598ab0957f1c0c382809105ce00948a84ab1a2d22ac418d917d0bba0804696808700c21c0c8ae8d5b023603fc29080d50eaa1d5c3f687ef0e7a1f443bc8799039e1a8c6ad80ff01ca037c83c9055058d2ac62ee8201010e1c0c5588abf012614f401384f2a2fb1c0c859917ca2a31c24381870501220b8c17380f304b245428bec06b1a5a2afc18d91690e061a8c04385dd1ab603fc10080610a4203543ab87ef0f321de43aa87ed0fa21cf4035800901ca037c83c82c720aa073c08a800322e701d488ec199032141e6030911ca0ab079438482e920aa02d405d80570a2141566ad852117d6026c2f6854e957f177410080871562450455f8d509563356c2908ab09a5b072c0e68d2d20f20cdc82a8d30a0f3415469890151a2d34b60e481cb010e018483c8d2d0a8e45cc187832b066e0cc48918ccb21f2338c07b803905da439404e5179804e03ca897c53720ed34b683c80870e121c0c89780930a7a13bc27984f508a6119428c809522e60c3c19b91231a5a45528b9d12f22d314f483b512fa0f217746928337202a342a83cc5dd0e061c141f19079004a008401380e901d60b9c8975055810e1c0c38283e319ae0244442833122820b9c65d8d610492096418f8c97007a41548598d68a0ab018438180ff0a3a03543ab86a70fde150439590551aa9431e6928337218d3ff67fe80d4a2b7041407950c7a06a342a83cc5dd07c6431c8a98331228241e28a8c1090619450638280910e060cc417380330a7a13ca83cc70320f2352a863c3e30bba07240e5808700120184381852b157e151c0888537204633448b3809309de03dc01c80f309ea027c18790e4957f14ac2ee808700121c243818ab1012614f427784f309ea00cc22984650a322afc0828fd901e60cc46694ab180c21c0c3828cd11ab60244442833101fe2ac2811c5371fef1c0c19886a29fb3021c696c0ff20452afe3818705061e0c5407982e7020e330a558c2e71962096418f8929991a220606a803d1fed002638180ed01de08247ec80f701fe00245e78c671ef21a8c8a040099fb203fc07b80ef01da1c0c382820d041e22047e9892920ee00245588d311ac235dc1f18740956300244948fd901ee03fc07788811fa60834381870515622ae455f871922a12afe4948705156203b40778fd901fe41dc1058c4b1ad62ab42d085ef1ae6188455a4ab1801203b40778fd901fe220483b892901ee3f4c106820b0e060f8c61c8d351a4a196c55890c71a592ac61068fd901fe220400483e31a5212b4691400981da03bc0049077041e083486d917692533f6407b80ff01de22047e9820f041a03b48aa907722b645ac440820f01da03bc0048fd901ee03fc83b915b21b6454c106915507c6082c8b487030e0a177432d8d5522e635bc558819f1252089455f85b9159945ce7ec80ff041e12b46b44881841e08341058fd901fe03dc00490db0e061c1483a888122ee45e41f18ab9155a45ec32d917322d945ee6bb85a9189545e63818d31187234d46948be70b523de48a88b42a2ef332c8baca7d19ad220683a820f041a3f6407f80f701fa448c8b9916d0bba220467c5173a2de1c648b8cbf31ef235a28b7cbf71ef235aa8b6cd6322d71c646b048818012436c7ec80f701fe083c8b3820d22460f8c1059169023641d4062820920a611642ee8d770cb622041498c96a24734c46948be70bba448a8b4d15d179a3de4620516799ae2f6c66985dd1ef23342440c061007a093444082cca2cb312c69a811b07c607528b1d03b198d440e38c9102a2c31d7c06a515f87c644ae32d85df22560b328aecc470bba30f28adcd770bba3f5a8acd15906360c7483b8d34a2b3436c66590772201455e3f5872ea29f44048a74fd78e063f5a8aac7031a4634c47cb85dd1a49454e6a885dd19ad454632d8d24a29f332c18e8d34a26f13cc89b84651a3d21b6829914f03aa046c436514fa1da0f8c898514d81aa3fde3aa87ed1fed452e27a84eea293066c03a514789ea153a8a2c19b03093f66004829f1fb144e60309138a287018401b8076a2571c5489551418012436c104913f82824264637513d97d62fdc2ee913b8cb61382880c31b220144e606a91378eaa1fb439e8061226b00fc03b512f89e63342894d10d0aa943fe81d8d16a1fb1cc43ea44d986360f8c008801303aa13641664fd99fb200241518cde9fb341d47ec505b80c2416a7ecc2090012436c82981fb00c21b4488d90ff2252002486d86d122363f6487e8529226943f610780090da2436c88d91291fb2082482981fb00c203543aa87ed0f421c6466b8d17052a44bc64b4fd98412002486d905303f6018466d820f1aee3f6406a87550fda1e8487e912f85d60d22894c00921b61b4488d820920a607ec07780e100c21c0c894912f18de43b4105820f1896) (ReplayFast.packedGroup 6 0x192c18e852d010e0184127905b8c9a10ca43fd03b010e07fc1f1887ea07703dc07f917090ff35dc18e87031f2e3554296809300c203543aa87ed0e9221fc67c905b206a35a47bc853121162fca81ac7030e0a1aa43498aca90ff1c0c7cb8d771aaa14b418e806101aa1d543f6873d0eb21fac3df878f053e35dc18e8d550a5a002403087051976093c326828910fe126c1d083a5000e311c03a819903290e8e1d385531aee1c0c1288f971aaa14b4049808719ae221465d83210c9a40ec1d18d3103fe40d281dc55319ae094407e9167064a33e281ac7031f2e416c6aa42518aa6094407e912119f126563268ac48c8b0c9487542518aa6358412886451a61192e65d90ff0da119161d38553018e00243828329230210aa1d1c00900c21c0c3828091110a0cbc7fa8cbb05ce10bc21582e9064209241d0843105061e2c3f687a1069245fa128c3a70aa635dc294808700c207fc19180d50eae1fbc3cc825121b6457c66b4251874e154c6bb8529010e07fc030832301aa1d5c3f787991976094466b865b07c6093c16642518aa632ec1d38d770a52021c0ff8061064603542ef899519f20e8c3548d6904a212bc6aa42538cae1af2128c529010e07fc19180d50eb21fac3c787bf08b21934219849f050e094412986f70d790e8e048832301aa1d643f5878f0e061c147f182e905ca092421982830c9619141d1499581221d5c3f7872b0eaa1fb43a48553010e01843818705064a43ac17182e717e60ba41248039125345a404e84d3038f071c00a4553874e40d48a0855301ee03fc8c391228aa7154c1d38929206a450469a831d012643ec100808700c21c0c06a87550eb21fb43f587490fa21efc81d86d119c645544ca8d292192448a845c2ed211540ee1d390fb010e08042a98929206a450469a831d00c203543ac87eb0f7e1d543f687d100120c9c7ec916f2075463604980610e0645e4343918ca2f3024c030870322f140ee694903b1a1d46362aa85510bd613d424c845309e1450638c9140a2f3460c24e84530bd6451e8a384f0a2830a8c68d50c985da14c4845d14b22d140d62a98929074e40d48a0908b01fa03dc07f91230652464a845c3a71252154c81a914101261c0c07884f308a60c3c87d8201010e018406a87590fd61efc86483a71a6a01848aa908b1951450615e83fd06721c646965035925240d48a080fd01ee03fc891901d232545062a983a7206a1c0c4948f97228245e487d8087040234d418e806101aa1d643f5878f14ea031c6545179818e348a8a0c3a721f6021c1008553206a34d418e806101aa1d643f5878f0f7e1d543f687d10e0624a47cb80091fb245048b7c7031f2e002438289951a0f348c215843d1a0d45068a08d4ca2a7002438289939952264c2155151874210ba7ecc0930e063f628a0c31d001201843828cb51a52093c326842f07420a2281ac3a71252154c100808707c61c6481a50af88ca412e0838518a06b40d407b80ff22dd40d665f824f06361c0c04990fb00c203543aa87570fda1fbc39e8799058e34b467e918f05da11945fb850909e13f66298811322f213ca4cac061132934b615a8d1a932b024c38185f50bda12642a7845309ea13c22a9c3a71a5a154c86d91871995154e1d38d2d1a6a43ec10080871fb2154c187832f064a45546548ce30c9a03f482d45539fb20e9c6968d351252002438291670aa6419c18b83210856328c4c9c43d194d154e38180930e0a0b9c01984f109ea13cc29882e305d23e5c87d8201010e018406a87550fda1d243e89169228202cc2f68993132a154c65a864d1a99264e38186890d1a279c0e489929a6b10a469a4fd99a5a1c0c4948f97074e43ec100808700c2336c64f8ccb06423f648b390af20693f661d38cdb193e0c848a9892901261c0c07884ef09e613d42298fd922a140d63b780090e0a10bc1d0904b185e40d46634d2d925234b4078830f231a0c948c880fd01fe464e8be8f7919e146461d387031252024c279846521f60804043806101aa1d543f6873d0e32463e03091351a8d46361d38a7c9a5b24a41d391671a5a436c53e518b8c921af28b3c09300121c0c38280f501fa03dc07f916705ce0094079853119e243ac5f74d2d874e0ff4833892921f60804043806101aa1d543f687490e3234b28b4c039014145065eb8be92053193482d4d2d8126021c00487030e0a336c17182e705d200cc12c84f1193613d4814803d01422fda494c5dd125245a42ee83a7156124a61d385dd1ac624a4668831d21f6080404380611a5a035407e8ced203a4502696c3a70bba358c4948cd1063a002438287590fd61e3c5588d25085e0e846968cb1230f40743684929874e17746b190fb0402021c49480fd01ee33b48758beaa2d3432c69251418e3234926a1c64b0c8a1af2494c0610e061c14048888505ce32c412c8321125134b60308fec95631c646b143a7810e01843818d2d15620e9c0498f970a7a45042798d5519ae11946a1803f230e35a47bc8bf301ee45a4187832b066a33e465d82ed049e0b1c03b91898e621e6a8c3c08700c203fc28f9077061e0cdc69881ff22990e9e1d391858a6e431a1d3cab11ac2177c696808700c235a407f851d1fde0c3c19a8337066232ec6988cd7049e07fc06a87570eb21fbc3f587990f1e0b347f6865d074d3e4e1a88f931fd9))) (q (ReplayFast.packedGroup 6 0x3543aa87590fda1fac39e87bf225a126281acf651a513f561db842e9a0f3d9480e8d2895971c0c4f5c09309e5264e7ea80f2838f0954128853f0a86071c69180c7001203c4382825504a214fc68381c784aa09442a18535038e34a4063800901e21c1412a82510a6a071c694842b087a343a0e3c25504a2150c69a853b0a3617a404380610e061c140e3831d132627ac3688d2519c6196c3548acb039603543ac87eb0f7e42d484449eb84a2150c29a899304aa34d40e3831d0a7614fc28d8087038a0184381870513d6196c80180d503962a843468aca93d700240308ced16b227aa801c7590fd61efc3aa87ed0fa2422432690031945264e14f825504a2071c29d80f100121c1481a89931a4a10ac21e8d0a932709442a182551a6a03c400487030e0a196c562864d132540d612a82510a8634d40e3831d0a76146c07880870012018438281cb01aa1d643f587bf0f1e454c127864d21120a248a88d24838f09442a18255038e40d486d86d1199540d612885430a6a071c12a8d350a7e146c0e28a9f1252072c550864d206a328a550c705154124a6494909f862e0c846514a9f80c201c46618c9f0c9a427a0e3c255038e436c8b18cca838f095412885431a6a14ec29f8535038e2b1c54f91710c8a4074665517184aa40745f34a9f8e12025427c8515153d2b1e3828b591543279c5634a9f8e061c145508693153d071e12a82510a3603c404380090e0a072c0e491710f16071c3228ccb085610f466341c784aa09442a18d350a76146c5ed81c717ad45c612a82510a8634d429d851b19a232c40e3c321038d1e2e01c84f9013e1d2c3f787d321fd0956128800904aa03fc3c5915f9eca457a8b7c3a50cb6290a8afc5e9215534f629a853f1a991e2e128825501ee03fc8af808d01fa450c87483e301ea00240388703092634f430291670f163de427785090c2e13328b3c06d064e03ca69ec2510a7634f28afcf6517dd1e2e1658f651ab635ac32d878aa2873d9467850e99eca42ee5f7864519a5412e66d864517ed34f612a80ff01ee03f41288535221a356c6788bef0c8a334c1f1865b053e1e2e3818705132a32d20d5c0930e0614ec279846508a600c40138f650636021c0048061196a34f4127803f00ee1cf43f687270f1600547f6811902360e8460d8c41031e06ac687425584a2002481382548f07024c38184f308ca009c2778709064e3f6482580f284ab094400482550a361822165c70321d109563c1831b03fe0944043800900c203543ab87ef0f32095416590bb1a8544a63819128a2830c9c83b43a783fe021c1d350798a7e150c6ac425584a2002430487830636021c0ff806101aa1d5c3f78799059642ec12a87590fd61efc3aa87ed0fa21cf41f182510bd214d46ad9079059a0a7c67690350d52126c2a8845b1eb544ae030912ca22b182c2aa50bb87c60c6c043912a84ab0b2c24987830636021c0ff806101aa1d5c3f7879904aa32c412bcb59222909561f1831b010e1c0c38285df0cb60b34562825704aa462a165c2510e0642ec1658d630a8644a619a86a6a17744a43c1831b010e07fc03080d50eae1fbc3cc83e3228232c4676824f21760b1a894c2510e06457c19382cb1ac6150c35142cb8f060c6c04381ff00c203543ab87ef0f321d543f687d10e7a0f8c12880090e061c1489490ff09ea135427c9143110e0b2c30482e901be150c05c8bf6a2bf094438191411ac6150c87451418f060c6c04381ff00c203543ab87ef0f321d543f687d107c60944894800921fe13541668609049e150c65f512980121824886c5350a8635aa87fd10d0a9d1e0e12890ff0f0544262678d510a3e3d9466950ff8012409a3c1c2510012192c88490ff064607fc128808700c203543aa87ed0fa21e0c891d0db18e614d414f8cd31986400e354912898e700243044783a1fe0944004912118e61e0c6a1cfc31a951e0e12881ff010e32242ef8782991300247e18cac8f070c8c03080d50012400c04880090e061c1417182e705d2092412c8fc30eb21fac3c787550fda1e0c1918061191200f4136828505060d9c6a14c73864607fc494c08700c20354004892920062f4e04887550fda1cf403087030e0a0b9c12c8c73007a01da494c09100c2002438187050c9a182407882e7049210ca0e3c091010e018406a825100121c0c382832521a2191417182e705d209240e38fc31a961d5c3f7872b0eaa1fb43a4808700c232245f4803d1251071e043806101aa1d5c3f7872b0eaa1fb43a48bd3007a416c6588bd708b2071a82dc06120b52f4e3ab87ef0e561d543f68749010e01846468bd308b200e40e3c1c701394486191808703fe018406a87590fd61efc0048cd1193e44847e18ccea243002432690891ec6334a87fc2510c96002487f91099f8642da87fccdb012222141fe906703fe021c03080d50eaa1fb439e90a58122002403087030e0a01dc01c803d0c122fdc64d80f1214943ae3ac87eb0f1e1d543f6873d19b602444428cbf07fa419c00480610e061c1488483250496442c17382830332009401783a1074a063c62550c9874a402a82ed0591a96333c28e90231a994166292851f19a2408c6ad503b862a0c7c651464b8012154e2a18608874f046c1d1c3a50751094638183a70aa609447cb8d55074640ec43f8d310c96416482e464b9aee) (q (ReplayFast.packedGroup 6 0xc03b50eba1b6335c3aa87ed0fa2448c87550819ec60954840915385363402840c08700c203543ab87ef0ef21d543f6873d0a8e124c2f4854501ca071c381907b07c644e40e981d50e32351c0f28115000604642328075184613c40cc805b091205c283dc71921d5117e1f1831b1572035432e87170eae1fbc3bc845f03a941460ff82011a613d8e12a83271fdd095680e8254946b414406a44d986323fb212ac1c70e06136412a851b059627ec8a9907a84ab095426c8d29001228d47b18d30946b095426c8d290226071c043800900c21c0c382820121020b2c8338d3501aa1d5c3f787c922a6348c0378f971a4a2bac0798325146a332a575c70301222bac46251539a6a32a4381916aa103095426c8d291952071c38185330a6e348c8b58d3489b3002426c851b0c124202899cf651a994206381908121f635dc2968529226634e2840c51b0595136626c825518e6071c3818535221a34f48b58cb489b34204165918103fe021c030825521020b2c83380d5038e1c0c382915309263e5c26c918b07c6440c55c518b80de00248b8c7191ad2335c0898d7289b307fc043806101aa1d5c3f787c90f321de40e387051ad643ac7eb811307c6093c26c84db10f6074c16384f50136079417480bb17ed454e0e387031a72454c8b5c64d16ce1a245b451538eae1fbc3bc81ff038e021c3828d7721d60f8c0ea8ab70e2e047c08e86470d79420612a825120ce420469c8533225735a438c8d6aa10346040ff808700c203543ac87eb0f1e03c407281c70e061c14895864d156e0f8c206871919ae4204144512b83fe021c03080d50eae1fbc3bc81c70e061c146bb8d6b21d614c4558911f87c62ae487fc1d50cba1c5c22fc11f023a1af212ac25508be146c639445f88be32a412a80090c12071c043853f0a8614ec6918d351a4a193422c9089230e1ef4814c7ef0f91117e22f851b0a3e148c28e82cb1fad117e12a800908be18226b9c091064a03ca440c09309dd21b6030915288bf07fc12a81c7010e018429f85430a76419c06a87550eae1fb43f787d10f92117c6568cb1197e11648b890fe88bf021c0ff806101aa1d5c3f787c90f321d543f6873d0a8614fc29d80eb038e117c6a5886d2256136a22fc08703fe018406a87570fde1de43aa87ed0e7a071c004870508be0f8c0ea8ab7022a000c08d864d00ea4474625445f810e07fc03080d5205243aa12ac1c7010e0184381825508be2fa44408d311a4608047cb8d250596419c69a80d50eaa1d5c3f687ef0e7a1f24895918697d31c0c290851d200d220622f82550596419c69c808703fe018406a87031f2e1d5c3f787c90ef21d543f6873d03fe071c0438061223e2fa41f181d303aa07940018075033245ac00488811a352fa63818f970eae1fbc3e481c7010e2fa48754881821e35ca389c06101aa1d543f6873d00ee00142194461821e08fa22fc255038e021c030870301ca03c428d88811a62348c1008f970a8234948338d3501aa1d543ab87ed0fde1d243bc87c9230e001c008845f08c207548c587131995462e38187050c8a0b8c5f382e909f202828c3d13b09b6332c27c864517cd45ae89d916a97d31c646b08cd709b6191427c8bf29103095403081c717d2146c04381ff20ce03544408d38a2c71d5c3f787990ef207fc0438fd721d613648b15181997645fe38c8cbe91031c0c7cb87570fde1f2488f91630e3207fc28d80f101ca071c0438880a2c71d5c3f787c90ef207fc28d80df01ca071c0438fd721d6136c1f184f509ee13e40e98d4717ee079402b80b6910322046b0913b19ad447e3aa87ed0e7a44aa6b9c449047934e66aa87191ab12fa60ff851b01e2039404387030e0a14f42a08d4b195a0c7c06a87550eae1fb43f787490ef21e643e4886d09b6001c26c8ccf0c8a0b8c5f482e9014121b618f80df01ca021c27a84f709f234e45f4864500ae333c88f80b884ab071c04380610e06147c12a82cb20ce21b46988ca91a6a080432680d516ce1d543ac86890fda1fac3e887bf0aaa17bc8a9486d84aa0b2c833851f038e021c0e2800900c21b54364870303fe03543ab87590fde1fac3bc87bf22a6043c6b9809309e6009c01880f3064a21b40cb8191035e0ef26b9c7590fd61efc3ab87ef0f92124c28f81c7010e458c8c18d7316b2193426d9171a27613e48b6cc9f0c8a2f5a6b9c51f038e458c3ab87ef0f92021c6bb8d630b3e136c6b984f7097e351a8b1c45922d9454e2498499093a114c22c8acb16b2358a12ac51f038e021c030870304aa34c4654820104a234d4833864d01aa2d9c3aa87590d121fb43f587d10f7e15542f7849ca28f2f9c3228cca84ab147c2498547010e002403081ff04a2419c2a280d50eaa1d643f687eb0e7a1f443df915322c609540cc81a700ea001c01d918318461934601425581d60394381819104aa00c43059146a2c7021c0ff806101aa1d5c3f7877901e203940e381c50e061c14436917b11020b9c2d4824920b630aa8a9c7590fd61efc3ab87ef0ef21d543f687d10e7a07fc06f80e50a3e071c043800900c21c0c24c8453000e0044278807503a213d40cc81e50a9e182c11f425581be03ac36a86c9032a091422483bc84a303c47f741c784a209540e380fd01fe40d480e9142a2a303548348184a25b0cdc35141c784a200240e38608a16b) (ReplayFast.packedGroup 6 0x71c43690db229e19640ff89288cb31c0c69a8d2319961aa47cb86589253021c03080d50eae1fbc3bc87550fda1cf486d825100f6071c0e28b6d0a7e24a25b6c7051ab2333c35483e3157521b622d825100f6071c436853f20a21c0c0e3807b04a2116c4368f9720ce03c4072808700c21c146838d351a4a1aa45b68fe30cb60ba41718cca9a0f071c03d825110da14fc07880e50e061c1454f82e705c609241748ab1230133ae38c8cba9563021c03080d50eb21fac3c781c71fca0a0c1d09118953f021c03080d50eae1fbc3bc87550fda1cf4128807b038e0714494c7410e32231e8768a9e90db320c6ac445b823a094403d8ce319d633f422d8c731561116e08e853f1561094612890c6885303c434f407b823a071c381845b00f61b442148c83118a328c32682558d122d9a03dc255001244dc22d807b21b6453c0e3811d1252095404380610e0603543aa87570fda1fbc3e887c910da34d466586a922a6231c2a8914b1a4921b622d807b21b6453c043806101aa1d5c3f787790eaa1fb43e8873d038e04744948255001221b41f18a9e90db336c35485550e32182c3028cd680f7047422d8255038e021c030906700f603540ff8d351906338a03dd06700121d543ac87ed0fd61cf43df878f10da18245b48c8322f601ac03d4c838d52231203dc00900c232fc8bd807700f600140cc909505052da66718ac799fa2ac638c8cf88f07021c030811d220a03543ab87ef0ef21d543f6873d057a071c004870521c221e40ea81150006046c03a911d1865116e8638255823a071c381825521b60944368892908b607fc8288d35199614ec35486599a4a196c5b6445b838e047412a90db04a21b44494914f010e018438180d50eaa1d5c3ac87ed0fde1fac39e87790f7e1e0c54f83e307ca34d43548b6d0cb21a4c8c1849d0dde116c35e4a9f838e021c030912292531c0c38290e1232233f23c1c7031996330c66d86a916da1c643498cd7211214ec668434599f216a46194255823a071c1288783068a07fc69a88c50d52095467148c58e062db43498b6884ab018465182550c9a25921a2c11d04a2031c08e82510f060d1415e808700c203542498929118a32ec6548cbf0a760f8c8018ac692530af408e8783118a45fc65448c5810e018406a87570fde1de43aa87ed0e7a071c0e2871300ee19340018d3521da07523c1d067213e10a21a2c709023a1c0c07880e50e0a07142a382510f060b8c1738259061a00cc249808700c203543aa87ed0e7a1f441a288c50a8a24a485248c58e0613c427a85090aa21aa48c7478389262a7c66d4345994640b467e824b20b5095600480f10e0a10bc1d080e52106328a08ec1c700121c0c12a806d21b60c9c08e851b068a2ac483b8c831a6a14a43c1811301e61a544624c83a1f6071c004915f0e812ac61a2851b064e124c29287831fb20b2c85b47838f06356a1a2c51b0a3e148c28e91291fad04761a2811d03fe40746839050823b407408e834504aa0c9c86d806d038e002469e907720f645645588c82a0f734a469a81131fb2458c0794ab18e0a2ac2641cc8319b534f669e811f1ec641ec875c7190e8141ee69485331a453d8e08f8d6b0a6635626a3ccd30a66333a08fc5370a82353208ed01d068a095419390db038e021c0048061023a41dc8a780d50eae1fbc3e4811f232e021c030825521b60c9c1a2811d20ee453c06a806d038e0024382907b15630f8c43d871901e6044c6b5411d868a095486d808700c2047422f914f01aa2ac469485351a612ac63ab87ef0f920d1422f825521b6071c04390eb10fe14d429d910d22a6356a22fc5430a6e35a208ec34504aa0c9c86d81c7010e0024030845f229e03543ab87ef0f92047408fcccb1a5234d47ec91531a490476043806101aa1d5c3f78779068a071c381870520f60f8c55c913903aa1c6438b8d47023e04746b586031562197435e445f810e1c0c382853d0a6e356c694845f19a50d160048f63068a407489bc60920a10d1680e8f6304aa002489b8345225245646988fc31a45458e5758d24a2b3436c0e38009228318243a0c7030e0a355466b8d771f2e0f8c3a08d60868b021c0308f6304aa0c9c89b915901aa1d5c3f787c921b6071c381870522c6461c6658d351a463e5c1a28d24a26f3d8c12a90db038e021c0048061226e45048a780d50eae1fbc3e49197199634d48a987831a49465e3ab87ef0f92095486d8009232b182443fc1c7010e35dc66b887f22a635828a0d14104a944de7b1825521b6071c04380610e06458c8a780d50eae1fbc3e49187199634d48a98d25012644da8c3cf6304aa0c9c86d806d038e07140048705021e03cc43d871921d9226e27c889aa2c7095419390771ec740747b1515388b244ea840c705156a17bc5564f63a1023d8c0ff90510a7e348a7b1d08104aa436c7b1914f038e021c03087030e0a03543ab87ef0f92454c6658d231a6a3e5c29f8d251a620d1632d9187068a2ae28a9c25521b63d8c8a7808700c2035484081c70e061c148b1871922a6464e1f191919572462e3498ab6a2a7335c29f8ccea103095484081ff22a5420612a90db1ec6453c0e3808700c2035484087570fde1f248c58d311a6a14ec6928459230d462e12a90db1ec6453c043806101aa1d5c3f787790eaa1fb439e9081038e43ac1f1912383aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18436a86c907420f141de8fed079a06bc3ae8792823b000c03dc0ff01fa33c415a8d0e8007047403d8003018d03460308f928007000c03d87030a3644b203dc003038e1c0c382845f01a243ec252807b07c62ae434a8ff280f7000c06890fb00f61c0c4fd8d351a623e5c296913281a306ac0688335225d0346001851b0012034487c85fb8c1234c2068c1ab1eca17ec38281c708be0f8c43c81ab0006047400487071976034451e8741074a114462381d387b20652068c3e3038e32ec06880d3010e002403086d50d920e841de8fed079a0f443c987e30efe074c08881e5047917ee22f83e30e0a071c00185fb15591d763f1823d0efe07940e941ab88be000c03d80090e0634a40d58d4d1f2e356c29390aa8357000c28d912900f614942958d5b035635a23a0d119222d117e001807b0012117c87d84a51fe614b4294915f0c971c0c80344df87a20ef2252c00321f601ec3818d6b1ad214b429491331f2e356a22fc00308be12946a885270c96335a252c52b20b2442466b445f8a363fda08fccf119860cc455f4003823a000c06380030f0601ec00487030e0a0cdc21784a50622137c85983a1010e32d41db91291882047c22f811b03fa449a26fc783094a0c4400480030e0a0cdc21783a100f6021c03087031fda1e4c3f1875d01aa080422f86a2894b000c19b878300f642fc0048705085e0e84215843100c21c0c6698091110a3fd41738cb505d20924189903880071e0c03d811d038e021c00480610e06231c00190db223603543ab87ef0ef21e643e484a510da21fc3a08d291a6a348c7cb8d2515d6196c89d84df0022004c27a81d10592079417482ed17ce042405d47419a7a446c46380870e061c141f18ab910f607540e988c5001e04640f282c705d20bb41758fd312521c6432d8d430e8121fe43684a500f6231c04380610f06047400190db223603543ab87ef0f921d543f68749038e1c0c43f8d291a6a454c69280931ef214c48458be690ff21b4252807b118e021c0308783023a000c86d911b01aa1d5c3f787c90f321de40e380090e0a0f8c43d81d503a60044007811903ca0b1c17482ed05d6231443f89290e324652494cc2317ee326c02c8ab090ff1c140e383e310f6021c06f85350a6221fc89e8719016a308c02c8c9a918b1c143818ab9231635aa436c07b0006436c669886d095e333a436c86d0006129400490db0c1245da436c00321b601ec6698ccb094a336c463808700c21e0c08e911b01aa1d5c3f787c90a6a1c6443f44a580f6231c04380610f06047400190db223603543ab87ef0f321de43818335094a21b48598d2890db0cd403d81c7010e1c141f1887b03aa074c007811903ca0b1c17482ed05d644bc60d8bef192244a402c80df0169129619a90db0e0642cc669400380f6231c3c181c7010e0184381886d20ce03543aa87570eb21fb43f787eb0e7a1e843bc87990f921e3c4628929000634a46918d351f2e349489d8457094a347a001c1c700f60af469e9067118e021c381870507c62ae40ea800f058e0bb47e980030d231a4465f400380f6231c04381c707c6075400181150e0a21e400480611fda350403983a116da06640c791649253231403d88c7010e0184436906701aa1d543f6873d125234a469184a5226a347a494c8c510da24a465f8c8919d524a6462807b118e021c030886d20ce03543aa87ed0f421e0c0e38a75012224a454f8b6d8e061c14349868d16da2ae254fc783010e018406a87550fda1cf454f8fd694eb231443681c719b63544267912121d524a604880d50eaa1fb43d087030e0a28d421983a10492446417282e90691231603d88c7010e0184436906701aa1d643f5878f0eae1fbc3cc87790eaa1fb439e8783038e24a44628bd307c632a453a8d3497a7071c04387030e0a2ae443d81d503a62adc007811903ca1a4c1638c23231e0ba4176805b17ee2ac608480b4918b21b4833807b118e1e0c0e3808700c21c0c38288c51952332c69a80910c9a2d9c21982490d122a4617282e91fc5231603d886d118e021c030906701aa231465f8c9f152231cc6754a9181e22f4a462c07b10da231c83381c70e062a4412ac64d04aa2312548c1c700f624a4043806101aa1d543f6873d0976463a494c703196a45ac6b548c783fe40d4828486d90da461408e91050f0601ec0e386d50d921c1c3828cb51a52093c0ff83e315620bac64882af077a114488c8a9090db46143c1807b0e061c1465a8cd31a520c7c048833105ce0b8c0ff824905d22ac23c1c11d0f06031c3c1807b023a42fc6784783823a1e0c03d8cf116d214d46394783823a338c0ff807b19e2408c3c18cc280f701ec28f85230a3a2fa43258fd68cb30f8c1d28a3c88b71c0c83f407b823a0944063825100f6071c004845b10da24a486d8659118e1c648a048c784a224a486d914f010e01840e3807b08b619640ff80d50eae1fbc3bc87550fda1cf40e288c6925321b4004913704a2116c0e38929190634d2494c25120ce021c03080d50eaa1fb43d0845b038e1c1449486a915762db62018350925324a4048825120ce021c03080d50eaa1fb439e807b08b63f5c65f8a9f80ee021c03080d50eae1fbc3e48779038e00dc0038003000a00e426d81d115622fdc27a81e505d202f2494c25120ce21b40048609153d21b622d825100f6) (q (ReplayFast.packedGroup 6 0x1c424990b700c2074c8ba8a750112095a038c7030e0a03c417380709543124c85b800318de3194629864d1562103c5504ab18c9a022c0018c5901fa0184219824b21ba313a43fcc3b10fe30522ecc5d90d7927de6588c3d182e21fe1d2819b20151f9e00180090c1204721aec009208245f20e9c4590a4a022c81d8705011e00240f18123022a3f9c03080d50eaa1d5c3ac87ed0fde1fac39e872b0ede1e3c0e9835d09df30ac60187e722890d76382808f0012078c09181151fce0184127801500762fec1d28fec83a71c14047800903c6048c7f38c07185e074c64f4255a20a446c661407b80f601846038783185d074e0cd869a818b000c0a0800900c21c0c3828255018a317c3cb8d35011e078c86b80310246304c0cd81d301120c7432d8d2509e6146c298853b00f634c4102904e83a7031408f83251995031612a80090e121c0c062835d21b60c9c43f81d313f6151c04984ef09e642bc8b3435d818a000c00487030e0a27dc1ae80931f2e13cc631803103c50d764fb825520ce0314004835d10fe18245584ab780c2312c66d8cbf04060e947ff892895630c94001811d14ea1dc4325c7190c951dc6382808f0012078c09181151fce000c0a08061011614a432d8c9f180e30bc0cd83a503061dc43f4875b01aa03dc54fd04117b529d6001811d0e0a023c00481e3024604547f3806119b635dc494808921f61dc43f4875b14ea03521aec00300121c0c3828c6313f601bc048832505c60d7407949f7818a00243048255018a000c0048703153e024c27980311f8e27da54fc2550926419c06280030282002485b88c710fe0c948ba8089220629f6382808f0012078c08a8fe700060474625917b197e0e941d48a7581ee264a43fc70510fd27ee001913e818b0a7c06241d3800605040048c6718de3f6484c40c58006031444a811d01e2039412a814100121c0c382906703a63d8c4fd8fe703c600bc08a812305ce351c32d8a751f2e3f646a64a7580e201ec2998d4a93f7319c2998c62912b03c407280030282002438187050a6a443429d8c671ab6078c32d802f05ce334a0e9c255018a03c400481d31fb244aa0e9c003023a095483380f101ca050400487030e0a074c7f381e3005e045409182e700e203dc8ba89930cb641045f541d38a3603c4072800302821c0c3828c6f18a6319484c808b0c8a0b9c5e7824901ee416a062c29f000603140e9811d04aa419c44a41d381e203940018141001241e47e1853b03a6196c6a5489581fe146c07880e5001201843818705112a3f9c0f1802f022a048c1738071099e3e5c6a88cad1876305404483a503364192038c51b000605040308071011203543ac87eb0ede24a432d8cb1187a0e8c60b492980c2312c61183a3197d01c628d80f101ca018403881c7193e30bc04583a501aa41a45c1489581fe146c07880e50006050403087030e0a318c6378f9721323194868864505c6022c6278bcf05d2035401e84f9200a02823ddcc3d182e1a66044803b0336413a062c2550f760a7c051c70501e21c0c072800903c600bc1738123022a3f9c0018141014614ec06286918406312c61e85458cb630ba062d10101fe146c001814100c20314462808901aa1d643f5876f0d2201843268c4b18460e8e1d28b54818b03fc28d80f101ca01840628d631962071c61e8699182d028e7f384930e0a03c438180e50012078c01782e72202048c08a80312032079407f85470a36000c0a08061023a151427884f5112a0e8c8bb808901aa1d543f687490fa215442a7860b21020b1405189290d0e264e8208bf6925317bc5a048958006047488080611aee335c65d8c47183e1a66044824f074a066c34c43a3a20203fc001814100c22254462808901aa1d543ac87ed0fd61f443df854f231a17ac62583a3197d231666d864d193d225688080ff00c229f404488c48f770a7c0018c6f064603fc28d814118a619343dd90990a7622523ddc00300c219143dd8bce918f000c4fb48c581aa1d543ac87ed0fd61f443df917891871c24047808d01262f3c28a889b18c922fe2d49144910b0c7c64f487f811e078c0118879821e03ca436c5a9228a306a3c1c03b22911d76812873c894b14dc165411f80060024381870518be332c047811e84ab0cac7f741d380060024381870518c6047c66741c780060024381870518ca334408fd08703c504761018207188e3f9c63640c580c2022c39d90888007002400180f501fa03fc062811d22fa33c404680c7066e14dc80a8992823b4074062c00301fe03f406281d3053e047c00481c7000603f407b80ff018a047407a870304aa2f9c69a808d1ef2349432d88c308be14cc079835908722b7222fcca91a6a1c0c691864d16cd09560e3811f07c60314382870315722adc3498d2c823f000c07e80ff018a047c0e9d14316d1047e00180f7228e0a7c00180f722da03fc87480c5209600240e3811f03a634e4037917083a7193445f9170823f071c00180fd01ee03fc062811d0e0614cc12a8d38823b1c0c3828cf11a5235ac8c990ba818b047429b82cb000603f400480f522fa023438281c701fe047c67183e310f203cc19a8ca30e0e03143a08a3d08a2074c87b41aba0661ef2062c009023a14dc165800301fe03f408f8ce307c61c140e380f522fa023443c80f3066a328c06180c5010e) (ReplayFast.packedGroup 6 0xdc001800900c21c0c3828c5318b2071c0488ff5065e0b9c174842b085e09247e541c7806e1c0c4fd83370d3d047e2a182ca80f700dc03d811f04ae074c368411f80f601cc038c03700e2031a03dc03700f6047c80e835c80f700dc03d80090e0a0ccc21783b721b6071c12890192022079412b9041067a415c06580030282302c6618bdf0076066c16090c4867b30cc1888c2e84a300dc0018c55062226da0e3c03700f600243828333085601b40308251011e40640f19011022a08bc079851b067a0354044808b038d0cf601b80090e0a0ccc21783ad074201843ac87eb0ede0cf48678182867b00dc0048705066610bc1d680030681095e80e803684a300dc03d80090e0a0ccc21783ad0006317203dc0370daa1b2403d811f1fce0d7481f90f5087a0f0208fc0fd006e000c4db407b806e01ec187811f1fce0d2a08fc705006e0024187842b0006314c189837318b1031601b8fe7066e0d2a03dc03700f6432c7f3834b006d01ee039800318b23194629807b0a4e14744498c6c80f7000c632808b006e0024030870501aa344c3ac89fb18aa1fac19b878f212e10ba039c0370006002436a86c90e0a0ca4215842f087a0cf41e040378006002403087030e0a031401b8c5f19c61e5c0478fe703c60d740178031022a048c0398d251f2e13cc2788d2301e2146c29e85310a7613d408f82e7229e34d46988089040a0d1406a4073800600dc3cb8c5f0e0a023c00481e30246304c0cd80c506ba435c0a0808b00e632a486d8ccb04aa196c69a807b220e081469880a38a8644a203dc51b225101ce0458003006e1e5c62f8705011e00240f181231826066c80c81e5018a0d7486b869b0e7e1fbc3a58073040a34c481a904117ce13e404f4073818a00dc67180030f2e317c382808f0012078c0918c1303360d7434d873d0fda1d54189808b00c2035428d85270bf500de0628003001200dc03d806d21b609540e980a30e063e5c04984cf0006002438280731fae318c0f1803109e614ec32540738e06024c00480610e0a094403981e306ba00c408a812309e613c428d85310a7613d45638257068a03540448085153d0d1603087550eb21fb43f587d10ede0bec620886d1ad10bee354855084af018466d8c4b0d32308a039c0030012018462c8c2520a631bc07e852d01aa1d643f587bf00e62b2c22984990b5218246364251800600240308fe718b2414c63780fd0a5a03543aa87ed0e7a01cc565803108ca318401f917283a714f4894407b806e000c004807b0147409c08e407b818a40ec38180371f2e024c267800300121c1403d845b18c632b407e8fe703c6048c43f407b818a00dc038870301260024382807b03c600c427980a30a6214ec895407ba07601c4267800300c231bc62c8c53212614b407e871312ca002c14240738a76231a038c7030a7a1a7201bc0030282094401b90db13f63f9c3488251006e436c4fd8705011e00240f18123018a0d747f3910100c201c461e8c1719a200ec0cd80891082035428d90fb0c123582038c251006e436c4fd8705011e00240f18123018a0d747f3910100c2022c03880d50a36149c2948fea80e3000c0a090db04ae01843aa87ed0e7a01c432d8783180d01c63aa87ed0e7a01843c18c22806f01c412880c50006002483380371fce01cc101811d1f8630ea039c0c504a201c483380370e0a023c00481e302460d747f389f704a2419c0628071006e3f9c36a86c9078a01cc03d85270a5214747f98d6a80f70dd40458705011e00240f18123022a0d747f3806101aa1d543ac87ed0fd61cf43b7892900f6074c86a8c2b2292300a0e9c08b00c203543ac87eb0f1e1d543f687a10e920ba40018141069a3f94343911908660a1c26a800504960e940508c2705f62f3203dc0611866302c1d18ca280e71c14047800903c6048c08a8fe70ee22ada01bc003001231bc4fd8c5918ca318c629808b0a5200dc7e1811c806f03f4048800302820184381870501aa1d543ac87ed0fd61cf43d0878f006e30941d28a3505061a1c1248a90806f03f4048800300121c0c3828037005e048417282e717fa0ba406e869b069a0d240cc81a10d5210c463488df18cd00de03780910006018403d910b00e6313c01b803f04b200d42318c6080f70024037911c80e309440628003028201c486d89fb1fce0d7434889fb0e0a023c00481e302463f9c8808493216e01840e9807b0f76334203dc0090c124404030808b01aa1d543f6873d000605047f38705011e00240f181232032079429a889500f61e2c32d899283a727ec382808f0012078c09181151fce124c85b8003028201840e9808b01aa1d643f5876f04ae0d1432d917b228a308a1a2c061180e22fc66b42578a8a312a0e9c06119a230f460b8d610112066c2d4915080e30944062800320ce2a84038811d0fce028c44a4071818a09448338aa10e0a023c00481e3024604540178fe706ba01c4304825120ce0314550808f1fce0d74382800903c600bc08a812300e2124c85b8061116e03543ac87eb0ede13bc12880c520ce2a847f388b70e0a023c00481e3022a0d7424990b703a6095c1ba82e9068922de249808b1ac630f46b08b590b5222da1a2c06114fa3f947f1864d13ce0ffc51a425799da43dc619834501160ea20e9caa1011e3f9c1ae87050012078c01781150246))) (q (ReplayFast.packedGroup 6 0x1cc1a2834b09923d94038903b03fe021c0018b9f03a63da45e28065049e0b2c03d81af0fde1e343d5835d212e1d021aec06b07c607fc04380030862444c1d0818f022a07543be87e90f3a0b1c17582af17350d2e1f181111eca000c38487050da62e9c67c85dd059621ec156830718f626c41778bdf009a02e47ed84bd098e3eec6058ce719ea16045534345800613245d141138eb60352039c0710e1201cc0898c9f07c60d1412b8307055a329a1a2cca3193e32d43848705061214545eb84f905da26ba089c07100e6154c08943418a3a1cb212bc04d011a042c38480b909861442089c065207607fc089825707c6093c1a28d690a3a0d021a2c113009a023408587070e12177416582ad060e02e428884c10c4e42021a0c10b010e33e408080d50eae1fbc3bc8799058e0ba46b38fdb03ca307c19ec119039d095e66b85dd05720b2a089c7090e0a0c2428a811307c60cf412b8cf11ad20bb42ee89b0867b1c24184870517be2fcc2ee89b10e6a0ab4165c6d50d921c1c1de84510e81095e38284f9135e2a7417685dd19f1044e38483090daa1b243828cc317b6335c66985dd09f226f454e8735081a0ab41de8a5880e740ec0ff808700062e7c5df8ba3174e0194080851d07c6093c06a87570fde1de43cc82c705d20bb41758b8d1736023402a8fdb020a2e4405a811903ca073a038c07300e2083c08982b704a1044e83a8070821b1c0c3828a43147a135451b4073800600da038d0d9000600dc04380730e0a01c43818091064a0b9c01282e305d2191486881ff04ae044c15b8003021a2eea089c1130a6603ca086c003179214a45cf806502190b062b68f5a84af1c14038870301220c94173802521a2191417182e900e6021c0ff82b7216e42440018bbb021a094408982538a6a03ca128c0031792047e38c8bc480e71c14038870301220c94173864500061b543648709094a145408f85430a8201cc6368c6318be31945cb8c5318ce2f3c12884f9078a30941d285a914ad01ce038811f0a82150c3848645094a1454382870301220c9417382bd000601cc5d78d251a52451c6988d2304a213e42ee8c390b522bfa08fc703064a1a8a039c08700e61294381807101220c9438282e305d20b9c32290d1057a424408f905d04a6094412b8cb1187a352c6ad8beb1ac20c7c1d2811b0b5203ec1d44257823e1b2436a83c52122021c32284a50e0a1c0c048832505ce092417182e921a2095c08d82c10bba0d6c3a042c19ad2355464b8bf308b2010c27c80fb014200548ab874c84af1c2428a870522ba31045e684f9153a103452c4253800604345dd4251805e009436a86c905660ef40cb410d80062e7c5df8b9b171a0c7c02184f901f6031687280a080e31c0c382807100e644fc0ff90511a4a32a46658d351f86196c691845f0c9a072c562407380e6317c08f811c80e7047c8284071800601c4039913f018a094401b810d1ac61c647e18d60821b1b54364810c84a3000c01b86c900e6031489f86d500e20f1438283e304a232c461e8d6316b20e945204251818a01cc89f86d50d9201c4086c3c507c60adc00187030e0a2e7c5ca916f17910316039913f0daa1b2403883c51996334464f8c2f19b60e940628fc32261031666d87030e0a333c4628a4114ee2a1c1f085df0e2a094a039c6d50d9201c41e280030e120cac25280730282317c6328b9718a631546128c6700d204341d282510a8203cc04680c5118509466298c25074a050432e8705023e318c63685a9147629b438b83df0bb101ce038807304a201bc24985411f86129419586d50d920f1438481d3021a03cc046851504ae34948aa8d2911362f9a12bc7030e0a0f8c42e887b110e21dc8ae84d5074a32c2128c6d50d920f1408f81d304a20acc6804251823e129438283e304a2457412b8cb11a9635841d285a9147509463828741147a2ab41288449047224940bf8c3684af1c24381870522ba177465d8d55074a290c51d84d50b4a28dc6b784c10a2109463828a3d210232ec1d28c4683a71b5436483c500061c145cf8b95175e3da432c4073894a0cac36a86c9078a000c38487031746332c6688c9f185e01a408683a500e61504079808d10e221a4062c51509aa217a039cc2f023e333c66b85a90bba29b2038c07300e244fc15b80030e061c145cf8baf17762f241f1865b15723da47e18995176d01c6165800300e209445cb40718a86000c062807104a22f12062c00304a22eea038c07300e2414c06287ef0f7a1e340e98251835a01ac36a86c9032a0acc1de41d38bba150484885430a36129403580030e0e1c145cf8baf176e0f8c22c81d3156a189c0d890970329074e2f78498818b17742a085430a36039408784a50e0e1f2403d81ad018a34a4691845909b613d427c84f717ce347c02680b909820d6c3138244818b1de42ee87030e0a447a03dc7990ef217740018b9f175e093c1f190ff059901ce0018ba30566331a038c07106360c646544071910a332a01bc2b7175d0026163800f049e075465885dd1975000e01b901d00e200dc82b8003006e095c368800900e6023c199806d20321c14215842f045e03cc2a183b700f630cc1028cf880e700dc00180090e0a0ccc21783b721b601ec82f80a313f5000e0398071000601cc01b80c5018d071e3f48766800701cc03d80c3019e) (q (ReplayFast.packedGroup 6 0x18c0c4418580c606120c3c063030d060e031818289b7022c26d409f810a027a166c0890599138604584e08d331fac34c47358fd61f6a399c7eb0f0d1cbe3f587648e5b1fb4892467b8fda19ea395c7ed0f8d1ca63d887e48e4f1ec43ef47178f621f5a38ac7b10f711c4e3f187888da31fa43ee46918fde1a42364c7ef0f691a7e3f78784802b1cdc00a469b8e66005234cc72f00291a4639580148cf71c9c00a441587c607fc18d841489b3019426c46798236018c81e467781223e7a33ac0911f4513ae04984ea817b023405e40b9811a02e21cec6e1073913b604984ec8ce71c0c33a429180da0a42173c09105cd0b7e04882de85c3024417042e381220b8a32ec0911eb10b9604882e487ef1c141fb45938dbe164a32cc7030cf1063e035818e832f01ac0cb40b7811a02da05ac08d016902ee04680ba832301ac0c845998dbe16622cac6df0b29164636f85908b2f1b7c2cb464b8e0619da322c7030cf517ee381867287371b841cd439f8dc20e7a1ccc6e107310fe638283f887eb1c141fa4131811e04c20eec08f03b9076e04781da83c3023c0f0411d83fe04722fcc0030e5117de3708f888bbf01b47a145d980062f222a9c003178915160018bbe89e7000c5db44f180062e9a277c003173d135e0018b94894b000c5cb44a380062eba22fc33720e5116e43782c887bf1bd435e43a380d6082c0d7818e86eb082c03581a720190dce31a803486bb04840c9c06b03250d2e1e9827a868b082c0cac06b03290a8611f82a104790d06035820b035a063a19ec681060d0b2e837879885431c8c7ab429d841e185c11f42978c2e0902142c06f09450956107860883c7185c7bf41bf8cfe0c220a0c7e30f5d043618f806503fe444c7f6878f0fd61eb206ac7b10f9d00de3f687768013078c685800903c63402004c009041240640f890410116071436a86c91fce078c1df81410e0e00dc22880d50e82135c26a810d21b6095461b8063040606fc14b873518fe303c5f1804701f203120dfc03703c6337a086c009038a1b543648fe703c60efc0a08707006e114406a820920821c2408681bf0a2a12f428b41e3806e00247f3800303c62eec6928ced187a0a84156903b00c632c464683a504960a0c3c987e30ea20824820901917d60794128c08501f20bc4021809c83c70ae40018baf01ab022c104901903e207948208fe700062e9c5ca8ae9171a2e4418a8063040601040f1809d0e961fbc3ab834101aa2efc2938f651789078e00182e905da0dd45d14037800600dc14d829d1755028e0188490806f00247f380030daa1b241e28037011e1c1410481e3005e094482081c502823f9c05182b703a5028e22482b30145094638187051fbd06fe0df8740821b043461b41d380062eaa051c74100061c245cf8bbb172a2e8c1d284d50cb6028c5e484a50a2906fe26a80a2821b0e9465340a3821a291a004c0030012028c5cb82a118b9047e1b486bc8147002400181bf00120a9416583e303a6002486d8003023e028c1288295175509460018ba70e121c145cd83070509028e00180a31ed1047e0018ba717762f2408f8f6504a10b2e00490db2091074e004829d03a50b1e10580f284fb00cc24841d380060a6c5d541bf975e0a846804071831604ca004c00918ba000c15c8b968013002403840738de21af2038c0030bf100260438071000607fc81d800900e6083c7b281bf177632c46768d631ab6019429181010d5203543aa87ed0f421f440e982c70216445412241d398ee33b20dfc00900e201cc7b2903b03fe021c36a86c903a60d2c294833d037e0ef4165834504fa329c68784d500ca040435483410eaa1fb482a4345868a1c1454c840d14a50d163548d0e837f01c40048073041e3d940e9834b067a14a481d81ff010e000c382834506ba2e7c85c8cb5021606fc35482450c1615543eb87b10ebe0d04201888886bb021c0ff807120760024039834b067a0ae403285291eca411406a87590fd61efc00180650a52083c7e1908f176d0cf619e8cde821b100c086434b8696346a0e9c7071eca40ec0ff8087086211440e98529067a0d1615c8003173e41145df806501aa1aa47f042578bbe1af2128c0030e061c145d18bbf07c6196c4d941d388623d941078003179233f465f8d6b02160ab428e810119360d1412b8bf705d20bac6b38cdb0466074c3024073800601cc128800900e2000c1ae8719178a0ae468b411f8006047a1aed03b03fe021c00186d50d922f2465f8d7700d201942ee82cb0e8206fc15683a1078a326c1058f830496079414187930fc61dfc0e8811503210946383807104a211421a5c00305722f221a2cc9b01f20bc412b433d80060ae45d3425180120ae4128428585d626c212bccbf00ca3f920e9c06501221c0c38280f1221a0b8c1748fdc80f70194142407397760ae4685400980120cc47f74009a0ea01c481d81ff010e000c3848073177632c46688065049e0f8c03d80091eca095c18382ad1a1500260018bbb07c632c40328ced207607fc0438d6100121fbc3ab81d30992356a163c1bf1a15074e080852101a900260018bbb0216021c3bc879900120ba46b38fdb03ca0cf460b407b99a233b40018bbb0e121c141848beb05da03e44d882c70f321fbc3ab80d50bee35847b28d5b0a2a147c4d78d4b09fa12ac69d407380e2) (ReplayFast.packedGroup 6 0xba40468091005620a442387ff027a370c71f82f1069638c2414c029003205bc0468091011e20a40e48c7b1012370c1788c5e9013202409e885298bf317c7218e31074a0a5471d48299bda397c7508ea5074a0bc474e82951d290fb6410836f10520fb4629c2e9003200ac415cc7304f6314a414c7f7105216f40bf882b07c631fa415c0d70126024473a8e73053a39dc2ee882a98ff207c174808d00320244015827b105a09a46378eb089a709a43c844d189a2134c80f4c7b811a02446fe81e71c7d31de17782eb1c0d31ce046808f05de0bac6f74c6f9bea0bb475a4c6d81c60384049842f001131a62df8a9e900b20144318f5d114d319e7588e63074a3aaa632c5c11849318e046808f18c304d40fc4c5f98be10fc713484f98c2213c3fe81491009213e09f813d109d31863fb881f028a209a62fce2307c6387262cc5690b6e1612623c88f188e316441881c9119931760a4838e8b571bdc0bf85b70b55316643a836f011a023c1e9885b03f2315609a838e989f13543324c4787a6216c6278c47108a1124629826911ad314e0468091011e37ac74a82ed1d2d313e1e9885b1897098c3c84c47811a024422483049883103443a4c3786de30da61ec62d0c7d30ee13a830a98731b843884c3783920fa2619c5ed0bc530be01c807521861cda615c02901c2065a613c5bf1e9930962b58584830740240c14c2380ae02e21f3c2c507cd097612e825f0db9307e36e825f07f5306e032824b0cf5149e04585270e59305e18f820721593056125826c98270f54605c161073d301e08382f90171300e0878bfd841a03ca5fdc10f17ef083c0794bf384b20b7a5f7c56b0bc52fae316864097d30d0c21a4be79ba6067c6dd4be3822204146e84bdf80722f6e27c809e952f0bb454b4bd780b205d254bc09d152e3fc20e7c1fd0236073a5e9d0c301391ee602487b8979f024419780f2979b19f43394bc981fa01d25e2c5810b8d2efe2c08075216205325ddc6910e7d2ede0319150975f09341778ff085970c441a482cb1fe12eae188824d05d60b221a8c6a906a12e9e1088129032d2e8e10983f1065e1092281c09b0a052e7e3308b9b87fa0af41fa4b978d621c6a5cac301020e02e25c8c2c50d123bca5c6c41706fe0fd25c1c40d1f512db62b485b30b092da631586bc96cf18ac31f4b5982ba0e6a5aac275073105e60b283d5073505ce0bc801b02e52d06344871c95ff12242cc4aeb865e10b2574c1090ac92b762b48586958f09a417a4ac58bda184255fc37907f52ae61bc839c956f16fc37d4ab58dca3f3a558c7230c4d2ab616b83fa954f16d42c246638d12198a2f2c5ed0bc92a8637286fa8fa71b243e94a9f8b0a1acc37d4a9d82d2165a54cc231044203ca548c16b073907b60a481ec950f16d437d4a7d85ae19ca53bc6e90df529d636f871094b30b5c1fa4a5784b20b82529c3d30bed291e37186fa94870d6c2284a3d8c5a199251dc56b0bcd1d8e19783f10ec528de03287c321523fec856800b00f528d604585290e5927ee046915a93ef015c05b48d9910223644f549e7a17a1ef24dec49b136f1d7403b4253841e044412949b380c616a43a88f8d031126c601f849b0eba01d24d7c04d016d0d060948340932b1a0428b499384060e940c1478381fa0c64127878283b7048c10481f103b5259639e80769253021c032831f03fe3ff2492c86d1f05237e10b8190918f00f403b43738c6e0dca462c0310509230e2248fdb03ee014c18082ff0fce1b7c45b48bf86520d8a236c46f08da1b7218dc0890636408245bc44f0e2121be0fb886e8a1b0c04286489b86ee0e6244ac06b042e03ca449c61b0489222601c84fd00ea2216861809e90ff06bc11e487b8cfa196243bc43d084921be0d3823c90db0d6c80942c780d60b1a420c31d21591fbe1f1831b006e35743f6800f05991fb61f181ff039d1fae215842d06fe0fea3f4c41b01e51f7e10d87de8fcf05c40bc812507311f9622a849888bf085c035845e8773150c3da43b587720ed436e47e38a7e0a123efc3371f011f7627e809e8fb706bc0ca47d7830a3e2c34d47cf86d20f9a181c3030e211f262d481888f8f1cb482a47bf805e09ea3ddc15704e600d23dcc58102991ed619b86a48f63118c14247af849e40dc6ae8283059a0e843d6c3dd08491e0e17680390f051eae39880768ee303f43b8479d8dc20f6a3ccc43104891e5e22a849a8a1b143405c47938cfe0c1a3c7c67d0e211e2e01781908f130ff421b478787ba10c421247858e62443a3c1c2c9231201d23bfc08905d6093422d477d822208fa234d18900ed119e23484670db91de602a83030a1e02e23bbc2010e591dc635485230aa11dbe19b842c8ecf0d9c1c6475b81f2010c178875a8ecb04840c843c397660a0a1ddc3bb0d9e0f0a3afd09b0935116e188845a8eb7021483840c5810a0312219c065086515d60328a348ae715cc2ba475980b63df2068c31301a11d5e03389648eab03fc2a743a7863e0e9a3a8c52721091d2e04290c48e831c147cd4737810a45a2001c0031ed101de030807680f3018403c407580c201d20e7c087039d0a0e03282828143021405042c981120b220e8c08703a1075604381d48937019c24d409d810a027226ec08b09b912660338498893f019c24f449d80ce1272144c06505110a1e03282868313)))) (q (q (ReplayFast.packedGroup 6 0x1da678c6db078133b61bc83f699d714f419886710d411d5e4de875690bb093c42e4ce788f62faa671cb7f16ca2c345a98cdf8bea0b0217bc3fb05ee1d0266dcb3708f62c3a3a5c0390e9526be125831f0505040e08189ae99af0fec217467784b619da437c20b020a21ba302c53b0c092f2633e863509ce17ea34ec03b179110a6214869c99a70b5c1834cd18d1a1c72667c05701691f4e27e804501f6147c22a87d30fca1ef485486c90faa11f42e0854e8fa713f402280fb0b6e16ec23e87d30a9d332e2db85bb0b7a2cb239dc08700ce167c100873b0fc9229666588a50b722282665c5bf0b6a22c2663c3670d7925be326896e998707cc05b4cbf8f1a0a0a30ac6150c0132ee1d08ba295971014432475b840a16a40c2473385e2092c189875b159610c43a6873317663054141838907420f6a565c2f1013922b6157839c89af0d0c21d40278406325a001c5e901d6039c0358069004e008c26b8acb1f8e16a400188ac81430bc405047298bfa1ca43ba4cb5874215d2658c24b050519463468650995b1a34654c4051f91187e30f87109947093c2194c9f84d20e4a3d1c69f0f45326e7a88816992f0c7c8644c918072413a646c701102d3226372871a99071a040598518952f092c54b4c7f9086216413488d498f709a43214c7781ce03640cc8244937b004c00289bc98e719346c74c6f8e7a409424c49e793ce027a636c1450b110a06885873d05021cb24d8c4551361319e03780691b7219346d84c63a2220d3262fc06d00d601a462f8d870342388262fc06d00d2067c0ce8d8298a71b2423e4c478dda3106346871a903b10147d447f5903a1fd2615c06d00d60ddc1e04c278de62da25c8c7430f8212640038074952f0c4c21947578eae01ea543c6d70db60982507c37f07ed06d610881b503212606125896f864201ea486c54f0f571eac3ea48ef81de037c0d8824491b30ccc7ea46a781be037435348af8a1221d623284ea90e30c5c07c90ac90d717740ea486986222a5a0c4c1fd02360622433c063040a1f32431c4730db9217e0d3819090bb0c64144484d825a065a412c8d90a290f160c883c48ff71fec41288ef028a2602412c13d029224fa3fdc90d12de04fc50747f58fea200c0a487fa903b213440e81451049213609f813d1099214e035907c908f07242f14839813607ba41bc7050e2120d6316863c87970f2c7d7482d8c7e207e35886fc901308345e747f987ce1adc32f47f78c5618f23f8c70d09ca1452351c6891ff113461be815b07390f9e2f685e086df1a0405983088147006c05142c3880a10da15fc33b0d5907367658ed70cb63b7a04cc083011a02441ad82750609025e13a839e8107020c429888e8107020c11987f90fee0d2c07280e301c202444228831012e23a4405842f0d4620244724097811a023c44f809b105a2332041c7f706961fe41b7881f07ce227c46688450fe2024c046808300320244015808f11ae20d441881f902d6216c13d82691d3237cc75c8eaf0396073404c8097057e0b0c2684835913e0234047809b105b07246f843e7812602341f388e50cfa122428b43e7908a31041f3481f8fee21143fc836f1156207c41688351042239241ac093012219f432c86290d7a1bd446e482d8ad62332410c36f081a0f9a40fc0e501ae15941a587f711a623a444f88ab005a00642a488d7092211ec78b47ff8ffe379427b8de08fff13e427d8e8c8ff321d43fbc34b18da1fe43fb87ff10922084435881f10c6219c413c6e9150d207e39186df10d207240468091011e3a8c6f882c5013621c43c7885e9017024c046867d18bd20262068b90900b11ec31e47ff8ffe08ac11988a71016170c7a6886a8fff08cc046808f03f204d40b581df10ad1fde41a87ff100a1fdc11587f9106a30ac1a587ff100a1fdc41684d3103e05947a685b10102070a3fec4d51e811fde3fe8f5d0fed1ff6046808f03f204d40b58f5d03be1ff2402c7ff1012182c1158c27100920263ff8c27104d1ffe410880910c620dc11587fe906f023404781f9026a31944344809811a023c0fc816b101120d641a886903924184433483586de10341f481c91e9a16e4457481b8d4a1912400c6850e391fe641a834b1856200441c808f0ff220dc40d81c918c6398241bc2331eba20f2400c6eb0df6200411c883c900316e441b434b9856311c1a5885d108e200441a4833828a0e3a400c36f011a023c400823303f220f409a8c52900320e41e9883307b21fe4047881b100204f40e48e1d18c705fc41b4c5f8aba1452629cf5d071e1fe41ea8832908f0d6c0468091108e0c1243ec5cf0b21211e13183d30dfa1bac3c8884690bb311c429c85d10931bac37e482b86ce20a2411c367071d2006014801907b20f4c0b743ed811a023c0fc434b988e0d2c42e83d907a62004424836707da208c414c13d071d0fb640082331eba21f21a5cc2b07a60d2c1f68809908e318c0ef43ed87a6112421f83ed011a02444048829054620ac1788ddb074a37e2415ce71074a3b22414c08d01223bac1788dfe90130f4c224843f07da024440482a318cd20261748019005609ea1f6c2e9011a00640158c5307c631dc13d8c6e86970f4c1ec82e9188e30ac00c802b089210fc1f6834b105600a400c816f011a07241f188091b920bb4723434b887e1124014801902de) (q (ReplayFast.packedGroup 6 0x71438f91338d66178a7fbc5bb0c1d2e5e2f68b970bda1c84619866107fa3fda898c145072544be23b8640a2571a248914c6184d23182894c5ed0bde252260fc705183e40ea893c269224b0e3435c863ea24718b4330512189124242751c5571d45447e0a28822a23b11b4142511b915a0e6a88cc12d0325445e0888245222b03bc2b2511387ae2d621eac3d516b1443629d8880a21314c444051079fd21ef2862c37921ae00d486280e9085a348a882c05703f13e962b685eb1f49440e3448e74a2030fdc1068aeb87f62bac1fb50ff8d0e41d287dc3fd1aa943e634686aca1ef29fc87ac6f121db1a2438d50eb8a92184a874c53b09d9422e2a4908aa1cb170c7ff4d478b6a2c02280c5b915e913fe26a84ff0a0218341778d470bc143860fc81050171299637586e714c933463788cd0a1bb0eb486e4021811e008485c50dd80da19dc86cd09f07e90b66012826105b203ca862d0c5215d435e047802b2075435608880a8a1a33f4c20b81d710af06441dd485590ae215485750cf82be08a461181f8943328942dc8a18a19716c42cc815f121628ac51085bb1225431e2f785ed1431280e5118a1b1406337c51450c581d20b82485d0bf121616f450d50bf8b8a16e448450bb9cc2426a85cc3f707f2024484f50b7811e02441fc50b392b616ec5a250b181ae038412250afa13e00d4855c1d9207542964ec906113a5427e1c283870069426684c86faa13707e408282449eb33d6428b50998dd21bac537509789aa40b25cfc4d50ff118c63188693173e3f2284ac5ef19f1424e2a486aa9fef0af47fb509182be174c2cc4e079c0e178a83fc5670d7641fa847c5f519f1422e34486aa8cc7135433182bd07ea0ff483e50898ace1642843c68d0d5542167a88b0aa1073d4459650819ea22dc2816c5ed0bca0f9c0e286b70d66199438f82bd205941fe62a8596a0fb1a2432f86b10e3941ee314863e98c30e4417a809518c141e62f7860ea0ef0ff4507507586861ab2838ce310e0141be1a190698a921aba833c26916cd417e17883929fe71bb43468ff29ed315b47b4505d8dd21bf282dc1f103b9416602980b4a0ab17b438f50539fae2a2a80ec269203937c64dc8df11359412e53d90499fae2762822c053020e02d2820c5f50bda2d3281fc67707e940f6057848f0a3140ee1fd83f7065e0b8281cc6bb07cd40d635d901ca05b0ff41fc50278db20fd280ec391203a1902811c13d03d1408623b8beaa03b11dc09a8596a0330dfc21083f4a02b098c61e50118b722c72806c56d1385402621683f4a00f15b459049ab9e9a09a44d550058ad615a45a24cc78c5a331c4d450038dda1c6a7ffc145153d3ff623d85869fef07141fc4ff5820a02d27f9c5ef0e353a5e74b8b269fdf03b411e4fed94fe3f5c4f04feb9456437c5104fe784d235427f1c3fd07e93f862da8a1a9fbf09a41c64fdd80aa02f27ecc269187901ce1b380729faf09a43b34fd584d2327c380858117d5218e23888629fa70dfc20b83f69f9f026c17a4fcb80aa02da7e3c33b060d3f0e23d8fbd829234d27d9c3fd1f653e8e131838c9a6b34d42c34e8d9d1a2dca7cfc5b31f253e6e2b4858388f6160a7c9c5ef0c213e361b38f898ada1af27c0c3f5042607727bec0b106113de606f89ea96872d842dc8b429ed317d42f04f638dde17d438f4f5993d614c428c4f4381be03bc1214eeb81de10b2764c3cd07753ae6017803105ce03c44f54eb5826a077a758c1c511053abe018801f02e93aae0178fc49d4b16d42df8b469d47157c0794ea18a8e1aba74ec3fd0e3d3a6619d843a9d2f16e458c4e95857a28f2746c5b316a539d637884050e3939ce10e80f29cc308341fb4e478bea2e0a721cf51159938fe0a481de9c770d947034e318b6a2d22713c68d1f79388e1df8e21842204a40ee4e1d8bd618424f9cf4d13e5381e0e283f687bf0d9c1ef4b3396662ce26ffc423077d2cce3468b329bfb05fc7434b358d121a4c59a4df98bda17bc58a481d8bea20726f9cb770bda2dba6f8c5ed103937be2b583e69bd717b47d447c782021f1a619c56b1865379610481dc954f15a45534de186be0c326d8c6e90dfd360e3448c889aef0d6c1864d6f8aba14626b5cf5116b535a602e85189acf122c28c4d638292208a6b0d0df16b5356e35c838e9ab3266c0a48b3c9aab1a347e44d5182920e4a6a6c5bf1541352e3c88acc9a8f1adc3324d43829207a212dc25b065a0b9a6a0c5b9127134f610482429a77100c84e4d39841203ca69ac6bb071d34c62df85b31441243607f890c8f7709e43dd431b83fe0c6a22dc08908b51cee295873a8ca31bb43284b9181fe2e42434c0f910d121c6042887086a304041a84c1780ca305a4d9c205136534b62a088c481a303f40684cd38cfe334a050c04301411fe634487f890d708044354c15807a30523eec0fb0fb9300e1948c028b5715a42d5488981f622223a8c0670ea1181610a86049a5308540ee485f8416217a46cc21711b106d609481b49a4b0cd4148473784361dba286c1090a1913ce07b87368007039c034806f09e603ac00186090aa5348e1bc83f4879705741e5465d865a197268fc05504f5344e00e801f05c203c427647578c9a1d5a687c543066203ca685c2691059341e09a83929a03173c3134cfd86fe0ef267cc6ef0e3533d607b809f2186) (ReplayFast.packedGroup 6 0xde4513838f026a3a942c98b268be3095c1f38b5f137e2d1a27fc25707ce2dcc53b8b4687cf095c1f38b7f09fe16e45a744ff87ce095c5a7825707ce29dc5bf43e787ce095c6d88b3f0bda360c5a843e784ae0f9c1bf8a8516ca17b487a8b8087cf095c5b285ed172e2d4a12bc5f106ca0de41f3825714523f7c4ee425787ce17c41c383850db6095c37f85b10b2616440b48477102213fc41d883d134d204612b85f10db61bfc2d8859302d216441f38379070a121442a46ff8dfe0f9c2f8837f21311bfe1f385f106f228ac36d825713c20d9437f42579022242c12b83e70be20dfc4ce89c513522754375856b198d267689f8f9a9023095c31683e70be20dfc1bc836513e22834375908d14450f9e2f88387070a1b6c1f389a1133a16c42c9859102be05a44d585c5090a203c408909e9357239447189a7890a00d24cec5f107ce26744d3837f06ca26ac1c649a7933a0f9c4f689a10be21b6c7ae499d87ce17c41bc899d146126861f385f106fe0de412b890b0b7e284c5338fd7138d26761bf89f289ff09a45f543e7939e0f9c31685f106fe0d9436d84ff14da40744d385b10b72171450f44ff87ce17c41bf837909fe26842dc899c89ff273c1f385f106f2286427f8aa0939f273c1f385f106fe3f6480a89a6939f0f9c2f8837916862a8237fc62d20390f9e1f3862d0be20dfc37f89ad13a61bdc7c689d88dff0f9c12b862d0be20d9436d901c87cf17c41bc83e7144917c62f886ff16c22d244dfc5f5172d1bfe61985f114061bfc4e789d50ada17d47ad89bf1e9e319237fcc330dfe280c5008aa098cb44844814c61a0421662619c5f116c61bfc7f686ff0be2280c4f0826920822d343778c6118660f4474e8cfc986741045a68c33078b42ac1fa83f70cee075c1e24c618d9a3532619c6ef1d392e5e2b68f6307fa381a501c5f11406095c8388b28940717c437f82571216280c2da8fd5139d280e4e28b17164617d4632490b8e02095a37fc5f118c230cc37f8b97121644845014c61986605ac1cd83d30dfe30cc0b5839b0dca0e743a081d721561bec2d885930aee3582619c5f11866283437f8fe1172d30ce88986ff0be22e5c89e8b170b7a24f25cbcaa10dfd274623b90889377121c2cb46ff8be228ac2f8825702d60e7446890ab21ae30ca2f8cc610dfe17c45cb85b9137617b463289d0937731845cb85f10dfe17b463285c50b72405447f9121212e26ea632c6e504d21c7c1fe83f7071a071435d85e2943f23fc848815f2242433c2c989bb038a159c7aa4a018b6209a41c98beb026a37c24d3ca771e9a269a2f8cc610be22e5c2dc89a1143e31845cb86ff0be2319427fc62d0b7242fc865912108ee280427f864098cb31845cb85f116852e5e5508c60933b3d344ce4b438b7234c450546ff98c21b9437f8feb04d240b46308aa1168631945cb8beaa05b318437286fb0b7216fc58a50158b7216fc4e14feb98c217c450c4a6d94da3fac37fc6ff13993fae3808fd91685286650c87009ebb09a46a6c393071a04d435c912f0b2d31866a682570be20f9c2f69135057a31840e290a50bc609a42b386b7206931861fb83fd1ec61c7c4e986b518c137c623b859887cf28c4510862d07cd35365a285ef0be228944ec82690bfe353412b8df11eba0f4475e90df07fa0fd467e82590d9a09ec02e85969ebb2d142f790b30c2137c66838a249a9b453c2f8cce704ae35342f84d6184e609e41e490c494db1ba43758a6c99cf05ac88d4c658b7217144a44c3384f209cc5298f4b090a165a5cbc4772121294e1398279006917c612b8a5307aa17c45cb89431eba299a5cbca53202a3e52529c25714a60f2c89d8aa094a72a842e29143228a101437290552281195e1318f9485eb133c2f0425785ea2dcc5988b7f16ca40b45cb865704ae2d4a17aca5313c20bd45158269187a2dda529ca5313da2764316902d04ae274a529d15305ea294c1b2837f20a6453c61981c50ad618b435e902d172e1bc432d8c6113e9294e8a98a5316de30cc0e283f707fa3582529d15305ea294c0e28c331fb22892529c2f507f60af41fb83fd21be2d142f6871f0d6a31847f542f585ea2de45bb89e1147b1a248a445f186f20f5485590d085eb454c17a83790be2294c46487408be3454c17a83790be20de41ea895b026a44e22f8c3d307350bd68a982f506f228f461981c50be128f61e5895b0b82455430848c9838a30ca2f8c741079217da17ac2f51be2276217ad15305ea2a2c53d862d205a095c53942f585ea2bc4202914685eb07948ab8ced1a46071415e86f122b2101451e871f18ca30cc04585f30be2098c4648e7505ea0bcc5f58ce70d2e40c28accc3315c140c607c80452061455e1fe901518c945562f78b4498cb0de41ce813502ba10dc4988c6515c143465c683c70cee43428a9cb2d167618b4592902d04ae2c828a8cf910a9d414e8298a30a29f412c512514b857a448a8a4cc3d0d5a0bac8915147886e2bc28a2d1131231450e889892ca28329847a685c5222624ea89fc26917d616041c9513d8b8616d44a5513b8b8a350289ccb6d18ca2d1281fc56d0bea178a67ec37f207e33f2855c02f21553e6e7eb8a6287cf15b412b83e68f7f01643df4e3b8b663e6a12bc6ef21be418412b83fd1c753eb62f58faca26f064414c83c0a26b17b41fa83fb07fa))) (q (ReplayFast.packedGroup 6 0x1f2610287c8a0e311542c0847ca0cb04242988507016e417e00f84eaa0af3b6c1d28f0ea0a703f403b4acb91b62d9c46a48d191a22ad446885b1159523467a888b1159622e42f786130b6622a403780690a8e133424488d111392b2e45c8f93116122465658890a09714b4125875ea06b19c4276503183924182468c54911cd22c646888b0a05b098c5b350218db21b2c1e048d191a21ba437e88d092cb00f460d8964a03b12fc2cb4bbb977601da806d12304c60af4183500794fa0b5c8134a7d8cfe29f2452c8a5115216cc4684b918a3e2e421a8c31706a126560598994814303e4050485f8242217a399c0f70e650a0603282809fdb018c83247af86321eba3afc64d0ebe25ba7f5c03f00e93f8e82f843a86bf0d7c1ab80f29fab0df41cd4fa9822241ca538ca8b20ba29c27cdc5d10b2520a61b488289f1b15ac7a6c13f0b093c161958bfa9ddb394c6d3819b1d0537860538de09d8b023404985168fd716a478d4021811e024407080e30fd6008275bc6d90d960efa759c28d04c13aae819873e944f1b94513491588062452533d09f14cd39ce1f6815f2161299e7a58a67006938261048fc49c07016c0ba4df9806a076485c4df7a0ae13c26f8c2eb0869360e047809107f5358675582de9a0f3bbc77d82ed1c212d3e0498b4e99cf339c7768e0905de3ada673cce705d60bc47014ce79bee0bb47594cc79d8a385c1788f0487d3100c1f44c6582ba0912630c325065619ca619c32505bd2e5e10881908fbb01143ee4b6184b20b925afc37907352d461088129031d220e162888293bb2d144ee8b5a87ab0de41ea4b4f88ca00d25a4c11703092b4e56989a291bf0f0446f83bc968f41045a285ef16c527ce38f8fa913e520f606d883c944f1bbc5134b3f880610da533ca1f02b2076409981b1217525264a48a66964f046418d4b2395aa100c5554b1d878204b436e4b159df63aec1758eee95a727e41628a30958f055c01a4a8f86f60df401a4a6d87020e0c01a4a679536103452a49f19bf227c251ecacd0d262b22412c16b073d16362c68824943f3d2c01a81590b2528660598514940705741cf4a018db60ef24f9c6ed151127c658b85f51645255e89489570bea252a4d5c6f90db92686547840d1491252620284031489049609281270db921563728854927708a4739492f880635523f4c4190fd124b633f87031ebd242e053835f061120964d58ad48b1b24b42da892d0b8624ba2b0c93b0b6a170c4a442d9934e0b642d885610786095a2b0c2d90b1a0dfc12b8561134208b441245619ea216341bf8561121626fc4e945618b1a158416c4825904a16d42e189508ac315847ec8a008ac30f2c2b089f10b6a170c51e895293e328f458f89438b7a2512496cad30b7a24b249dc93b0b7a2c522b0c3cb078a0f2c2b083cb06fe242c4a189d5967a25ac2db8b5c92871a244a184d713572b642db89309287423c590458d9ea2163247fc029135521a643485b50b8623fa434c9c30b7a23f2412cb1d0b7a250a331c26308ee190a2c6c58d13e2198c4dc89ef220626b2331c9f114023f5c51e8a8c8b1b0b642d882570aba0de412b822114522bac1ce81f30b1a03c430486270e1a20922c6c42d14ae348a2b0cb3b16b616dc4b443c59396274c2db890485b3095c11982d8878712242ae8fbb0b3215dc1e1870d03ee14621e1c62703ee3e1428942d98e020b621d8c2f10e950b6650f837f1342158450f837f05b2275450c8663140631844ea82d9143e0dfc3318a031a0d0b664ea8a190ac20b644f68a3104d20e4c1c681350d7244bc2cc42d984ae08b42b089d5143e286416c837f2156095c11081910462435c0f283dd1d060ec40f881f30b2616647298e110d9a15dc2478041078a27cc21083f1215e0d8c777824910d23bea1d8c37f074207941ee83f720760fec7538421049219dc0e783631db61dec77d831307850b661bf8a0121ae0b642c985990d9a1b5c2bb848f078a43744f990af076207e41f882af04c10ec604a81f307f60af456391230d1227ba16cc257044208c41bf86df0e0a07dc0f8874107ee40ec1fd82d9076209742ac858d0a32144c386853b0c4d198e5198a250cc62822514c22103e22baa50fc56113aa286451489f114ce1b6c1b2859318aa287a533c70504ae158436f89d5143228a4341871113e2287c825822d044218741ed8aeb1e4607140f885930ace3d542fa8b02945328a436d8fba9453095c1108aeb03e22bfa513c6ed16ad287e5108a250bea288451282c1141128662b085cf04ad284e06e80db0859280e13489d3137e2762500ca33147a268a4f9c8e711c628f442149f1a0a627b24eac9d50ac1277626a8b0293ab0de467349cf82fe3a0a4e3c329085915863808560933b294c1cc481d9fc610d22b0c99d04ae08cc1bf837906ca271c2b0862d16b62dbc545881d15e11586825856110aa1af24e3c9fd146228cc88189f4935700640ba83ec935327bc1348a3285b3435c1fb903b07f60eb412f82d8934f08cc12b499d933a26865ad89bf16dd2676485899d137e2d724cec689211e45244e9490b968a2dc437786890e3a0ff42f848558dde1bc4539483d81be182241dc40517d120465b38aec8dff15ac80645f1a2960fd22b0c56b200d13fe343914887cf15842ac80f284af13fc2d8825707ce2dcc2f886db06ca) (q (ReplayFast.packedGroup 6 0x147c8f6c51d23d737348e5d1431b9d462e1419001221d39960d890ee90a704a40c8434184960c4c08085430a7a37546e7808b0a3e019c42987c321523fec8568283040a08041d08dbb068236f21dbc0671b8a040401e80770e7a40dc1db8dc10626092c8ed82831bae0e842a1853d1baa373c2938205040239946dd43b79b8a040401e80770e7a409428d91d11bae150c29e8dd51b9e022c84685a90b3e36ec6e981b123162e5c1db8dbd1b9207fc8e551e982162f8c6bc91e7807a4792494c1971b75214e22c8525211a126c4298dd70c9a0a946e04853a3d224a46dd820b10a524a62d291e690a7042c0d68b97032a214c6de83a106560cdc1988335099237146e48dc31b823744080824f125147a62a18dd50b3e479e2658dd2a3cb03fc03b42b38566371a8f1c2eb06990ece1d98dc688e314ec23843ad875a371a651c089194547868ed91d6a3bf193429690a91766126c8eec01312dd476e08091d986421d5a8ebcd7923ab0ab46e350c99b762f9c86451d38fb6371a8e8cdc5062e04043ab91cf9b8243ce1518dc68fb707ec3ed4e65974e36f26eec96f1b992a4e15c8dc6949f062487981ce949b0e647d7805902e128fe51f8a4d081a2a4a51fc405080628fa520ca4f080a100c5204dd99bb20bbc1758ddc9bb337641768e64a2372b544be814913f943de87b911aa39b473472d84fb1ba1473627e84f71b9d472e18a90ae8f5703fc3d58e00a393336c5be51a583ee44e2617c0f7185d44e602981769f23015c36f84652349380627b91389bdb3e442a849718022126248bc3fb04260fd2478c8f1130605144b84915922a245a459c16b07d9220e0e48882914f05741f648a3914616d42df88b29147228c2dc88a6910f0b144434c3b811a024461d488781260234048808f013638046f684d50392221a6cec5cf0b250d2e07180e1085e0d2a6cac08d012206fa6c9c2c5224535fe04680910e1a0c2a04ccabf013135f6352864a9af735f46c98d7b05d635fa6c9c2ed05de36521a5c34b1b25206e07280e30126024440d4d93811a024485b808306b6290c38683088697024404783cd07f20d2a55fc091011e2afa0d5c751035621aa6becd7d1b260bc46ce51c785f20ca41fd821301e51a8e28a84cf0d45471616b8cd306db0c2c08380b682770db409d838ea3870cdc33951c18a7a1ed28dfc9610a9224da8dbd1b7142d287636f86e11466287459e51bd8d8e1c3c048808d1b060c2404151b788f628228cdc0ff01fa33ba0c3c117030d262635c838c929b40943ec481f9312466c2c091b7028a25544a6881f0c7946ee03c91b98eba42328dbc6e114421b848dac5c3121146ce16b8b8ca363092c8d7c31300f546b61578ba8a3571d7403c51a9a04a1eca7b8c51f1ee242328d3d1430a2146962848490a347142c4fb49e781f6423427c89e6a3431b8451681491321467e14882baa33b080c5a4519b8dbe465e5908fc11635262636f898916361b7c8cb4989931246642c085bf16a61fdc5ab51999ea22d328c8c0ff1fd5262611689891f821b848c851979f822c828cac4f9121946160169184a3271afc363828f09bd464651086df164205244c5498f931e0524596518f922609a44b1518d930e05144ba484f826a1b7c37083ed109d462e0c79189805e0a428c3c5bf1309461636f870f0032024c28a8490a307170c4a64a1d828a25aa4c4c6df0dc2262450e8149163541c60249070a30316942d08d52a2ff1bc4206871c9f8f0ffc7a38435057a3f1a806c33b20193cf61628f3c88e311c44f5517d824a00d258ec3bd0782085c58e8190a2f70b4c1fd5179821608fa782c5431e0945de01c90aea2e701848b9517586d60e3a8b9c06300ce362a3d1c0fd0622093401e82eb06921e8c1365171806600ac012801d21b1442e888910a8c5f016c2c844798d121982137c2f10026001c3c690bd0d3e0284137862f08f218f244dc3c911353ea604883311f512a565ab89670b6e2cda500c6cd1401293e54a840d149d1d5e2968756a2df03dc03b516d86620b9a3afc52d08aa1d7a8b5c455049e14b43af485b91ae2114134885aa2d300bc0b75167807202728b2c11b0309458e08d81d0a2bf06640c8515d84ba0b7a8adc53b10e944468888348a2b316942e3515788b2149424d5155807201d28a9c21903290b2e12682eb0595453e044831105d63f92785ced5074a3c2a8a6c7150ea5452e085820b0489451e52882f904c1426e105909a972f04a45cb5145809e05d28a1c53908d60a12006c00d002610ca8a0c46521d144fe3f48d231ae6114289dc165073d318e07e8c6300ed09f602e827d04f544e628e8550a26b017413d512f951e00d40a9839aa2531bec358863ea24314ec27550f7a1ee240c2df88fca237272c4f085c1120943de2e285c313890f1643483c4a1eb1a2464490f6a1bb3d2c2c850d7857a1f3a868cf51131d0f1e1e38faea19f0f1c44d50cb820214847f2500d8c5a403431f50c580ba2d3a574c50715d142fe16d82cf04ad41ae104808f022241aa17dc10105f542ee22b804b0d35406e106901aa16707d40ee50af80c245323d4c101069a154438b87a89d5707447558074a15708142d08b48a14b14ac3f250998a3e16943f2509781220cb4079508d8a4a116424c425f85c60b7c12f85faa11304a46944bbf80762efa839c4470e21) (ReplayFast.packedGroup 6 0xebe14d8dcd0a5a43cc6e0864d01aa36ec0fe808701960e842ba82978536373406a8dbb022a008c01483a701ea48240798dd10a6a14c46ea89b31b9d050614d8dcd01aa36ec04381fd022a032c1d485a51ba616a46ea8fed0332018c3e6814121c640cc3f6841503ca10c414b43ad86520cbc6e28dc3241e328a14dc031050a03546dd80cb022a146c29f85390a6637546e78dd1040a022c90483ad05362eda1d6c5331ba2482406a8dbb00c6146c29f8dd5040a032c29c8dcf01161cb439e83ad02fe16846e984a7096a372c7f58d78875b03546dd80cb022a231428d853f0a7214cc6ea8dcf1ba208140459209075216842598dd2864f483c88742cb859601da18dd05305970014141429b952635e42598be6852b403c42e4113874a0a0a06ac031052a375c3c08dc7035e035414a8dd7066a370408983311b8613641d083a70329044e06a82951bae0cd46e08065025236f419b8dc90662370c1f1824f06563714907811301e2021c06580310f1a2ecc4eb90ad059a149432a82ca852b0c6c3c680d5052a37141938dc1064a370c127829b1bb90c6e0948dbd01aa0a546e283291b920c946e183e3064e370412780f1019600c44eb82cd0caa196c165c9eb1b9d0a5614a8dcd0537035407888c4852b0a6c6e08a931af201840948dbd01aa0ccc6e4832d1b860f8c90780dd022a0e9c296831b03ca0a54218887f1b8d0a5690782cb05290bde907864d152e475214dc3b305350b9e2578dcc8537483c0898065025236f404380cb215a03540788031050a477c6e6411381aa03c406e81291b7a032c01880230052030c10081ff1baa37243ef8a930666375c6bc8dc1050a1d5c6e640d58062035408982851b99044e0898dd70052008c1d380d501e60bdc6e080cb01ea06ce54987571af1044e35280d585ee3704173829b1b86146c0d98dc900ca04a46de80870196044c6e6853f0a7215046ea8dcf1bae08042ee8a350cb6458439e80d50759044e17b8dc105ce0a6c6e1824f0a3601940948dbd010e032c08a83af1bae150c29e8dd51b9e080408990ad0866411c85486470c9e21ac84683e50b4d0ebe127851b025236f4065896f0c9a1e5465187c504021dec6ea84590a76373a173ca931af203f48fe429b8366372414d8dc7075e1f6a14dc51b05ee370403281291b7a021c06581130f9a42b48b090471ff642a406a829b1bae0b9c29c8dcd0c9a47743bdc51b09350b9e0948dbd010e032c28d82f71b820194089904722c2035414d8dd7215a42a40d98dc9022a00bc6e78c9705ce0f74435877a992f373c6eb851b010e032c032916101aa42b439890a90caa0eb42ee877b9baa14fc6e6864d08b2126a1d6c51b09c2116422b8dcd1b9612ac2538d792142443a14dc51b022a00bc2a085430a7a37346ea8dcf0bba21ac22c829a83670bdc6e08065025236f4043812b0196045401783fd03fe06cc1f8877b208e325c28d85410a8614f48b08dcd1baa373c06a85dd10d611641f183ad09c1325e35281b28f0348046e6477b83660fc40948dbd03fe0bdc6e08065010e032c08991ef036604a46de81ff010e032c17b8dc100ca0fc4089802900460e9c28d852997c603ca1f8c02300520e9c07a920901e614dc6e841b3804600a41d38dd7036603d490480f31ba214d490243ad8caa0eb46e141b39bae48141d980310fc637346e382f71b82193403281291b7a021c06581ff215a1cc485483f122a606640d98c971af10fc617b8dc10c9a04a46de8087019607fc65a43b38a5a14a48f543ad87ee0b9a17bc3b323110ace14f91d0853713841ee91f681970c3c01780cb0522032c14d8dc5062a0eb2066c86b1b9d032e6e0831f1b920c4c6e280290196008c60140cb9b820c4c6e2831f1b920c3c80d83211bae14f46e785411b9a11642a18dd500460c646e183131b8a0c7c6e480d3019a032c08a8031003600a41ee909f07e236f42ee886b0ef61e0406a84e10caa0bdc6df824b0d3200f415950a183320e9c5f390a11b8d483610282011b7636f409491f5874e47d40c84189864216a432681888ee7148c19190ac874f1dcc6e883a70a42083c6ea43a78ee637441d3920981fe482a1d3c3a71b9a482425b8d78a41348348798dc1063e4822906c3a71b9a03bc90692110f62372a908c03f242148361d38dcd03f6129c8e5cdcb007e42bc04591ca992f01d4003849a874f325c3b98dd10a3e43cc6e08a930412083c1068d791b7a37546e480ff0b520e9a159c2b31af126be1d289ae8ee7482c3b99209841a37223b9c773192f082c6dd47738ee613149044773a1e637041d2920d0ee63fec8798dc1074a07ec64b89af01fa36fc1558dc4a42348248798dc100ca07ec82780871b7a08441099210a42709741735211a1923722907c0fd2415483610582091b7619e46de43ad875a3722905ca931af148261058be6a40f1c646e452058e32375214dc29b1b8d480e07f90aea40315041424217842e065a8ffc51d08ae13728fecdc523f70ad46e34289861e0c9c1948dc11b92093c1d281898512403c0c447c78d521f1a885c18f1b751e1e18882eb22161e1c7f849298b5224a28fcc21b0c1121de43b8dc6852b371c14a8dbea3ef195417351d5a3aa36fa007c7c10f863e2c7fd8185001e01ea8f9d1f31ba547d60d78dc6a3e706dc6e35001a0020a1a8f8cbe323df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f40078dcd23fa43cc6e08313152635e490791cb02fa47f48798dc106262a4c6bc920f00c2094c856800f1b9a022c6e785390f61094e5498d7923fa43cc6e081cb1ba21cc41598dcb001e37342538252856700fc8f2417d82fa37440e5c00f05cd05f600791ec828300348fa40d5874200341d3819902fa442a066c1b10321003e0668dd101aa003c6eb40d5952635e48fe90f31b820c4c9078756819b124c8fe90f31b820c4c5498d79241e0e9c8ed80cd0a3e375c06a8dc301220cc4079806b1b76072c159808b02810ace030872d215a42bc85a873d17660014887817f0505072e10182cb1b9103568798dc1152635e48fe83130a3e476c6eb8493019a003412782b31b920cdc06a82cb1b76225404780931b7a373c10084591baa399489682530caa1e6c3e582cd03961382165c2050772375206ad0f31b82093c044851f152635e48fe8313241e018400683a70e5a42b485a873d1766443c141819902fe0352159d0f31b82093c044851f152635e48fe8313241e018400683a705661cb4856873d1766443c1418199074a0352159ca931af247f48798dc10626483c00683a7040636ec1598283206e1cf48af910e8567080c6dd83a123a50a6e0448061007a0bac12680770e7a1d146ae87a717563fc414b834908021a2c39642978622478a14ac547239a1eac22b91e50d0e1cf439584dc85131c4c3a241b38a3e1e5a066cdcd1b8203346df82891bae476c90540cd8626019c904851b001a0e9c8f08dd70a7a150c6e78dd50116116406687cd0e5a42b47fd873d2152126449483a10596475a066c00d074e08146dd8a93019a35e484687c30f8a3fec3a3910f059606640d94289867603c41d38341076e35e2129c313241e00341d387311766443c18d819917ce06ce1d0818e831336ec10190c8801f47ec6e2800f1b8d03560c88dba801f13146e98111241e14dc0c4800f1b861cf46ae81b31b820cd406a400f952635e400683a70b62003c88741b3801a0e9c81b84d907420e8c6dd83a51b920cdc21f86a10caa1eba0c4ca931af2044429b83a701220cc47d482c700de36ec6e684c51ba62f9c2d2910f0eba42340a0cceb1b9d03561d3806d212e0a643508dc31b7e19545d540cd801a0e9c2cf91f30321032e33f830c801f06640c88be6801b0a6c6e6800d0a56147c6ea8f651ba1003614d8dcd019a375c0068dd5152635e406a8dbb0196018c0a08253001e062485a820307723722066c253001a375414d8dcd019a370400780cb0365094e00682531ba903360068dd5019a094e07883a70c1103360068dd5004600a41d380cd1bae150c41e80f2819b03341528d7905360acc6e641418536373406a8dbb0b4a374c0068dd50c2e17fa066c00d1baa008c01482531ba1003e0118029074e03d490480f30a6a3742006d1cf0282371414d8dcd0512375c32680cd01aa36ec1d3800f001a0a5c1d083a510ee3722066c29b1b9a03546dd8115064a0ca46e18dc9074a0a543e4400f8512375c0a08dc5019a36f40ec800f0652481a007c1411b8a043c14d8dcd0512375c32680d51b7608142d480cd1b7a032c01183a7001a482414b8dd1074a41ac6e48dc71b9e10f43a8823d0332003a144c1411b8a03546dd8205053637342d480cd1b7a032c08a83a706560fc40c48bb7075206641d083a51b92110c087842503b208f20c4c031031106ae338916c8283483c006c0d51b76081414d8dcd0b52032c018800d0c9a375c0a081898112022c6e18dcf0a7a19c44f5414181aa36ec06582051b8e0a6c6e685a9019a36f40978115176e0ea40cc83a1074a372421f88ad07b5003651b800d093d033606681891bae008c01483a706560fc443c81891bae03546dd81fd010e0a6c6e680630196146c29e854322c2373c6ea87c5028103360c48dd701aa36ec0fe80870536373403180cb1b8a483c17b91610f8a033429e85431b9e37540a0c4590b521262066cdc501aa36ec8798dc103560e946e483a102820714018801b004600a41d3828901aa36ec1d381891bae37140a081ab074243cc6e083a51b9247e46ea8029004603cc90781fd0196021c03182f721c640cc08a83a70d4e10bc33883dd01990bde06a8dbb21e637040d583a51b920e846e281410312375c0e2829b1b9a00c400d802300520e9c28d852501e6373c3538671051310bc84f8cd6835737140a0829b1b9a008c01483a70356371490781891bae03546dd81fd010e0a6c6e680cb022a0ea42d485a51baa374c2a181e28357146c28f85288283483c0c48dd721e6370406a8dbb053637341d380f1066e0cc46e48dc3074a050429586091ba906268798dc101aa36ec0fe829b1b9a032c326852d035606246e2920f07660e941d68dc8831306ac078829b1b9a43cc6e0864d01aa36ec1d383250652370c6e4824f05120e940c485a5076637546e992090c2a37420d5c29b1b9a43cc6e0864d01aa36ec08a802300520e9c1d782f701ea4824907829701e637446e283a50a6a14c46e48dc71baa373c21e87ad03550bde14d8dcd0a5a43cc6e0864d01aa36ec0fe808700c6032c3e691611ff61f141d983e31b8a0bdc4b78d790026001424f817f209d0f8e06a8dbb21e637046e3829b1b9a14b40fe80cb010e018c3e68ffb0c9a0a9c4c08dbe87670a6c6e6852d01aa36ec0fe80cb010e43cc6e0864d0ae9) (ReplayFast.packedGroup 6 0x5e26f2c6fb0dd31ba437588649bc701a403581c282f305940bc8ddd8db6164a6edc5fb0cb20cc48ae4ba3865e2e8a48dc91b0d551eee01880231b761eec44d4d3989f213ca511c08f1a71286e8638a1b1445376638586269baf375c70781011c09375e07c80fb1df1375604d80048857038455f842a893b14b424e4dd38b9e16623ffcf4b0b2d0c6e1d3831a8903160402484808e271ffc3898de309fa3a426e8c6811add2f6e02081e717b5373e29186a90aa93736087844306c5372e107862696570a0c29e8a7c86332cac5bc8b5d0b662cf2127c24f06320b226e4c2d7037d250e2da89429b8f14f481a4d0f8122343a3bbc0870eed37162d0849a9b8703dc3ab4a1b8bea286a6e0c6350c6e2c5a48dc4f70cbd2466034804f22f901460288490922327bc6aa89e891e70ecc4798149122116ae2d58b5c8b6f24642db891d0b6a246a2dbc5b70b8629ca48cc91914be16f453547c78a461f1a6dfc089062242b2003cf251d763c7c78d80071db527163bd89c49b7b1f9401f91aa9b770f247d74db98db615dc2bc8a53152136ae28a8ccf999e14426bcc2d50c6e3aca6b0c47720fd2f8e2bc816e870715e45f14071870601c26a0c5d315fd098616a863704c133c6376905499873edc4ad4cbb842a405a062c0fb018932d629e84ea994707248604c97811a0c12648c02902dd31be00b802300d205dc0e14bfd84e209dc01a40c589f21474062413f97fa463409f813d142d2ff64a388f50292244a419c36910652fde7868ef70d523c4a5f3cb790b822cf25f1c0b102dd2efe14f825b06092e8e36786c70daa1b6c9094b1782aa058c01a491f8f32247a089c31f0225224e107889285f7148c17d43c38b9e0f0a574c4f723fd2a5e28f87e4819b082c0664a9381ee455251bc03922dd28d60d6914a94630ca480d4a198a622ba250ac19d215528462cf90a493d701b484b4021805a008224fc1f7093d13860f884e0939f02348c249b38212468a4c2cfb513e5008600c80208e531ca45a44981820a27da4b7c1051985126e0fe9164800f092c4b790370e7a1e543e2864d0a5a06cc78c849b000e47942618da6888b11143884973866219c452b493d8d9a33c2494c33b1d41247e4568256922b1a041f98f7d213d243e20690de91e33d4451848c5890a1642456c681106d22562018be890ff15a47a648798b7a273a43bc13f107121760bf8dde8f1b3bc470a82ed1dfd1a4e3c68b870d262e223c6c6890d1a2e12137c08500c203dc6484043849601941788043010a1e3413790bd0d3e1a44128813b04d920f632c85fb0fb70cc435247cd8e4630e2353c6a71bb2376a0d1c17f03451f2616e82608f870aec3d8c33305211ebe109842c8f5b05fc73e47ab8c5620123ccc67d106d1dee3bd85bf0b66274a3cbc57d0d791e1e65689ac8f0311dc3fb477ba02a272a3aec51f0aa11d46022847d229a027a0dbc1b7172d1c4e3ff8e8a8d4f02546ec8e6305e239c2350c01d005e05c2345c0dd1fdd196e1cb8bd68c9f23c4327813f0292243a327c941027a2842323c1050175185639188368b4f04645df457581de036c2b24533a3ca147c637452982460772270c1231bc9127e082843d80a602da0d1c13d034510ce5878cad14b910be01982df05ca0cc45e444158cfe0b5c185418d831a0dfc6ff4401891e165a1f8d0cf00b20f1a1f2c27511350f8e340830c876f00c400f816e87670ecc09f814512e50ece4c2813d14290ebe4f789e10a9227021d3cccb074e170c2e28b16875b024c29d8bf687531c3422843a799962d3466585c116410e8e346908e8683165c2eb431b863625844a385b312a90c9e77683271c4a06846c44327833e06746c2431b863644f449e431b8b7e350217bc6cd0db60efa173c20721950b2e6db8db90e3236aa14ac477099e2652141c67f05ae1962140c67d0d02095a129c70d0397144428b8109016906261048d6116be048c82d417d8e0a29d20a0c681143103565a3871a81931484103872c80f70cdc5fe400f824642ca006c915080a103448f400b88521a9429e8658800b473c6e3800506260ad46e24005800a47c48e7800d1b8e10fc5498d79074e05f46df824b000a03d406e800d001e1cf481b82830742002c6ae91fb1b8a1e1c6e1807b028236ec0648ba3050207f46de400b82fa36fc125800f0e7a40dc1418dc7001a001407a8a931af2018406a872d087e002a007c00f02fb0abc6e3400b8112021c0058dc31b7a32ec14140c9828236ec00280f5152635e404480870192370c6de8cbb2015003e0078dbe801b05046dd8dc90406001407a8a931af22f8c8798dc1074a062400684bf1b95034630b8604801f47a4002400d807e0acc857873d001640dc1414005801e373412980050a7e48346ea400584a6072c6e8800f1b9a01bc8798dc123fa2a4c6bc83a7000a36ec10181fd040a37246de8dd5179e023c3ef8dc31bae1aa4006819901aa2f9c06886170f3100360078dcd23fa43cc6e08253000a36ec1018dc9074e07f46de808f00de08146ea87df1bae072c6e886a9179e370c189920f05961d143d391e31b8e0abc6df4005839637440be800f1b9a01bc8fe90f31b820c4c5498d79001a0e9c0cb819107420664165873d206e136414182871b86001404891430f6203cc6e78dcb06620a546eb42cb952635e419391fc84a7)) (q (ReplayFast.packedGroup 6 0xc78248d1800637e245cc003127522d60018a669163000c5a747e980061fa2454c003143d22960018a8e87cf000c1f348a1800629b244ec0031d4522660018a52911b000c84f4873800642e2404c003101121660018d7290a3000c5fd484380062f3a417c0031805209e00189fa902f000c54c47df80061f7a079c00301e5204e0018f52806b000c01a480f80063d2a406c14915b9201e5cb83be90070de41eb8b548feb22b43cc82d88fe71b847ab47ad8d0202cc1854757a01a1ab2374c4d51ff116b63348710875715a4613437385ae409c14140eb8dba01be001837280db054c035c003133901a633f871080bf000c0469139006a3d2c012c4870b21008e24f81f702de05cc0938fba802f000c0b38ac6800703ac00b806b004601b402f800308860eec4284023856a000a00bc01700460094037816f000620bc45c8859056a009440b800300be01b40358069064e16c422183bb034621ca037c00300be0f4c03782ab073d01be02f800300de0aac86740d98642370a037c0250046005c0b8857b00be0f4c06c800306b602d4037806b00d2214440b8843105e22e4439817f1d0236246ef8039146e026c39f889d0d92122473f827f88aa11f20a1c4552095000e13f84c5000603ae02f823311a1000e1d5805f00d601a40118017000620bc42c80eb02de205c19383cd105621ca075c05f07b216b2001c05f00da01a4001826305760f344284003875609fc0118017000600940b784bb0b3100960a188d080070eac00b802302ee09fc2a3805f00de01b4035806900060f6415787f51b0238cc7178e371c72387c07e8313033e1d5c35588128007005c011817700da01ac034802518de0c9c15d87f5101a09ec61e880f0cfe000c46880eb183a3daa1d5c05f07a60eac37486fc8f0319f43e646e98dc630ac374427f9ea2017c0378069075621642d683cd10e623543d68c7f11b618ac3c084cd114222a4402889d190609fa3c0c8d50f02236a3d6c3ab00be16b41e688730ece21622d6c06d00d20aec1318aca8757235446d805f07a601b4034902d05750dc66ee839a84ff358c417424382d6209a0d2c67f0ce5050e11c805e81d7223440385b5100503a60b5859681cf40dc39e90528197147c24c405f81ce017c06585b101d1039e06580eb00bf032c45080cb0f5a236c1218817113222a40a18139028a21641e488730dea1fcc073806f00da01ac034805f117205fc0d28e6b1b0e12544f28e6d01fe2eec1b883aa834b1eb406588db0486205c4548899028a21641e48873117205fc2b486f50b6216b43d680cb11b6090c40b88a91132051442c83c910e609fc0bf814302721fcc2d8806b00be1254348873f034a479482982b5098a39e244cc8a91172090c62c881690cb0abc55c482795221b6c2cb40eb8b623ee2065c0cb11b6032c82e88b481d329dc45a40cb9f82239c06588651085032e7e088e70f5a0abc15a88d501d603a445280cb104e1a94121881700de01ac0348899026a06740d08c5f18e6362a44cc24303ca1eb4036806b113222c43468e2b1cce39bc73d81f7007a1ccc6f448b180d601a43468d8e9133090c40b806f00d2067c34688991b65209e12188e7102e22c4413868d03ca090c3d6806d00d63b1c7838e931dd2066c01e87331cba07dc70c48b181d603a435248998b4a22e2065c0d9002e02dc44c80cb11c5229612180e701b20f8c11e489980de01a434386ab0a8e1e04266486589ae22621ffc3ff1be23d1a413c06d00d2319c6cd42438f5a0f4445288270f5a039c06c81bb048621946e984771092236c3fb88d490cb219441388491151229642888d510ca22a446d878121210f8e05983e290cb1eb41eb8827114a219411688b10ad21bdc6d8885906ce236c5b488d4914b214445c4865904e212443288269123030c03a4865905e1eb41eb8d6310b1209e432905d10e51eb63d68c9b113201b40358e65104e214637486fc904f209c45485d3117222647318e8910e5209e44c8827086e01b403583fd0776101443948278f5a209c42888b10baa378c09a88a5154e224421b8898914b01ac738889890a32a7c2df88a5148e29dc4284a9f8b7e3792452c7ad114a234409a8a9f0b6217546464a9f9bc6205c413c827100d22961c4857b0f5a008c00b8a9f114a31a44588c77100e05d42da8e5298ef01ac74548a591321eb454f83890af601ac03480231172205c0e18c6f234a079411688a51b4e38447f1874a953f16c454f88b9102e17545b688b08f5b01bc03580690046005c0cc87ad1d6615ec0ba832718ee185c7768859117205147128e4d0b523952776c06b00d2005c0cc80230af605d419385b11ffe3d3c4284eb391323d4445488a11d1221cc45c8e63913203a407383a1080a10b473148a18b9e2342430d0571d051eb643088b91d66218445487ad026a3162430ceb310c21bac450486183321eb409a8eb310c230ac37188a18df622362e185bd1141218643288610b6e3ec23d6c0e7113203a40358069064e2d7c7d785b1084a2a8403588b9111a21cc20187ac9d67066407380d900d601a4122823d0b9e05ac1934a47948e30aa750c16b0b2e1b6c1cd4e8b845a31ba744c06b1ce301b4732c7890775398e0358e631cfa16947874e6380de01b40358e159e163a2244ccf511131381616e83fa9bff016c88241798ba6) (q (ReplayFast.packedGroup 6 0x1ab45a3868d120318445ba48f996ba2de47a08b7091ef23dc47c8903162e24026f7c9e113b237bc4e54dfd96b62a2c6fe896893932a8434986ad139230945b84e6f8cfa002a5d1c67f174539b64c88b651586328c5424e399c722a2a735c5110a261a047ed4e6787523f6c28c4d239be20a42687c3751faa063a60fc2db1445097669187050dc2097460f8d0f0a5139962708cec9a470de481d8d230a512fce5f9865920860ea2731cfd3082e397e5cb83ba9cbb19f428b4e2f8a2638ba71cc999159a328c5b747138e2625fc55189c1160a0b140e48e5e81072afc04148e385c20b9406e80ed01e2238a71bc9550bea256a719c9d9136a27844e9903112d938be54c8a5c97470ea424f8ba3060938ae04984e711b5377e3f4867500f6191206cce251c56067c7408ddf01b23a1a715ce111e3603647924e259db6067c7344e238cfe35da438c7311d52384c7428f271dfa07f4438428985123052005c00b0ce5387e19882de9c33383c7b7800b0c6a3e1a707c6730c96024c0374e0d80b6326a3becf6b0ef9382e550891c8f870e641bd87c292b33ab46fd82ef1d950e967888e85074a3b724a8c9510bea25621f8c3c707e22fec7e94e098062007c0b84df98fce0e7a6f8c0dd01da08fa6f5c39b03860df411181968f871f0c22846398dc205c43f3837d024e18e415586dd1bee11426f4cadd08a12ce65ae85f516e101ae57a85910b26121c0ad8b3900d537961258043235d378e0bf8a7e9bbb03c4853424787320e6c02c82469b9f21fc59d4dcd84722dda6d9c69322fd29866d9839e94bf05fc3468e86949302042ae8a5e92ef0f8c1b78c8302820964048805d08ca27ec4688eb88f2f1e5c37d43e9949225dc51c8a6103920fa252fc4cd0d02469a426c84914bd16562ca81c30416213252fca5f0e01370e31e8af78d6e161a185c091011a0c2a280c50115ed291e07f807487bf15b41ef415f82be360c6c38a469b83450c26649d18c5a18f44e886bc9b0f0e14169895d87f6245c29448ed91d616d4476493592ba152449a4945990622c40a047ff8ffe0f8a479c315219514ce22a853287ff0ffc5b343b391e60ecc4a24a678d16209a074ca6701d12ce636d8b3880db0de403648b39166361a5edc0fb17b536e60808dce9b0322cc6c047818e061e025ddc3291b99224e088889297470fbc5d149bb8aee26ea54ac067216929360308bba8e6700e439949e586ee293214dc31105351f1e18b87c6938702344f248e3957e238a2d3c1a10b4d269633f91c49283250454a493b811642ea47ed0b7127521e64e189a510f223f26d9c05b0fcd2a961ae8fd50325248649085b50b86248a490c9210b7a2a92609c91720112d0e02d849094d32aa443e49c9939229a2121c8b3048635ec548442b81c610aa44ccc1d11320e7a59cc37b183a10044524b1f8c86362232bc6290db2195c31f48db87ae229446d4af587a61b6c2bc857700d52aa62468485183a203c6ce4a658d124252499c9330b7a2bd24efc5bf13bd236e46d802f00d5272659c89c910422aa2531c5cf159501b61eb806d16bd254e13c8c129287250c58f85c312a5297e52f8a6514c5297e2df8a5e941b2d0c6d98a0c94bf16e452f4db38b7e3f824c1c9830b7e43426d0ce7d033e36823b7c31318c5049637c81248427084c3b74d9b891214626c7c80f0dd605bc01a848500051bae2e985930ba6231452346e78dd61b9c5404d8b8bbe0c1a537c5bf202129962da8a6e8d6712b423a45838df61acc37586e714ca160c52d4d899d4a3a5a2c1c5831501361e1e98d8182d63a841cd8d7b891a12144524d739a8e09e413987ae9a8f0e641cf816711491ebe00b88a507351d061bc85f71a8e1ebc3a04d4786f217dc52b83f49a4703b41708d0e873b0dec1ce4d0f8836348a477c0810bad029e0ec88d103f20fec09980a70c46111c4778808929f253c1834c9b824a05c2646c37f0c6131fe06e80f10ac931de0888564963716fc6a34b1992ae3c8a4a7cfcb061124fe49f9183163125064a78b1b0b7a25024a7c5c30b6a253a639c485115131be42f83ba84bf097c3254c698842108c0794c1d82da3072633cc670b2616442438a4698cf15dc4078a47091e1662403c37f100e0fda317c62f0b25282e63389070b7a282a633c5b52369317e10d80f2985708ec07941e1824607825a5c37f082e388c7e94a9d891a2a724afcc2b169616f44af4c2b8b8a16e44a94c278906144260ec15b006924fe2de85b5127d211e2b685f5108d300e44c90ce97fb0de47ca83d304f21d045af8bfb824605c25e7c4e704a5140e23b85490a052d3e3f4893a962f10346f54add841a3f4411f4a679166299a565c16b1166299c2c947578d121d5a563cf371e563b8c76081431e5d217604d885c834716ec0d146a78d4e067c6bd4aa781ba3dd254fc0df01de08f21afc1d706bd2a6654c8a9f09f213dc7054a9f9e2a13f47064a999c1e3c7427d8f16951f38240fc492982d62d7a3ffc929190508760e1821d032d1a860b58dba873b1a841ce400380061ffa53bc0031a1d288e0018a2294db000c6e04a67800636e2529c00317f9291e0018b16922b000c48a43ad80060eb250fc00320d927ee00190c480f7000c03d49e58006471a4cec00321b924ee00190d886bf000c1af48e7800641aa471c003227d236e001912e91ab) (ReplayFast.packedGroup 6 0x1e32389cb3d12d6266c7c68b708dbb001c0418273024a0fc4051827503b6024c36e87cd0d0612242ae8e6a8dbb231400443f1957e076c1f840a3800e1e040928083072a0f4c11d87230dba1c4c4f282470052028c32b841f083a03cc4098fbf11f11c4e003808307a61c8c092827302b6076c389845107fa206c36b887d0efa23a46aa88dc8efb3ed42f484bb1a011c4e07082930886215a36ec08304ea001c3c08125072a04d41e987230b62173c123865707fa3d44488890310f219b65898b3d10ee266a32bc45105260eea092c0070466020c15881248c731574341877c8b87250427145ab8b7a16c443c833396722cf42d58a8c824b001c04182730132076c13a833317fa09e40b88123072a0fec38286e1024a1b84003861506650496336812486670f4c00387230b8611441998ddd23f10cce31c83d30b86001c3918451010609e4139809903b605c4091839504ea19d41068cd7066608ec6ee807b07fa3f6c1238657097612bc7a885bd01b236646d48d9f1b4a45ac6d1466b92822d9c49f46578c722ac40034639800e020c139809903b60f4c2e1872308a209e40b8839504ea3f6c6fb81270dc212fc31086f90f9a18e436e866b0f022ad454c86571619170e1558082869716245908987164a211c55541db95522bd443e4083800e1c8c1e986e11f2a226c2fb86db0daa1b3c36c837b069629a41198c9b00fa03ac1ad808281d7226c1e987c281071b847ca86d9000e1b6c1bd83d30bee226c1a58a690d9e1b541198c9b00fa014c00f8e0d18662a94075844306b20cec1a581350476076c11380f31026133414f87e30a8214e432280830b6e0f144a083a50b86254471b894309fe24fa2e1c5b70a262a642e18e3911ee1c4a2e1c5c31265020e289808291ef2a640bf8b028b7b23d44ad891d186e24aa075c5b107a6226c00385f706963e5436d837b14d204d4003833b13921e04041caa10fce1ab434684e2800f0f4c07583c7154a0e6c00386db0106164c18d85bd05620c9a041c3d301d6001c13a839b078e020c36d85d71af6165a075c8f701d5094e1e985ff1ea2094a47cc2b10999231638184290556031a1dfc6351c1e3e1c35240eb800e03ac1df83d3072a091c462831b11f20f0437189cc91f30a6400348c587a6246400343bf91f2056c07583bf0d9a056c56e88c518052b7606b80e1047d0efe1e983be943f139c43d43bf877e001a47cc5b102b60f4c075800711f21b8c49a89cd87fa1bec4afcb470e3d24d642f891985320eea47cc00707a603ac1dfc395077e107c89b43bf90be0efa075c0eb11ef0f4c0b588998636175c2ff8f23063620865508b468b8b18d4322425d8c6a17ec32c833117e503ae075831b04ba39941fe882106362a822bac89d08e73f6c289425d81d6001c2ba82790df20f4c3708de90e0e326c56e83d3000e0c6c2eb82731a462a942e24253968e3c8a075c099000e09cc1e98af502b62264242859102b60264003827307a622642428af50aea09d413c8ab50df20e5437080eb168e17fc37c8de91c661c1c36e84730c6a094c214869316c23f747848ef505da386a075c70501d60972459c967166e17045ba48b197ce25aa410c82110f335544cb8967166e3e345b54821970e2dc46788b788f6335543d847e796262e045c387ab16791ec65878fcf132d1bfe23d8b3c8b8b0f4c32b886115422a122bac2ab000d138e5b58c25166d01ae20d8cec800f138c2ba86e107a60e7c1cc86d50d9e1b641bd90cf013201ac48c807d0db6132c15284c9098612dc23a85c511660f8c18d8ba3060e33ac00345c58b221f9a271c5c511660f4c1cc86cf219e2a9404c85750dc20e7c36a86d906f601ac48c807d00fe1b6c2fb82a50992130c25b84750636175c2ff84e30cea10bc43080b90b0626b45398a7b14fe17ac66344e3899e0c6c2eb813506c2399c27187b5000d0d8618d85d70172339c1b08dee8b8b0f4c1cc839f219e0264035807d0db61f9c6bd84cb0b2115d615b806b87a60e64867837b06fa0e7c09a806b05761ec42ef8d2305220ea418388b302ce03b407883351a1e07dc70785d70636181c67383610d263f3479d436190f216142b486ff139901ae1e990cf01320d641b0806b1a8e15d4250821f01e516f62ff8b188aeb01ac45983d30732433c552839f01320df42fb837b1a8e059c18d85d706b20d6c14883610db21b6c2ba84290b7a11d425d80068b7b1194266821f143d15d614882df0db2002c33e8575116219147b78ddd10c2160c52e8a8914d61eac54245758db21b6c26684750aea287a165c9ef17122b3c4108a8c80d70f4c2fb839906f60d641ad82df06c20cec86786d9073e41147c7823f06ea110c1488f6f198623e40359143095212bc28982cb0b7a255c47b85c50d2637f44b1914912d517164af86af188e24d22dec513153216f43498b1113822c348a48b128b7b16f42e28b00859721845508e2e80d70f4c1cc85f7073e433c04c83591f1e21447b786db0db20d6c1bd82df06c208fc1ba8cc311f20a44221837d05960c6c44c8d7b00d611d488484cc85970d6c1e9839f208a433c43082cb01b2382a47cc3d30732433c04c833b06f60df436c86db073e16c42eb858f0966226423a84cf11f1330e7b7833b179a19142ba84cf1eda21d426685b111f32a8447c490391ea330c49548f991f2)))) (q (q (ReplayFast.packedGroup 6 0xb92051c00d012635cc04bc4651d42175a006c097157e00340368803000e078407680a30e8107860188379066504965968b3d0a922bf2051c20d014502f651f87f71481025e04b8b550daa09d400686cf017a04943f98d7f11b617542418a48824b025c13a82e9000e109c0068199071202040f08f51129204920f0c00d017a0204003809704ea44ec5aa86d90daa1b6c21386cf0dc219fc61d81e111b60af413785df05760cec1bb8f5106da11dc1f487f706e10fa65648aed1e8e2a221b6c5df08a6175426684750a8e1864675836d23923d143578b3886ef11ac250883c86db3ca475f8ee120963cb2137c36504db1e0451f41e186da0c1a05ec00d012e09d41748007084e06641c480bd1ea2252404081258d2610a47618daf007a01e439f869f04da30541268ee70bbe3bca05ec0970cfe2d5436a80070e4a30e204bc00d024a02f404b800703c1025e3678e2b1016025c46d82730c6a0dda05ec007017a28fc137837195862e04573892f16f909be4248a811aaa2a0a0f0cf510d2625247e4866a817b00340928371000e02f413186430c7e2d9c35886b919b61bec1f486dc817b001c092800d0d9e02f41b8839f073204d41b2837b03c21e042c1826f1b860fa62be847b07d22da466d884914b50fa63728cdb0dea2972137c0810f02182c213819907d22614378871d0a5e08dc154830f04de166c3fb8849166d09be6fa8e9b1b2e0804137459b8c76012c35e859b0b8e1f6436887e10e8601e46c882010bb617f22c1c58309c635543f34781929229043be86e50c561e5c3fb43718ba20dc23bec9a10806101451c46dd90920fa21b8c16506e11b3e13c8c0a812f1c0c1cf839902c21b6c36786d9012d19ae7a8869315da39d454445bd8c8615d65b38cda88372d9c5f58b8486ef19f443d8e1f0bf504967a88007129204921acc845058a223a04bc6e11c5619f46ed400d800e106c00683790bee2d7c13c8bfb1cc215d2006c00d1ea224ac48e88f51946256a006c3770836003413a8a61012e37e40298dd100fa382409a8007084e3d444a4835d0cae2a7c31084eb06b10e763118c38801b001c1ce800d1ea216f2334c96b1aaa259a1cec00708360e7413186690cd63d4436e8759878a16345f489d48dbb1b7442a8b4116b6373c4cc46dd96ba2cf443f899a8cdb215438e466b88360ddc0038427073a098c13c866905622a947fa86570b6212fc31c8aa11222091c42a871d0d1a2fa45764669947e2524894858d080a16da32bcda11e1d0e76003841b073a37e403e868b1ee6467a31cc55d0cfa14622d5c80f14d1106e1bb85cf06e216ac13c827504e6001c15883950df21b8454f863908362aa231cc5cf0b221b4c36b880f223a206c0708639099916fe26185908b570e641bd86db000e0ddc20d8a688b0b2dd42f78b568aeb0de45af8bfb15d505c60b881232201106e06b80e104790fc67a8894887ab1c0c3c743d392921a4c789435995320d644bf4377800e09021accaa31f6e2c12016c379114a10bc016434b8e06121c5e78a748667077457542a986c6467a142cc3d16ce2e1212ed0050b09094e14284cc848f27bc336896a805b1b6450f88a4800f001c11c802c83b71a245bf4179944e0352016cf51168e17fc01683d3085202663498f26805b0f4c01685f716be026420b89348133001c0bc8099063200b41e985f704c62afc0368b5f07aa200c1bc80a307fa106c20c823509c21fa41fd84e9057a076c12387b11221091e37282471aaa260c129877b13b5094e7e78b07156e2be2123c24704a63f3c4ef89c484a7461c8684247961216fc57d409981320f4c0168b5f157e001c036803110060de438180810dc217fc0518217046a3f6c22184e10fd20fec28d84a122e641cc3348f51168e385c6db8871146d076e241857481470de41fa83f705b6062204cc3d3005a076c5af402d800e0f4c04c8faf02a6226c139837712a600b401a829910be028a075c8a31156234c2d988bc805b026444d827307a63ebc1f2802d0cea24d2016c0070132226c07582ab044600b40bc83d31f5e098c1e5870301021b8412383a9046a0ff420e80f3094213a42e28537099a11dc3ac82530dc62c7c4af42478c6a287c32c800b08d6119463f84cc81d7001c1e98099037a3eba051c3c10d96206a04cc0070456001c04083d3013237ac2d8809907a60e7c1318aa1168e24045b38e6c8133001c4a9809911b618d4019808107a6028c13a80eb046a0aac22886751bba06f450f8c771bbe11ac23284cc81d7028c1ca8275000e254c04c88db0e060f4c370870d0556097437c88628147001c04083d301460d6c33f8d8b0575028e09a800712a6026446d80330102028c11a80eb06760d64619822301e6001c0bc89530132236c31a8f950db6128427485c508ea1a1423b82470d5a0c62123caa10695076e0de8006824b2d1c4c240a39f2a1b3c36d800712a6236c31a80330e060204370870d1bb638ac2358465037a133463f808385be002a003c3d30106025c003823b073e09e41e38b5f046602d4139809903b62a94092824701460ff433a89110b7a0c9c19982a91a0e16dc6688940848f098c3358aa0824b16c455080a307fa16aa051c7232199020e003823307a6049436e80070e46020c1ca82470cae0ff413983f1014609d44718fdb1ea2244434984290886) (q (ReplayFast.packedGroup 6 0x9cc1dfc5ab04810e7e146828f01050e760c98faf00190e6e5a98b3116da2dca1ccc57506f90e5637f8b1286fb190435b862b0b0e2cda1bdc8e51062223c422889f110e23321bbcb3116a631644b1436d95b2316456a436193aa1c4a1aacae715da2b443d58ad4869719cc325863509d50b7e14582de867b397c1fb42df80de0ccc01a428b81c210ac40d81911d6d0a2640988f884eb226c00b41ab8c56194a0c9c3c9002d05c655f816d183a19f41a540eda07614a4074c0ed05c2245a04bcf5115e60b0c5464017800e005c7a8869301d2252404b8fc9170d025e00380171ea2003434980e9084e2524214809704ea3b0c174838902e20ad415182b91e063b9c6d78347007a0a2403b4171800e0e245788ae722460ad415c8f030f4636ba074c007002e3d4434980e903260af40b88b8922462e020b8c007002e03a40c982bd06f23d443498171035609b47a88cad22462a2a136d123170906ae5bf91031509064e13a8ab906f2001c60983fb01ba0d5419e830503ea10f20b8cf5115e218c457640e99ea21a4c0748b8715e632a454640e983263d443498f5102e203a483a878681d32bc427f89b8802f005c00380e904ea3d440d589490cfe35545798a8d1f8e2b3a0d5c67f15da2a247e38ac881d3005c00380979ea225240d581711aaa27bc5798a8d07fe2b3a00bc007157e0de41458097002e298c0748a91090a123413988b482e32bb45c38a89107627a200bc007001a0a2c7a882df10ca001c006828b012e3d440d58379157e1b8409a839702ce055c0378171002e09b41b042df93962cf4535883b15a909b6136879885170de4003827505ae334c1aa8c1282e31f2416e828b1825025e1bc8abf0e0600341eb80070dc20abc1518ab9012e13440b6806f0f92203c4d5409795720de437082df02e204d47a8809703560d861b08b870f562c4a1b0c361086611ec57b880486c32bb43d58ad082e305c419bc05b00a618e216fc13506563d4404b82df066e22c487b88b30d1a41d449885c115c50cde3f38589239211ec34689c120ea2b42195c72507a90b7e54282c315cd064e7a88193150a39d4573426d84da1c92154c8170e4908761a189d483b7250c4ea41ab93c606ac5738405150906ae5c08be915cd064e0ed8b80817b25a4344896a812f29ac1618ad4805b18dc037821d0122383a006c02d06f22d7c00680071452025a016c007084e00b47a8842907a500b6006802d07362d640b58399000e04d41318f5106e202f45b38940817b2d9c271402d812e0034116800d0db2206c6b9801f005a003405e867f073e064c15b81f70619064e05e867f0e06025c1be8193000e109c7a8894903560e7432b41ab92920aa205ec00d104a0df40c98007084e02f47a889490356132c26184b7056e0a9456389410b1a16dc1e289d51c2a0d0c83a864d1d9d06ae0038f5112920df40c98427035616c432b82a99c6e27ca0d5c007001a025c41286d9103635cc13680bd1ea225241be8193084e1f9c0d586571e6e078634689668357001c4a4837d0326109c26281ab053e2fda0d5c94905760cec21c8aed14aa24c452f8ad8817b003404b86d9103635cc136882506fa064c00f837b000e109c13780b903c20aa426584c3096e0a9405e81ab1ea225243ac886119ce26b2154c1e105520cd415d402d872a09d41be8a8f005a438405c80db1f8909b6241867d09ce157428840a381e23baa04bc0970bee0ac4006837916aa095c55f8d7304da2f245af8b5912521c1400386e10bae1be4233846d099a31fc0518a13222a10b2136c097001a0de45aa825706f21c1400386e10e4a04942d683f4824b1ed419b8eea814707c41fb4097801a001c1f48125012e028c5e48f510d2619b20aecb351665049600383f0812f003404b84631d4211bc1b680a3000e109c25984af04da3d444a486931e5a3cd479b81250b020c6c0ae8e5884db007c018803304d9025e00380971ea2028c21383d2812f007c0188033014600340038635012e09b62fd85c50cfe0b7c06e80ed01720caa04bc00d08ca028c7508007084e0d8404b8b59140602041b282ab053223e42d8826d0bfe2a845a38f311dca3c0479c8dad23b63cca04bc00d01460d842328ea1000e109c04b88f9099a0e641528365063609b4563436189d231da04bc0970019028e003800d01460db41bb83bf1ae6118c1b0842886ef0034003837707d335cc1dfc8a721610dde21480a300663494237801f0062001c213800d06da00242a086e104de3dbc41e84b70cfe1be415d80b908da0e54547436d812611ac6b943618cfa3b144ca8d730c6a0cce2178a1e8147001c05186e10e4a0f54214432b98ca2a3a137c0dd01be1a9210ec42900de19bc33380e3077d02f636d86d904dd028e00680bd01462d64501837d02ba0ac410e40a3801a02f45ac86d90db6028c25f842904df11d440d8d7283c30cac1b140bd8146003421480bd00fa130c15883990db61b641bd847510361eba05ec1e104de11dc003800d1596109c18d80bd1e1d09be2668537066507860068d810bad028e00680a316b20d940498d7308ca3a84003868504da19b2051c0a316aa1b540038725187219fc21440a3801a024c6b9803303c214f4051826f066731fc352426f801a024c6b9801f068a119475084cf11f213341cf807f056e04d41b041e18ce2) (ReplayFast.packedGroup 6 0xc260859282f30f340bc835b0aea199c18d85d71cc610c42218edb07420eec7878b971d4e04347778c3304161e2a333c1790aea0f3436f84d10cae110c1e68c6e8aeb0a7c0bc435fa31e24120bcc35f02f1134636684d086bf0ff41af45599ea21a4a1afcf510ab1026621485ff168e02620c1c2991c460d7a0bcc3cd02f228041dd885f0cae22620bcc3cd051e199c0bc831b0bae3c3c77d8da71d0603f418a8203030605cc11781f11d4e087c0798023010e146c8bb8e1083073a0c6d383a1064e394c34e8117030505e61e6866705ee05e43368657079a0ea414c8d770046127c2d88701079a15d2336c179079a199c17b828f07520a6432b8d7703ee3e3c413439f9ea22d1a0bcc3cd0cce0bdc75b83a90cae3d442708fd3073e05e2333c3cd10be17fc333831b0bae3c8c729866b92ae286c0a289f08ccf082c0c8812d10be195e80e85928ca33d444b6464f85760644325c02f003609ea321ced50a563b7231fc72314f118d67a8813e86b30d64472463184660c6a30cc22710ad18268df896a8bfb14dc41e44e38aba173c680839b1b96138c30445db920a24dc0b9813f0176375447a45c598c238622e1c4cf0cb116de4cc8149167516b64e5814912d90a5641a82950cbd160e75b83bb0b061962210c37f14b22ab421082850b5718d40ec806f14a602b420a459b92da04f44824589839242722c3c9d912da26d442389d28b070a7c1d443b7876e26ea2bec5930982165a0bcc69302f115d620f8b470912082c17b85910b6218445bc8c4716e915665a38a270e3d09c61c082708a5305a46ff85968a03139428844ff845e03ca271c67d01be13942ac8daa89a31b5c36d8b1c89430094454848f02d21662241c37f14b111d65158d31142d11c60038471057511ce543859084e309c46bc447184c62d9c1c98a2e88df2c6c280446d80b209ea233c639012a07ba129c0df0abe094a139c37f04e5118e70786590a7a01ea22dd1a904fd0ece1d98d550c9d114e048808d061110e6169917080d31c0c034426d815a09b2219c0b109163742173c31f05cd10be0488c96885b00bc1c0828d11bd10ae639899c884f3eec5f18afe8707173c00384891f762bfc6e88a490705108e33e84e7184d106e0578d6887ff02bc6b343eb83b20fea1f4c4e700690f968618a3687af0764707415394de054a144c2891b910f4e5e48bcd05ba00d21e5c90b0fd10e761ce88d0831f2d440c7838707ed0f262e98c66877f0d94131837c873b0b7447e439b8aba1224680887d1ba611c423943998e461b1443e437d94b23ecc6694377988e167c32843718d521ea21b6c70110d224fc6858a0a86c318d450f40258aee009202fc05300bd008e029802286bf0a645df4355811e245214dc0fd0535041e08389c2867b175c68843338cfe334c20a8de1011a02b414487e916561b6403781d915590b7e16b89a50036007c16286d91f022ab2162c283165613aa145c6df12590a2616b837307f2401c29e835e850b19fc16b800a84f31a2448d427587d63ada139c28d0f9109b600d8169151d09761bf8417171a19dc19e40a7911a22a440780350b1e029a063c35b018d093e25d84bf0c4d087629b85431561064e58a8eef1d763bec126845a83132bf404d89ca82e30814394416789b240ac127416192b6135449b40e9a07603a40984017802e2c2a036c06d14d5056e7468b3080db01b453941539c622ca2076cb5b16ee16cc59d406d8b6629fa00bc5b3160500364078f9a800f054c00b889b04f20f247d7813507ca0de455f800d1ea21b8400391130d421eec6b9806d05b20dda036c67d0f3201bc5e484e7107a14dc0fb87f0800f054c00b889b04e60f247d783e506f203b40a980171ea20f9444d827904e6098c1e48faf06f22afc00680070cfa05c40ad806d1c5618d45e4883d04de14dc05a851482b704d45fd83fb07ee0af41fe891104ba0bcc10e858c82af0b5c4ae4153801a054c7a88007002e0f941e483cb1b76226c0b3815704c609cc16f869302b62b3c4f78b811b262e220adc1890d26056c0b08b6704d905860c98403122235541628b8482b72b0c4f18f3d16fd054e7a88153000e09d4131828506e1054e006867d000e005c1f28f51073a056c144815302c200b440d833311b50a2609a83610b86311c3468e371f9a41d41b6415b801a005c1e483e5000e05940ad816d05be09cc44d419395922d9c561418990222b9a006c1930312003449485f71ea20de45aa8b5f026a098c889800706aa09741e289d512820d0c17982bd07ea2d9c1fe8b651ec62d4a12ec25d166e2d9c598400d8512064c7a88007001a36ec44d813507310a260c481931b0107860f0896a848f1dec4f041899ea2064c145837916aa17dc5af895d057a04d413183bf07363d440c9800d051617dc1df837916aa09cc5af80ed12ba0b6c15e813504f2098c55f837d08ee4724123806d0baa08dc0c48c6908461284144424797f6091c87d83f687370df48e48b6707350efe0c9828b0bee001c1398279157e3e9c1df418986f22d7c4ae818919d90df61be8b0d13223f3c4f1428b87a609d47a8828b19c6098c2ba83d687a73d441458193001a0f941bd839d000e05940b683d287af106c671428b873a04d414580071ea209d41ccc26307320dc2145c193001a0e740b2816d02b6001c14583d384ea))) (q (ReplayFast.packedGroup 6 0xd5661780a105d20bb475689731d950c9e3b28e3c852b18b414a42c783f20af47584133953e1a2c51182c702650c262018326860b15e4529426f85a60b7416c40f184de2b2418283fd01e22bb42028a8906fe0fdc0e2862916d50c16078843715d909be0788b3f15d903c63338ac90c5e186413782ad0b5a2a2407886930de21612156ca5905ae401c1b9836107f214f47b7835484df09bc078c0f1132e001c3228a2e84df18bc3338ac90c3203c40df8b85170e2c3c5ba8b9f16d506fe33f82d7200e0dcc29e826f1ede253a078c619170e199c564862f0b5a193c06e80f1059e0d5c1fc836f04662c3c2b28b7516d6152411581f103e6259c5a881bf060a0c245c288810752135474882ad1cb6066c6da464f843e193a334c681113a0ffc4a2464f8c32199c564862f0c9e2e1433f8a5905ae1b64005464f8c9e08cc5c38b750ff22daa327c619170e199c564862f0b5a2a2446e84cf06e62e145b584d5161e05041f38b750de217b4876461996fa199c56484190c5e193c33f82d70c3241ec005464f8b5a2a2437883fd0c9d199e31785ad1512199c5b58007145e19a44b38b1716ea0a2c88f8b368cd32dac2d68a89162e08e45ba46678b5a36cc544464f8d261c72322c5ad151220ac11c89668c7f1a4c38d462f93d2001c51785ad15123f5c5be45ad8b5a08ac4b3862f16ea2dac7d68b568c5f08cc2d64629a07e2d5a2d6c5ad1592265c5b5884716ad1866131835b0f2516162c2871a8bb7356c33045ad8312001c5ab8b850e0a23740218b87047229945ba45838b1a135c1e2457d800e23c220ec53518bd0db600e916881130224420425f9ea22a3211ac18904ad038600387030472010c0708189146236540c480e1046600640038239005205bc0498091083a08d433e8f5104be191436b8d9d10b60db446b425f81ca1a9211ac0e501261a9412f40e184720f34003870300860244014809301c206442c141898e060dfc6c18007031208e402141898bb63d4420b83cd0afa46cc1d485ad1fa608241bf8d83000e07145c682dd046a1a14137823f031204c43754189944e062438d4235879a105c2be83a9017608d22d6c0bb079a2e3416d91b30b5a08d611a85fa8b5b01f413785ac8afb3f4c20b857c8b7b2c3c6238b128b5b19f46d541898b7a07ac0c485ad1a8628222ded0d10bde262a2d6c1e90136161e2d689a2846b1b2c5a540bb8c32176c2de8fd306fe360c2c387230c0a0f340038b8d05b646cc38188e7008608d451184e501763d445a38ebd1e423bf470982f1075d186622785868b7b16f42edc37f1b06001c381822b008516f620b85bd05323b222dece211fa5161e2c383cd082e1144115829f1cc5161e20b83cd1fa611442bece21053e3b22246c169101d11c67a486fc88db17045624017802e2bf2216c06701161494856441f862632c21ddc70d0a310ed604680930a290ece02e835086db20b42de435184b2001c13d43278d1241f439085dd1a750bde134800713e908ee2e78afe843b15746cd419381f236fa0c1c51d09ee1d52086c76b204a16a429589710eb5036607982c7041a0bda03ec5370d49010e0bc80d90326060c06c8179021a01f420e841f10260adc1198f51079a10c41d0813f1c7a391472883130202010c17483490f4a2ecc65882b11c69010e1e68e451c7a404c002831307420ac471a8043196101f608680d902f20adc03e8723079a290c03f8233016a0ea426484cb096e130c6b78f510bb604fc7288e531c9a392c3e98004821b060c06c8179021a110c0bc80d90306043420e841f10260ff41e68e630c1608cc1d98d851ca20d4411d80d9079a05e40c1810d07fa08cc1d9860b1b0a107420f88131ca20d447298941181a1344731821d064e0ed44ea862908e20ddc5a943519c8a03f471e84bf0966392c726803f23b2147c72b890d238213dc727410d879a10c411983bb172e0d441b68635074238f47248e2d021a39021b6c723079a290c7318c33005e18621a8c723079a290c1dd82270c9d060e06c81790306064e119817283070a941e68183082e23640c98233064e3d4410e423b9ca624840ef8a0a843b04fc49581df1225064e1478183083e0f347a884431026182c2188233027e394409f8e451b0a0a6425f84b31c6a392c726803d0566147c486874509ee1e9c72783512382395a0c1c18303261c8c1e68a4306d9064e119828f027e0a7c1e68e53044e39144098c2b1ca208744ea86a91cad060e2d88701079a08cc09f8d85053e01841e68e49181a1c8c521823b051e10c411383a91c8a03cc30a861701fa146c32e8e551c82081c8a782991c6903661e681790e461b7c2e78233085a060c2688fbb0c5e05bc017812107760ff420e841f102630ac2218d01043a14fc2df85cf093e0aec236828b1ea219a434980d91b51060e15283cd02f20a3c14685cf046610b436f8723086212341fe841f082e2364409844320e6008c6eb81830532138c33a8f510d0619540c986690d4e161a246c29f0c7d10b66ce8dd30d9a15e4246842d1b1d05e61e683a102f215f418d85d70cce04d48a281730242048c0f28e831d4e17fc7918a1b03be12dc3f58a4e8ccf0f342be85d70636394c18d83cd0bae17fc3358f228afb0f340bc86df0afa13442dfc4cb0b7d15f615281788aeb1b7c03e8575051a13442be4575901e) (q (ReplayFast.packedGroup 6 0x17ce2c585be8b93163c76984fd090116162df8d988b07464427b84570aeb314c39f4555898a3b6a06fc0c30bfe037a240c49f1bf50ece4a685c8873312bc76a43478b4a0d068dc8a9285fb0bf40de84af1db60bf42bd80c31daa069c73485a51eca3b7408687d906033d442e442fd81863d9406fc9571db9030e06f8d9901860eca113c007008606520cec17302de049c2c840c38186131476c40df8186132476c40cf89923662061c19d01be066406d8ca5194e0d0417e82a11b320d1c0cc80db033a0d0417e823d044e030c06787230862329c65280df05420ba47b3830306023b34888866a85fb067406f819905fa040c8098383000e18d40b98e3c85fb082c734819d01be06646538d991c4a066c3118e3d093e3f6c3f985cf02e5089e1a0819d01be066406d8ca5194e089c1508d9905fa0d1e7ed8ff51c7a006c0cd81911cd10bf66538ca501b6066406f819d0682089c1508d9901fe1c8c21883991daa147c03383031ece3ab417e830109010a8608182a120250d060ce83991daa019c06f819901b608fc12081fb0412083c10684311d3e3b7476880870682404c43682e911e63b321a0c3991daa036c0cc819d047e082c73482091d3e021c0fd8f8f048237c403380df194e36640cd8e3d093e230c27a8ecd0f8e1a9476f419d87323b5428f806701be066406d8ca5194e07dc0f98e3d1d3e06746cc819b034200ec7348edb04160d1c122855509e6065426883408aab0804289c5ff1db913ce2188d9901fe021c6528ca709e641cc45b8ed11d9a0c5490144f380ae036c3bc850f1d5a308c5ca82fd09033b348a78eca868f037c0fb8e3d033a36640d08edb01fe07cc74f83991daa147c03380db194a329c30b86231dba1c4410083471da6015c3bc850f172a02e43358ecd05fa1cc46df8eca868f037c0f98e9f03ee38f40ce8d9903423b6c30b8edd0402182c0cd8e69041600ec1cc8119010e3b5422a80ff0a3e01dc857890d149a1d1c18784f7137a1c5c4138ed70aaa14f43478ede833b037c0fb8e3d09020d1c734819d094f132c76d44818466037c0fb8e3d03e63a7c08c808703ca0e6476a84c30996166476d8ccb02a10d1e265834682a3019c26182b11da63ab422a80490b022a5c3de86c91fd21a44240826702a10d1e76d80df033228d410581f31d3e07dc1cc8ed5011a329465381950aea163426182b71da63b340ed83470d520cfc76f85830e763b7430e806908510146388850f00a10e6625b80df09e638f47ed805303ee127c6cc84a70332036c289820b10de3ddc1cc823e8a2736642598e2489e736640d084b31db5129e06f80db194a329c2538e3d034218a2253c199093e07dc2878f670416129c71244db89863b4a17dc4c31b31037e06f8ed309860bea230c0fb1bda027a17dcd9905f60ece76d8e250342217c71e42fb81be0b8625f8ed281bf37ec27e804508ee151c1d982e101be0bec0498ed70a26115c23e80070af600a400c8199109605d40a28e3c85f70cec6cc806109fa011407d808503320c9c159890d0e7e1d1c398860b217a1c5c3ee84f30aa207941748461177607ec76887730d59037e1d98d991bf61c5406f42e1876636647668dfb0c9e13f43a687cb0faa13cc05082fb05d20bb47568edf1d9609644b9833105c23b5c32a91fe87cb033473443b39bf6132c25b8edb0fa63b52193c5230a423b7c46a8edc832713f43a84111800e05ca07ac00702e9037e3a38a3681bb13f48a887dc81b718bc0858d9903263b6c06d832707663b4c26d80d701be03d406e88511d9a042c6cc81111db22a4c617873d0e8e0ba417882ed0e561c5c7568ecb0ee2295c76f86550ce22ba476b43b389b6035c06f80f501ba2144766810b1b320f941d98c2e89db147476b4327833238940d0832687cb042c6cc81931db6066471281a107ca38f226dc4f501ea044476c84f91dae13f48ad8ed287cb036c3b2419381ea037c0f140f582223b6476e81930c1a3b6c07a831189663b5207ac0db01ba037c0888ed91dba209c6fd810b1b3200e40878ecd06223b5c1f2854901ea3b7c18b8c631db213f47698ecd07670ba417882ed1d5a0ecc76543e586223b5c06d80dd01be044476c88271bf602140858d9900c2043c76683e505d20bc41768ead1d9625cc76f85f30f8d0f9606d80dd01be209c6fd810b1b320f94279431182223b640878ecd01b6037406f88271bf6042c6cc852108b213e41888d390e9a1d24854872b211a17ac26d431182223b6427c80dd05d20bc41768ead1d96295c32a84dd0c9e1f2a0c9cedd0c323b540828dfb0216064c2c28ed68327042c6cc80390c8a044476c8521121a03d60878ecd02163664042806702223b6429080f501be036c27a84fd0cda3b4c7658465062213b432a81930f36275c3cf873121c6219c54982011cd206644298e9e83270bb4188806705922eac1248ead13f6193c0c98201040a3a7c0948e688cdb13d427e8dc708ca3b4a322cedf0c8a021403381111db2148407a83171b721f543e887310e5a1ddc08582051d3e36647348a9303322e5a335cd9923ce3ab2333d1431dad193e3988a368c8b043c76646198c3218be0828dfa8c53129c76d461982223b6476e85210216366401c890d09fa16b62548ed28b0b366401c81111db214848ca41b59d3e06d473443a986a23b2a1abcd291d3d) (ReplayFast.packedGroup 6 0x38f40208ed91db63b5c27c845b1b3203ec04f87530e2e14742a785b313ce12ac76a41b5897e064e76c8ed30fba1d3439780c3111236640078e3d0082064c76d81b5029607c425a8ed483e31f743a687b721521d2427e808500ce11540d9847f0cf6099c5b341b5801e38f408b81190369064e3ee874d0e5e03ec2c087b90022064a0eac00f1c7a0104061845b09ea3db20d4c51f09fa11820d3cd991d5a030c1d88ecc830702140078e3d0186036c08b8205176e0c3c5114127801e38f474f81e71b3203dc0618ed31112169c2aa8ed88223003c71e81190186180c76980f59422441c3dc40dd8bba0742027c4a9009d01ae8c890fd0305013e7698ed90c16030c25b804e80b73b4c76c860b0186013e6cc91910e8e1c5c30c400f8b1e037476981111db6003c061804f02463a7c0358d99007e03d476c81210e7a1dac6e2805a81eb01ac6cc804f034e3b5406e8ed301ea148c6968ede80d7013c08880dd024e164417d404f81ba3b4c088806b001e036c6528ca703523b7430e820f0c363b640ea804f1b3207c407a8dfb0a46416421e8edf0fe60c0c53b91a508e6017a027c04f0372001c0b741a989c23a7c0888edb00d6003c30580c30b4237143ba8f8b0e4e1d0c2e3857b05c20374769806b001e030c06d8ca723222a4c76c8dfb0c4a416421e87f32271069e06e81111db601ac007860b0186069c2bd8591024e217c73485a522b21f643b5810d09360d5c76e41a7835201ac007811101ba124c2ae81a7099906a606d806b087a37ec0d48ed90926003c42f8e6904aa186c321425582223b6c06e8ed3001e182c06185a50fca1f0436881bd9ea2172a0d4c1111db60374769806b001e182c28f81d501f603d42a78d990faa06a485490991cd1037606e84bb1db103762548ed500d6030c06d81bd01ba1f5439882551dae0bf46fd8a9305c10bf6284843c81bb12a476a81111db6003c30580c30986366406e8dfb15261d0c3688f510b92172a17dc06b034d09560888edb2152172484641bd822201ac06d81bd08ca009476b89f71bf613e40f882fa837b15ec76a84c31b3203fc0de80ff02223b6c28f800f0c1603742a78dfb09ea162a0f8c0c315261d1c38b873f217a03dc007860b0a9e148c28e8edf1dae024c1aa83271d99037603589b31db2036c21e800f0c1603fc06e41bd837a1f52088c00f0b9e01ac2ea811081eb01ac007860b018607548c890fd0ea901ae03580f481bb13d428484ed0a9d01ae06e806b1da6079400781f1044208cc74f858f018607f412a861b0c423b7476d8dc50eda40cc8b185dd0c063b5a12acd9901ee01840428ed904aa073c28f84a91da909566cc80c30e7a2a4a0e7c1fd01861dac01b872d0cf2073c187840b07420f742128ed081bb136c035c06b019f03ec07b80cf1db101ae0f2800f0c1601ac76d8255098e12d476c8ed50a3e037212ac1e50186366444486211db101ae2c7806b0b4a168476a8edd0a7e09520bbc4af1db101ae007804503ca05dc3e0874f00d6027c76a84f509f63db476b417781863e2c24d81f11d3d01ae84c8a111db2016e30d8edc801f030c02d806b1da6003c0bb81e505fa13d42838dfb008a033c22dca9301ee221217ec05b001e14c406d856484ff283423a4177801e016c06d81770a0e10f20bbc27f02ee0b866cc81a7810204420bbc06b1da6016c2578ed51bf6030c549873d204a131476d8a111dba1cfc85e800f0a62036c0bb8ead0aca13d461780a112b23b34107885882ef016c061800f0a6209fc06d8059000e05dc2b2802f09ea09ec1748c2e801f016c2aa827f001e06a46cc8ed700b6030c2578ed5034e37ec1a0859f1dba14d410c8600834f07dc029827f1eee003e76b805b018639a426284af09923b6c76a8d990b4a0d048468dfb0f823e2c24d8e9f0412003a090cd99018601e207ac1f71bf501ae25d805b84fe0b84769805b00d604840d380f480d739a476c806b1db60b8476982fd1daa1694261845b1b3112062a180f285fb0b842d64185a04a1dac24c801103090b8617e85ff1dba01ac76d8ed905c239a42d0860d018637147c58743232236640dc894a85c309fc06d81a7041606a411f84811b3106a6090804f035203d20decd9901861e12035c1bd00d5075606d84f509fa10f46fd406b9db20b8403584cb1b3101ae13f80c301b6018407f91910e7a1dac01b8481053a05cc120823f1dba07ec1058209041a14847348e9f00d63b4424d811b0cf21ddc20589270bd60752240c0c303ca07dc4448dfa88b7030c5c88f8b09360bf62708e9e84ff09fc76d82fd1db215ec2408ed30aea3b54266858508b617cc6fd45858b4a16140d48e688aeb030c25b8d9923221d1c38b85750c33060c33345f384fe12047698edb05fa3b642bd80c30be63b5425b8d9923221d0c36885750b8d17ce2408ed304fe3b6c17e8ed90af6030c2498a97099a1f0436885c70c1a3b740dc820f03ee45e2240c27f1db60bf476c857b0912121426184a91b323b54240858b8b1617262d2858f90be39a22c5c0c315261d0c36883410b8e3b5c30691211db9116e54b804509fa116a2c2c59f0b4a3b748788e688aeb18347cc8edc84ff0bf476c857b0b1e162c769857509ea1614061803f23221cfc364827f062115d62c78ed305fa3b642bd80c309663b5422a85c90be6366401f85752321))))) (q (q (q (ReplayFast.packedGroup 6 0x1d427981cf0e79004e00984c500263b6418880c3003e3b4c02e8d9923221d1c38b873d204a1cc407f806100b637ec00981b3010a39a4066804d0416006c74f80870112080476e853b03c5022628f809301b642b418780f30a7a3b7c044868f062e3b2c3ae8ecd09ea301a042c51f0026018c061801f1da601746cc91910e7a1dac39880ff00c2036c3ad8edd0c2e18141d68e9f061e021c0fe90ac80c7003c71e8115022e0f9202ec4cb0025016e0078013003e38f402d8e9f03ce0044263812680b70214009800f1c7a030c0268e69022e034476e820500b6239c187805d1daa190c2d480cf176d0176256801280b7004c0268e6901a23b74102800f1c7a045c0318085003e3b4c02480c301b63b6407d805b0a423b5429c8a23096a0c3c826812080b7147c027c75b0b521dd43e287e4809b04a4066401f897e004e02d805d002612ac7694013809a079402e846b0a72004c74f801f1dba08040078e3d023202ec6fd8edb018616043dc87610ed200dc39381d109d6141c76c860d0bea171a026c05d017637ec02d804d003e3b7476d800f1c7a030c06d80b70a0e142476c8ed30c1a160405c85c70b42013c7bd8e6881731834290804d01b602dc27a800f1c7a1f6439a876b0faa28542a78e6902022494766405d817637ec02d804d003e3b7476d800f1c7a036c76a859f00ba02dc27a85070a123b647698a97235241c202ec01f1dba3b6c76a805b001e38f40098e9f0232030c0f280f509b5016e00f8edd00263a7c05d8dfb1db6133c02e8ed9095e3b5402a81e5022101562cf800f1c7a030c4d98f511da616041d98a10803f003c71e80bb1bf63b6c061805509ea141c2848ed91da6007c6cc91910e7e1b248388ed500b617fa00fc055017637ec00f80b30a123b4c2838ed909ea3b6c049800f1c7a329c25b8ed520e21ecc81290991cd208640d682271f05007e00780bb1bf601542848ed301b638f40098e9f023213d42838ed9003e02d40f280c31db61ee40e38743232236643b4871520e212dc76a401f801e38f476d80c3003e01346cc91910e7e1b2483887e31da9015629d80bb1bf6036c02a905f017101560078e3d017e3b4c02480131d3e046404380bb1bf6030c06d82e90182007c026805521d23664756865500c20eb418782d11d960934164879b0e621a648c8845507323b62060c0bf1da614ec0078e3d00263a7c08c80bb1bf63b6c06180db016e07943dc8761110219fc32a81e50a763a7c04980db075a0b4476587ef1da21f7c1a540bf8a7602ec6fd80db194a308c8a08069041e18743034013817637ec04980db021a3b6405f8edd0a760854079830f002607946949017003600c409780b7016a3e1452c84f505d21f7c1948edf1d9a148c1b84013821a3b6476d80bb1bf602fc76e853b115e3b4c0078e3d0b02012410a80db012603cc06180c11cd2045c3dc87610ed23574812871521323b547b68f9709ea11f400980cb03e632ea065c655061e0f7416d82cd1d95030605d8dfb017e3b740f99088817f02ec6fd81f3017e02ec6fd84cf021a3b6402e8edb001e38f406181030a123b4c2cc8581010223aa05fc0bb1bf6133c0868ed900ba3b6c3068521001e38f406181e5020613d42848ed30b0202fc2a787d50e6a3d442e640bf821a3b6476d80bb1bf60794267805d02061424769800f1c7a012427a90130c1a14840e280c3018202fc0808ecd01960be45288e691d963ab42d0824d02e215cc2f3405d9b3203fc02e410d817637ec0f9906481773b6c0078e3d021a366407b80bb1d3e079c2d380110c063b4a05dc10d099e02ec76e8f65099e043405d8edd1db6060c76a853b002207948448f7f029639a20c1c4cf021a02ec76e820f01b60eb429d8d990126003c23581831d3e3e5c7b2801103ca04c40ee90172112006c09782db03862d3c0994183801e38f40f381d4821b0434258810d095614e404a8edb001e38f476c801103ca079c74f80cb1cd2060c76e8f6d1f2e18e47bf418381f614842d08182821b132476a8edb001e38f40618ed9002207940f38e9f019639a40a586051dba1834086414b81863294305810d1dba1874694803122420f547c2410d8b4a04343ec81bc819742247c18ab11ef502ee6cc80f700bb3b6c76b800f1c7a366401d80c300ba3b64306852100ea1cf43a18747204a1b4438b854f09ea032c05d8ed314223db476a40cba04a183476b80c30a7214f476a8edf0b3e127432486fd0b9502ee76d805d1db218346cc85210186003c71e803b00ea1d1c38b854f09ea21d202ecedb001e38f46cc803b018601d439e902509763b4c5088398808346e403a401180823b3412a8d990326004402e80c30e960ba417683a880830aac008c25500223664061874a8023069c6cc800f1c7a02ec08b8e6902323a7c1088011022a3b6407d8041012a030c06d895910b201d439e873f204a42f45ef8ed70a7214ec76a8edd0196167c0668eda8177064c0078e3d0082025404280c301b606d476d81f108ca09546cc806108b62a4c3a584f50e7a1cfc1748fe9029a052c2bd857f07120b8476a827d1d5a069c4ac838b04d20994192867b06c61174248801d1a2630cc05d82fb0dce1af217dc96304562642170c4a903250956261819283e306d476c80fb001e38f402080c31dae13e404f874d0e5e05340c980c3001e) (q (ReplayFast.packedGroup 6 0x83c24041619ea2274a0a9c549210d0546512882912b5053e00380e68297077c0604133800e032a098cdb1025f3fcc078412d8262164a095c1d906c201bc33e88fd042619ca05bc0b703e62a7a093c00707b50486495905d124504460ce8598821b10d43c8833b04c6435c18341038f12120a07dc5ed0e4102de10480b680b7360c02d40f581f62f7a076c18904b903a631b827281cf3d4451940df8db603a2022c0450351036e01e80e7083d03461e68a42819f0ab40df40cb9ea228aa061c4890aba138c7ed83ba81832b0482e8aae817f100c57940bb93da1a1c4f740b9920a268c0a289ca816f07cc53340b5956624ac0bf8a448113378c5a6405580aa26b2042c9a9170101d655a85d312b62ad42e985cf12c225ac4aa856d0bd616c42f0860f099e151c30484890a2219f4532896880d7268c4e585871a69018e0b0896880bb26d420189b880b71fa41fa40578e221b1c1fa405585ee2a12028c2cf0cd1013e3448294809b0d7488c859680830b3c20c83f880633d6405a8f79039500a60e29076803f014c09181f502dd006e484905d1225004e05982c70f59004607e8bab007a11a2007c15301d9000600085ad001e38f400d8edb0b02030c0088d9900263b5c000803b0b0605da00dc4b30001004625b8001801e38f406180010036004400f81ad097a3b4c2638edb0b32160449c401f9b32003c71e803b0036004c76b8ed5018646ea008c01b1daa004c76b800f1c7a030c76c908d0f8a1d1c0088d990076291a008c0131dae006c76a801f001e38f40f280111bf607cc74f81191db2022c26581511db5007e00d80011daa004c76b800f1c7a030c00f8ed900523dec6cc803b01fe0102014c01f1db2006c000820b1daa004c76b80db194a329c3058029035a0a846fd80fb09f23dc2014c01f1db2004c76b8ed50a4a00c46cc401f8036000476a80131dae003c71e80c3003e182c3108edb00520d140d68d99068237ec84689b30f823b4c3688bc48053007c3108001194a329c014801f0c363b743108edb0036000476a80131dae030c0d68d99068201546fd401f8036000410580131dae3b540078e3d0186036c7bd823f1b3206c476d83411bf642344d987c11da61b442c08300803700041058ed5003e3b6c2cf8edd009a006c7b08ed880373b5400f8edb0002006c0268f7b1b32003c71e803b041616742d180131dae116429280670116030c07f803100ea16cc39e873f204a3fa48ab804f032e045433d8051029d013e76a801f1db6000400d804d1ef636640098ed70186003c71e803b01fe01d439e873f217a1cac29280310b72167c76e804f1da6036c105823f08b2062c02b8dfb130213d426e86550131015e000820b00263b5c0078e3d17b6077474f404d9daa007c76d859f1dba006c000820b00263b5c2928ca5194e182c30d8ed9006236640d6819500531344014403180263b5c0078e3d018600ec07f806b00ea3b4c3a387170a9e13d427c89811bf500a600785931db6082c71e80c301b608f40ca8b971fa60f1c74f813f11da15840e48920803f006c000820b001e036c65380cd036200a4096812b044e04ca00dc00100263b5c0078e3d0186079400f8d990076006c0d88063009a3a7c06f86170c423b7476c82010bba03fc755401b803e36640f280011daa3b6c2cf8edd0062006c877822d0002082c76a805d1ec237ec76c8057009e3b4a018c01f1daa3b6c2cf8edd0062016a02ec00104163d84008405b9daa3b6c2cf851280a318cc1b586bc80630794000820b001e3294653822d0c3618740ca81910022133426880311bf6195c388850f0921007e0f2800104163b540078ca5194e06b40ca819109a23ebc0148031008628d46ce84cb1db6167c76e861d1126007c00880511bf5007e76d80010416064408a80131dae3b5422c80670116003c71e80c31da601243dc8581038e23e44a389070d363ab4133893e80033b54734801f000216942534001800239a40098ed71daa42340078e3d022e004c76b84590a4a030c06d87bd0f8240a47c584dd030e1d6c24d919d07423b7474f8ed1011e1f7c3b181cc803f39a476a80131dae003c71e80c31b3200ec00f805b2119007e6cc80011cd23b542d485a51dba3b6c30b820f001e38f401d80131dae3b5422c85250186131476c80ff00ea1cf43a390250e561c5c8ab84dd003e1542027c20f00263b5c29280c3232203fc39e874713621cac38b8ae91c02007e34390631dbd00060078e3d1cd2045c0098ed71daa149406180011db2007c769804f1eca3b7202dc7c10f8a3e2c3a388911691007e73480011db23b5400f8dfb00b612f46cc405b80263b5c06184b9068e3b6a00fce6900023b6427a80131dae3b54292800f1c7a030c6528ca7136607cc74f81fd003e3b3425e8d99007603f402d84b91db5016e2d28075030a1cf200fc0570a1a22dc7b59117097e12f40e1400189ea003c71e811700263b5c76a845900ce022c06180db09f213dc6fd8ed300ae2604611896f03ca3a7c0fe801f01fe04046cc8ecd09820be417f8edb1d963ab42d28001049a1f5a00fc1fd001e38f408b8ed500263b5c00f876d15de40cc21681d1061e177476e820f104e150c76f8317063a3b3417c8eca803f07f40078e3d022e004c76b8ed50a4a019c04580c316921d6c2d28edd1db6083c2608d990076) (ReplayFast.packedGroup 6 0x1cf4812823d05360c8c10c81ad05463452050c4af098a024425d81b118fe01f406680a101fa0a7a050c0190589015e04880190e1e015c18683070212142c50c80cd0d7e3d9421480910032155c257824d01420aac07e829719f502864f5825b0bbe0a8c0c6880680af13d43858f6501221b1c360870f0aae039402b83f70fb6157c25d84af098a06c40508c1f0499028600c86df014233946748cf319ee33ec296859f074e36f2050c0fd00ee1cf439f9025217a08f414d8315035a325407e80a117e2056c50c80cd0ced06b6103852f04b903963618f650aae1c3c072883d1432141432a84f50122006425784c5056a0adc7378673066a06b4162c39f19ed06b636f81ad1732324c63a8bd1074e1e0c63841ad835a2e2c0088bd8856f00643ed8cfb193206b45fa42b583621b0c38786850ce6197414b82ad062e0862156cbb1176a2e640a18b9c843303dc03b873d0e62409411e82ad1aa632ac2978218855b018429691d90422081c65c4297803233946748c790286328207bc01901fa03dc5ee40e59eca006421480e5052e0cb41728249097612bc12682ab01fa33946748cfb0ebe3282155c429012212ec25784c503620a7e03b873d204a156414dcd571ae235145088d74852f10a42a3801906720a3c7a882cb04f7421c07840e58aae0b8c2af8f650852024406b8547003203cc0fd84bb095e13140d8824d01ca156467d424d885215645e340e581fa01dc39e9025047a03946428c871926284464a423d9a3a34846958a111a5d039607e831504ba0394666852b19a9039607e80770e8a1e9c14d86ab052d035e38780d701ca038c0e6856509763b120e6c6c71b06006421786df0e1e1b8415682c51ea20dea0dcc26913f906c60158bb100962e620d6c6df00321c3c04a82f101420c343a68731146e2f0487b824717520f4442640cd8d861c3c2fe85fa81230abc04884bb1a05024e189900120a5024600c84af19ba2ea4682803f20a6131439e8d11204a28447b28d14805700fc01e8c8480331c3c066801905560c2a00cc2b5019a024438786c3012619643638d83011a006401586e104f633145f08c7d06b20bbc7e0883e82b735d465c91d91aa5043e6c4815a819b06b406681990d7e1b1c36f82b501020a7c1558ba9000231f4125803d00f21cf481b810f19fe137c0898c350362217c5d38d11039a0fdc3be85b51291043e08786c3065220bc10690d3117e0e845958cb108520c8468c41ad819a08e422485ff073e34520cfc1ad096e132c0dc8c351a0a34442d281cc819b03340cf8449034d067e087823d056a0bca066c10f056e0bb415a829f05560bcc5d4800118fa09140668d11033e03fe7a88062819b00f425984c5097e185c1688d051a1a340c68a85a901fe115461a824d022a03320cfc70b0e1e067c0d08c3510be05da176c6df08920bb2179c20f1a2a069c110839e85db08cc318833c85cf009c60841a78e161b7c38786e1034d0b8621486931a310b4626284bf0966341468685331a0509565ce8bb50c9a2f1a0d5c68d0dda1c74355871b040e06ac356831f04a90b3607c82f106910b261518d10858f0e1470242c5845a23fa156c55d07690a865ad85b716d9005e2378016852b2b0c13489f884fb1934000420d841a271a139cf5101e109be7a88ad4842b085465f4087810e3e72136c0871529032604380c884cb021c80f425d810e42ba12ac087219509360438964847f021c60d4219810e305a10ac0870d210846043872c8413021c8564015810e00520fec087069d07c60438fe4839b073468841e396ba135c4e941e187b2018a0eac0390edd07460da8596839f073c17782f11981073e63a82ed18f1073640f8c0c8393196c1cb87be8243001c021400f86321a1c007406392c6021c4b580070036018c40a80f103c2355431586ed210e194c623906705ce1ab205ec47b13121902031c96b00c6072426b890480c7258c090896900c602f47fc41c9824225a4340875712c5065e35a83650d7205f623c8b9b16810486078817d126e001c0cb81211032258c5b387f70f56098c1af8477128e01d416f81b50b21065e003801b0f220d7c33f810d880604320bec17d167e04820bec96b032e19f44ad817d128e07240e689051d320dba0e6cbe907fa0fe41fa81c50db2170c51d41c9800e0af416b890506860d7c179417d92c619f40be84310e4a07244828343000e0d7c36f81970cfa1c0c00d88190ece24740e6826f1eba128430f903d101d07361bf881c8393065c16b87ad06c2098c003801b10320c146a64197800e006c40c81c9128e25ac078896309ae2d9c4828263032e0df20e4c8f5000e006c4b18fe7120a071e62e83bf1aa1004e09a8012837b01d457f40879ea2021a0cbc6db06ca0e3c09a89bb08022232045c5cf0855021e4658087011606f2016c0ad0166076416b8cd3032e00b42e241bd837a179a0dfcb2b0cfe0b5c1e541bd8ada22ea0dac6d70af215dc0cb82c504da00d20d9c3cd01d9061e33e85110a3202bc0c341a9983230243548c20834f05cc31a8176833b010c00c8c908297052c06540e38122024c07180e51af9065e019867f032b18dc0ca4185812206120cac2d50309064e5428b7316ca2c5c5614191806a22348bd418781260fa20c2c673196a19620c1c43904ad05de6068c0f0e2105c62cd89a282df))) (q (ReplayFast.packedGroup 6 0x10dc5b383fd145a0ef43b38a8480b33d4457940458dbe1b840b9837503ee2f2c0898be4807b1b7c3708bd501a6300201cc0450032003c00d919b013e020c0508059005601dc6318745062a1e9c21b835280571b84015803b007200f425f8bff00fa2f4202cc6e105d203347a88b8113520162066c6e101ce31c41348b811f822dea050c2af0089024e01c8bd3146d016637080e7170201640508fd70125028601d8c9e80b32d9c5c040458dc2039c00c800f0036466c04f80830576000418980450332443c3a287a7069a0ba47a88b8101ca09247eb918a808b1c2c387804502ee3d4450e40458dbe1b8402c817502e6192c0fb82e903aa2f8200dc0a1171e03e400d86df008a12cc0ed8bc0808b003c5de80cd1762006c0508b8f0dbe1b840b981e5176a01140fb8b8a8143006c06b85b101422a8450e40a18142035e00d80cd17621b7c5e08581010f3d4459e40499ea2356200dc0cd176204045c780490036003c5de80d7177213dc22b8083173a01945d482af038206bc5cc8bc11726092c2c08117010d040600d80f983762ea200dc00f177a03345d880d7177213dc22b851d0e1e144404f8083173a0c4c0808ba9055e06c45cc801b01f22e3a00dc24b00ca1b7c370813713fe281400d91b7140e04e410a82650826389a09bc0ff028a04dc04340f99732003c5de80cd17622ee427b84570e1e144404f810100321b7c3708173093e07941868b8b0ea20bc44e088fb21ca267a06bc00f019a370406b80a1801e46b400c8083057603345d884b301422ed206bc0d7013e003c5de86a9178e33ac5d091ad17320bac00c808305762e743ce83a1010a059a06bd1ad1732027c0078bbd0d522f1c6758ba1020210c4042877e819b46b400789cf013e020c00c86c10dbe0aec25f84a917822ed4066825501ae03e40a685a50286076c5c983430416089c2c6414d97821b8440f807d171d050e00c86df0e1e16942cf83c517262f0c082820b022b29dc18340f9978200645cc809f0dbe1c3c1868b8b05e20f1206bc083003212a45da84bf05762f0406b881f03762e3a06bcbc10b4a06bc5c940cd810612a45da8b9d1732092c04f91af1bca1e545c587c50199027e007801919de2e948cd80831942027c06b8cdd037603fa06bc0191812003c6778ba5010632848cd80f91ea2035c36f86e1003233741ec843b2235043e36f91a11661035e7a8800f003233bc5d280831942466c04f822d0456035c21d8ae281af006466e81e50076035c39f8fe9035e30c408b814d0212070467941098b66207a07ec6df109903e604f80fe81ef16d440f409f81ae1cfc85e873d00c200640cc8cdd013e30240d0819b19e630c40db80f7020a428c670831f019233dc8a9829d0c2e0f3484d40f78032315c6048bdd03ce1f7425f8ce4813f066400c86df0dc23abc0b981e501ee2f7401c87dd013e339427a8b4281ef066436f86e101a5035e00c86df0dc20acc67288c7146e01dc8878c7917ba00ec0cc8c0919ba0724757817301662d0a050c477092607042664083801e020c05040d383ee05ca050c2a31a19020e15182990032003c050919b0106177c66e8c7d198a035c0088d19010b195421440839ea231f446387470e2e1cf4395803d00323374146828f0d861c2c38780f105c219540058083010a1aa468c87db19d6150c6848d1515d2340c1278b46810b1b7c59e80d31701020e361870f0dc20ba4041818901d60d0c04240eb8dc206e457340d398c6034c3d5855081cb2e0436f870f0dc244d468f8d030a320e5206bc03d0dc21aa407383170dbe318c82982690e8e2e0459787170dca2adc6dc40cd9f22455c5dc40918dee274a02bc019039e2f745e882eb17b1003e26286c30e1e003c29885370a6a156c2fd8f51168e1a4c6ba400f819a015c048800f192612ec2578d3f01ae0b2465b40d7807a006467990530e7a40946a784550e6203f4030831301b6050c11f83a11ae204541dc8d6d0a56085c10487e50302310a03ccf5113c1003e13984af019a015c04880190d861b7c38786e1097606c43da80d7074e03ac087827f00f21cf48128f5120ce091c186830702122864197841d0bf6003c14d40d78122015c06684bb03621ed42a386c30e1e158c06b821b108619cc0e6841d061e3d4438786c30ce600643498cfb19323364175908718c5035e2b180cd00ae0064361870f101219cc1558f5101fa1a4c67d40cd895e03345da8bc10d861c3c29885370a6a155c5dc85fb17863d442cf89dc819b12bc25d809100ae1ed45e382ad01430a8c5d4407d8376008a02bc0911eca035c02b870b0122006425784c50aba093c0d8807d01ca028464a8cf71aa60c5406681fb040607fc4098c4518d62e9c8c98b96819b006467b80fd00ee1cc412e842d0a5a357c6ba8ceb0852033466a40a18032081c0508ce51a6e34fc07e83150a56167c13640e58032338411e80fd136d028600c8207014233cc6a780fd062a14ac12e40a1840e018400c80a100ee1cf48128a1119d2321c18a81ad0a4e355c6a48ceb08523334066c6550021028600c80fd01ee33a424f859f103e302203ec019174a2ec45d68bc1176a2f0c18a859f00ce14ac5088207103e42a41048b8f01f2127c5c540579eca015c63f807d01422eb45e18719178d028604884bb036212bc2628c7f00fa028450c80f700ee) (q (ReplayFast.packedGroup 6 0xcec44686ad155a1a141eb401b8026077a00cc001001a1fd45b2400d9ea200340368a7a801b3d444c6805700322c140068b251f862d92006cf5100362cfc55e8b71119a00a402284d713b200345b78c8d01e100361bf837d04e2055c13b800c80333d445b888cd003600a402280190ba20094633802f07020a345a284d70dde27645298261003a2dbc55e8403168100667a88b71131a015c00d8b25167e2af45b284d713b21a040e3801880db0b0c00dc01b00d900a601480fe803b319c017801d004a057c1698191122e04b203bc0110b9e10cc21340299ea2001c512801b15c2263409e8b3f157a20ac53d8437005207a2036cf5115c1018641a8d6116d1011602280611576006c59f8ade80c3006c036806102622b5a036c045167e3d4455e4061803601140608b3f15b50116022801b00c22b844248a4a80c30b0c7a88a7a808b006c7a88ae11ea2420402289d906fe040c5b2843707fa0fd415e912b16dd015e0038f511449011600d84d715c100f600088ac80373d4401e823900362af44c6800702a100f65b18b7102622d1200dc0390036105c2418b6f16e20dfc1fa82bd0d12448c5b2403b93b2001c2698a24807327640038a2516ca09a45b380f08037001c7a88a2514f62d948248f5114f61bc4840898d000e289400d8b6f0d12035401bc239104604f4031401b9ea2006c5a29081051604bc5b14027800e289489389d880373d440038a25131a2c946b18a7a80331d5c5b74011818608ea007c02f05ba0e147c082c6800b013c16c40018002020400780050dbe0ae425b82a51a32341413e8940801f0004265800105723442002c00505720002002c0010dbe001447780010102344436f831a800b0014686801919ba1a14000870b0dbe1c3c37084b70996130c6828dcb1a22189c681810b033e29dc2f48cc51912018c3e98be100460ac40bb8c7d060e0bac05c40058992000600c86df001e027c00d8061233600e4000800503320f44887873d038206bc008833f004e03f401b803b058601b201dcd65188635b42908205042100de2ff8027800200140d781c103760f641e881990072006c041800f1bb200dc7a88026806f00648cd8c0103522fe439b82e6804f027c01c800f0106006c0008005033207040d780110c1608b437080270d5237641128237068600648cd910f0e861b4436f8587007600dc2e6403b80321c3c6b882af022900de002822d021e1604015c7f701e1009e00c919b196630fc01384368023000400281c103760f6400786df0dc209bc0088c191aca042407b911b045a2b8a008c00f000200141e883d90dbe09bc0d781c10376006c00c919b0332443c3a287a70e861b4401c809f01061aa40158037045a08a41f6801106920c3c18988b9180232f465b8c290a8221340b781092302172a01bc6df0dc23d444fe911b10462952015c6e11ea22b9c89289fc80233d4407540058002006c04f8083001e1b7c3708005196600ac60c8173002207940fb8c8f0e662fb2015c09f001e020c0028cb30002006400d919b0d821b7c370803b109e01dc39e82af206e323c06d83a1024e18d421f821f1a4e26bc1138c3e802300648cd86df0dc205cc0e481e503ee0ba40498bec800b027c01c86a900020064007801b2336018404186c1055e00ac03b873d206e001465e8c990626036c1d08127237a10fc69980c9135e35d4624820f044d001600c919b00ee1cfc85e873d006e1b7c370800518e2004401e8c0104a207940b9401198e2213c02281e504a22f5408281f318a2046402b8c9d010a004202bc33119d605bc6578cb904020372022c6df0dc218d2002c019233601dc3a287a70e7a018436f86e10626011402b800517a22ffc31a8105011a40dc01b81e503e6313408c807d18ea0cc4675816f19163254100852680fb13643f683a1190210fc0934005862640dc00c919b00c2036c8d883a10dea049c8de8431087e0d2417482eb000a08bc10f807d199203244d78cd522a630b203ec33114ee03cc28d82110e3a03240ff8bf103e631aa002c6df0e1e1b8431a8005180a04143238ceb199d015e18980770e8a1e9c39f90bd00ae036c16683a10862049a02bc6df0dc22ffc02b81e50ff620b409f4057812a027407a807d00ad011603b873f217a1cf481b80190dbe1b840b981e5008a1ccc04e81cf01ea01f66758c8a808b1b7c370817303ee2f4412580db0742049c21f8044800300e400c800f0036466c04f80830d7e1b1c36f86e1057601f468680010d520c4c68c80cd01a61cf439f876b217a028468a83b9077a069c0f280d717ae07dc3258be105d2459a06bc70b0e1e05dc1a280d68143148405040d780021afc3638c350782045c0cd8993024a33fa069c00f0106027c00d803900320aec03e8d0d23361c2c38786e1146e01dc1598be10076340c0bb84bf0045033600c870b0e1e10c422883b91a2a1484050873d0f4228dc03b834917c200ec1748fdb02ed028603087770422316c1028b97186901f600c919b00c21c2c3708199221e1cf43a287a700fa10c4228822b0446343400086a9062634641a483b905d23454325852103ba1ddc62d407d8e8a1e9c1318019233601f4370800106260d2405080cd1f8227f2066c471224e2b9a050c0f1105a2b9203ec73d206e098c19f800100fa03c4424828680fb3f0435f86c70dc2) (ReplayFast.packedGroup 6 0x960008614804700047af401f800220da00dc001116d00460008f6a801f000438840039ea2001c00f867d001a003c0088023000616c441086110049000e001801b002212242c88aff0222159c0298517099e00e4006401f801a003c00180110036007c1db8023091200ac3408f59168e00ec05885b1084d00ae0318057005605c409e8fd712f100ae021839280370044001800f001a008c2e98d4102ca04d400d86810cfa3d44015801f0726327c018809100a900c61c98c9f00aa27b41b389d080572dfc51689911586220c4f1401b9ea2006a00fc0cb12ea27e48188a208037000c2448d4102c6006c0e584cf0ba616442b3800d0bc200445a3401b89123b141e485d30b22159c0088003001e008c1cf801b1ea2003442a8e39032618b435e85e301aa1c7c1f08a3c80370044244839f0ba6164436b8567001a0b5417a887a8023000c1c180108007122400183c3047607dc31c40038912006c2cb85790b3216c40de8023212201340f2800f001a17fc1cf83ed151e02bc001801f048609647a8802500563874539402b80562c5c559402b82fe243c8308cf91f563fdc7148e7711162b3c291854d164d00960608a7f1c8e2d3200fc00f0912006c2cb857900460e7c54780b30b3216c47a8800d0326007c0608b8314fd007e70e8a211566134c4e9401b891242440b58023073e17fc09a804d001e00347a8801b1d0a0ae40f284f51b1a3a3c01f8cf503ee379a00dc063016a02240ef89f51f4a2882007c00f003e0094244828121aa3b14011859713761b5c2bc802b000600c4059825700360e7416383d30fd2084a018cec51eb20e7416e8462805712242cb86db13760a0486a909107fe02bc2ab8f5903f2075c511824505b6016a012c489001e007c1408ec502b205a401284a1091a00d401580b304ae139c211806f0d6500ae0078489003e0a047628025009e1282012c16909120a0486a8ec5004600cc0128f5900360e7416e82c70fd204aa012c0b303ea0b1c12b401f801e122484883c304761574531863902b2061c00f82c6801f122401585cf0476004443e80250d0237446c38579001e017a015cf51005619f40118b47007616c40188afe807700ec30890f516ed00c6015867d00621224340859101be001c1b64031968e008c42a800d0912174c6a081630b2200942b385e3038a3a74439402b801a12247628f51168e00ac03082408057001c015400f82da3b1460e800f1b0e00c2015cf51168e0034244806d076e00ac2c88aff0222159c0298f5905ea3972015c00100463d445a3806d00c6015c1db8837091200342d880770896110403e859700563d646cd8dc90a8e01143078f5d019501f62b386db1c0d01de2d88063004612240268b470bfe3a140448ac5001901b62448ec5001a01862e98d4102c60f242c88d870ace0bd40e54057945a2a145b98b5303462642022c1611f262782021c82300a900ee3088b7880732d1c2f040239ea2122401d80070072424402185cf0476008c10e4043800e0114381848900763b1401c9091008600041954039800e0114381848900763b1401c804300ae08ec1204057800e0114381848900763b1401c804300ae173c1204057800e011401c8703091200ec7628043084e0cdc1204039891200ec76283d10ba63504536816318ce16440128039051a09c4500893d20b2072c6cd84e508be20243394045891200ec762804501020f442e990911a82058c0aa8c670b22009401c8f5911420a3436b9059228e294c15d4045891200ec7628007008a01dc2ff8b4700ae0f3468b804280af001c022807704810116244803b1d8a0f0c0228007079a010c2ff8b471a2d013e2628d9a808b0f0c39285ff168e00ec53a86d30b7e154a01dcf510cfa001c0788045009e015c01d84d7171100ee87f803a80af2b9c5788fd913f9013e1e686810cfa1c341cd8098808b1a0433e870d073601144dc83cd0131011621b867d0d0203c405d89ed13c60ff4022837f0be10116340867d13da03c44e986f313c6001c4d189b506d2018201dcb811fb2039a01cc48900fe094a015c053003e21ca00ec68911e1006654e808a801b3d445b8801d16ca001c512803b071e04d4015803916ca006458288cd001a11dc31d847b04f22c940e88b6e807700645828b65003a001c01d8ae104c600e451286b906ca0da431e8abd04f20df45b7403b803a001c5128019160a2d9401d84770c7611ec5928b450dde011455e836920fe1af2022c039001a2d14131833316de08cc5328b62807700ac5b2401d803a001c5128791157a00e4466800d007630f45b2403b88422dba00ccb7100322d92013c6b50e39007653d876700ad006e2ab85008033003400c8027008a320a00cc019157a00ec00c8abd001a198c003801b14490066006801d009e006405989d908ee31ec02bc0071449006602280190e1a003446686a316de015c3f8806d05b603cc10f82a880db0064386804f008a1a8c5b787f10a2a015c20a89d909ce2334014907515c2122c5a740578032003411782310e49013e00687ff13b20b6401480190e1a233400686ab20ea151c57083bb0152144405784e709ca1fa41ce401d80321c34006801d083601162a3827a80531a34078401d801a233400e82d906a20d841ce83fd1aaa03c200ec0190e1a233400680b3009e2dbc16b8dc906c2)))) (q (q (ReplayFast.packedGroup 6 0xb5c55680e307f200a436c837f07fa06fc07d803a800b00140468029211e4662002c04f038a00fc0038137008a00dc31680510006001402bc5ed17de021a028c03700a20d9c0268055973e1a2484780ae809b051406a4045838a015c0e283fd009900fe01f81c5011e179402a84cf008a00da01fc03f000603dc057403f86fe07640e2808f00d200c43928417007d01a62f68bef0185015e1b984cf0bc9015626a85e51ed24662020c21f006201042278447113a25da015c2d70cfe1c14059803106de1c94015813e8077035c062403584720094013823300d20074068809b004a015c0ad401d806a009c003803b00da007407a403b804e01540ac803a80ab00d41198007004a0f342ac84291cae346c0ce403b804a015201ac723006a00ea068c007026d00ee003813701c2009c119803a8137208c0f78077013602ea034c027000e01a401280d100e2015c0ab40d1804a077a013c72302120384068841707fa001c09b802503be0e3c06f8026821305540038137004a208c1c783930232097c35c83650d6a098c0be810882bf3ff4027403b82b200ec05d8077013600940f7405580aa0e4a040c03b0b1202020adc1df010a022441c8070823304641c74159804a208a0abc823007505561ad833b000e09cc0aa804f20ce43e40494155a1f2039a012c0250466001c11c863482a31a240544025826a374c23b804f0fee09ca00ec0250cfa013c07388f1003a45220a6c4d701cd051e06580c904fe3e4a0a2c6ef1f11050e221820c827f42dc144413781ce00a409b800c827b2cfc0504137a11e032207ac0f5026e00da09cc549016904de32a801d024904be13990fb019d04b683480ca81ef17bc07b412b821a01c2093c099081a01fa092d123009d047606080cd0ffa022208cc36906ce020205cc0b504d202e208bcfcb05bd04561c383ea822710dc1374111886e02b2087c835006d042e5b382728213334c01b40d78586022a023c62d01ae02b405080c5018e1bbc2f7909503be0da43c8871f0d2e1a5402386bd04ce103c30985710ade152c13241058bea003201bc00d006e40bc08282c314e104160828e4306fe26fc6b54105806e2cfc81741039ea2263a028cf5100a1013e7a8804e80533d4401441019ea20a5207ecf5103c502fe7a880be80ab3d4402a406b9ea201aa02ecf5100b903e67a8858681ef3d442de40f59ea22b4a079cf51135103c67a8839481db3d441d740eb9ea2446a072cf511645037e7a88a3c81bb3d4482040db9ea2233a06ccf5111d1035e7a8889681ab3d445ae40d39ea229ca066cf51156503267a88a20818f3d4454d40c59ea22b8a061cf5115f902ee7a88a5c81733d444e040b59ea22822057cf51160502b67a88ad081533d4458940a79ea2266a050cf5113f9027e7a889f8813b3d444fa40999ea229aa04acf511395024e7a889ee81233d444dc408d9ea22de2045cf5114fd02267a88aa2810b3d444da40839ea22b3a040cf51148901fe7a88aaa80fb3d4444540779ea226b203acf5112f901c67a8897a80db3d444d140699ea225d2031cf51131500ee7a88978806f3d4401d8acd001a018c2be8f51006e08cc5bb8df3171200ec566801300d9018e4cc884716b500ee7a8803b162201a41198b771be601c40318b890a923fdc5ad4071845601a201dcf5100d21c14115803b00c501a67a8800711e22664034882b00c637347a8800711e22664034882b00c601c40e286f1001a23942f6905507fa0fdc1c280750b6e18442d88c67162243ac5c44071800e23c4034836700e20e3a03ac00711e2208c03440719ea2266400388f1027a018c11c8f51000e23c44cc8037028e01a400682e911c22ddc6f986f103d641542f286130826104406240699ea2001c4788a8b1fa60714038806300d2408c4cc40699ea22a2c7e981c504662ddc7a88069001901c67a883cf0472026201dcf51001a00dc01d800316ee11b459d406da1d62c4201bcf51000e23c44f6804f04d2352c0038f51006e269c4cc40379ea201b45bb8057151623c47a8803680db3d44305806d082e01c41e78cfd1be61b8c31f4071836601b67a88a8b0c16095c4cc8b5b00e2001c03688f080e33d440388b3b16b62a2c3058257133227b403a88f11f4e17dc0018063154a3f7442e8b1080eb3d440388b3b0c162d6c5458257133227b41b381a300c6013c1348391026a2e24001807501022c44281859480e33d4430582570af6001c15088f080db068c0f04069a0c22d6a00ec01d01cd015e1e6805680cb175c26640618aee1b5c33f81850369010e243804280bf02041e8818b0386175469e8f43154e0364038405b8d9609d202bc23901d901465468a8b173e2972004c35b0e0e1c0c00482b908a210a4063400980ae1c241ad830721b60c3405683e305d213c40e984ef00ca0c4c3818431087e25bc00484a511024434460905100a1015e11582b103a610c421f84a300120d6c26785f900ce1c0c17484f1062a230402b9109110244342a2851b0a7a04740fe86a90bb1015e3818705000602cc1b78eb90cb62a3a028c51b03e1013e5a9800d17020e8c078404d8bda44cc82a40458b560a0a021c48f014d00fe059821f0e0a00ec1fa82890306014201dc6810045004e3c881df04c6004a01ccf5115b100060008068806b00041ea40318002247a015c0010889) (q (ReplayFast.packedGroup 6 0x1040a480151a6a00bc23b8466805f002c0108389005e3e7c01d4015806e008401f8015000e0284075804303be031a021c0390086013a00ac021007e0114068803700a61a240a4839300aa100c203807d18ba3ef409d91750bb61ae4025865f08ae24ec00a90470f3e2ebc35a81ed10d61c6a02ac71d0d6a3172029c03700e20c24006405189ae1942022c00b007e00dc027804309ae0582021c5690c5a1bbc35e836502f900fe01b8b35007e002c13790750129010601f800b09ae025201fc07f167e09ba010c043007e0084020807f04e61eac0274041967e0102021c041007e00840228b3f0111010601f8021008a010c1378091015a031c00380a1106603fc0208037211608b40624041800208b4392403f801e010401f80c70f2209a40274041801e010c0208045068610d420180e501120d0c21a84030712013c08080bc8083010c0078895008101160218053000e014402280a1112a01b2022c05306d20144027805504d2011404a40558f22014e0218051001e021400784d7018d0146021804f04e61a345b38263057e0f8a022c04f02c20eac139404380b2003c04180bf086d0106003809e807b2db4066401d8472007201dc0cd00672cfc01c40318f22006c1c9402f8206052a015c47b009d008e5c681890ab200dc15e81248017008c0178dc9082a0a9c011802f1b920b5c0159019082a002c14282932041002e011802f082a00ac1bf8aad025209dc005402f8046001401780b1014a045a017c005004600ac017837f155a19fc071800b12de02ac02f80b680170b5c80c867f01c6002a017c37f155a0b5c80c867f01c6048c029800b80de002a015c8550046013c0158cd304c6042a015c02f0056028c1fe802305ae041c36c8801034900be015802302863722015c005019e008e011804f006e00bc1bf86890c5a448c15e817d07ea1bbc1fe802a805f00dc011804f0c5a065c017800c804700dc04b8c8d04e5007e02791270125006e038814900fd005e02880ca801f00140078045003e006c00680dd008601041fe856d0bc607141fb86db06fe14a401d80410bde3e4c30983190a92005a00fc01f04c6042c027401f801e011400f80311ce60e1401140318042013c002800f000e011412b8273007a360c011803301d20e741fe8be90061008e002800f000e09cc022801b0042013c00f880f007a00440118b6720de02e2011cf5d01cd007e0038005009e09cc315801b003e03cc0788640803f003c13980450036013c0109067014202d41a1812c801f01140118281001a037400781c517de000c00f402380aa01140028235004602ec069825f0a9241e42dd804c80ab011400282350116008e02780211fae011409980230036003402685eb000e3fdc028c13901cd013611580fe80370114001828100350116003800d009e0014119804d008a0714139803d00a215b407e4051807a178c2fa80fc809b00140038233001a0084027836506fe010c7ef809d080a0282022c00d04660fdc1fe800500873d8c020c0fd007100fe00380a08047001c0644021800a024c00681610052423a00fc273000a025404387050dda1a3400f802320ea09ba00fd083001a17b4620401b8036003c392801e8037007c39281c5001a006c84180dd17dd006e0e2800d00ae00342f6800504ae062400d80990de200a438d401b91920032007c03f000a0084382800f008603bc7e9843104ae0104163800d03ca0f74223822b003611341fb818f0db217ec2a1829101ba3a1477e8f111d520e9408d831521cd010e002825709d214c429c844704560fdc1ce86db1bfe1ce42948064807f001412b8041007e008638280210046038c12b4041a17e0fec1fc86d9238500fe10f84fe807b024483380a08063097c07380f30ecd004603c906701950016002801107fa00b67b1800c800b00441fe8005046600ae21b803880230014119802b004200441fa91710db60062008c0050466004400681d70042013c15e82d7006e18b402082d3059e1a04059803d07ce010c28c402b805629641fa82bd059e013c002823300220034016803703ae07140108f550c5a199489184cf02a20f9c0a0402d806e15ac895808680570034002823306fe00ac2b5826f05860262015c379026e00441f9837f06ca00340e2804f005600dc316838d1eaa098c3d68073017500ae1bc813706ca00447d1867f005a1052008c0050e0a013c006802b07f233b41fb82bd05ae0b4c1c380370c5a0044020402f90aa1af42b680d50072440c06940118d0202cc00881f9045a14644a2903d1c0500ae0028233004200c40158529005e06440198018805f00bc00c402b800a08cc0108705009e00fc34080b3000e00440fc822d1d5e146428a8dff1c06133c4468115155a00aa01fc3fd000a08cc01f8113000a08cc027847b022100fe006804f007e0dfc1fd8aad008900fe0028233046200fc010804f15d6028c36c83ef00f606940874045806e0af431680418cc2313c0a8403f84420012018c6db155a0ff413985591f9100ae74a8036800b0034002803f00560b5c55683f90db20ff453e808d0d0a03ea015c037005600fc04680a909aa013c3169039009900ae01f8005006200ac39280d9008100fe002803f0d0200c40158725089e114c020403f809e00fc01b8689008a1ba4842404580aa00da01fc0050cfe) (ReplayFast.packedGroup 5 0x9c0118013004200240028567001a018400880af005202b2013c023020a009a014c4030059009e0048032804b3ad46ce40238026003c06681050026003c1398c4701050086027801f224e0024009800f00ba00b40b0401f800e004c007809f001204f200bc009003e00e2009c009002e002c0108007026e008c59f8083019a004c6aa82728027013c20384090025008e004800b00c6029c03886ef021a100c33f802680430024005803900ea031c00fc8470019005e0278009002e006c00ec007224e028200dc007029a135c00f40178012005c027809102c2024c32884070812001c036801380ce09cc24b84950025005e0048017086e024200bc017005a035200bc00917d200b401c401580060012009d12504ce09ac7d0813b04c900467ad8036801300d41cf80090ab2400c1394009806a09cc002804f0c56001c00180090026062400880e704be0f7c00640118026003c0028003009e001c0048273025e3fcc0084013800a000c027800704e6004c0028003009e001c004801501c609cc31586ed0e0604dc00b808d0106243c08f825f0ace048413886ea802f0ba413986ed0d1a1c6c1398005009e000c00484310bde036c0d54015800a000c027867f04e6001c009c0130126419c0734013800e421c00b906701d9002613980af2332054c06a4005802a001c01a8147000a007400980090182006c01e807e803b00540118013000a007484190d11ac6022a00ec0150046007442a80290e3617b40064013806a0052004c36900120e3c0028015004a040a004c00506d200247cf8c5d00c5002600e8131232d001600a804d009e0084002800900fe004c044847b002a08cc06085c118d9004e0108005001201fc00a835b07c6098c115913101fd002601080131896005411980090456007407f88332106057484980c28013008400a835b085e08cc002800907121e4c15e87cf045603fc4198179024d009e5a08036804300bc00a8035009e09a404a80791f3e058200ec087003a02347cf80d4803b008400e80148043005404380a90042009c046804f1c760352010c0870152001c073802b0042020c1b4804f01e60e32010c00f014e203406a4015802a053c0188021002a01240ef800b010500c600a814f009e00540108093014e3f9c0434015802a00c404880d1004201d41378fe7009d00c606883890042005407581df0016031a00ac02101a2005401d800b006100ee010801501a201046a88050805f44940274015808200840688389002a013c13480f902c201ac7d8863b06ee09ca00ac0d1002a0084005867f025603440058041005e052462e8e3f0d76057c044402f81a2))) (q (ReplayFast.packedGroup 3 0x21f400c84850329007e0068007167e033406f908e80030024005800d000e00543928001006e2cfc08e401d886e001a00dc007002a100c04440178036001e004801d0016031c003801700e9001e0048015015a00e4003803719be0032003c009003a002c0638005003e005400380a106d2018462a8d9c803f00240028039002a007400580c7009e001c05081df008e04d401b80610cad00760278009003a0242009c403019900461f88080801f00240058437001200e403a8847018d000e00280030012004401180130042003c00f8389009e1c940008037004a2cfc0234025801200cc01140118046007c0028025002a) (q (ReplayFast.packedGroup 2 0x178c0e2801d080610141fe8005010a283c03b40058002005a001c001002e0582000c0d10002003400780050012002c003800d00060ff4009801b0dde15b42fa908f1e7e0b042d78685099e00dc0bd867f0bf61b6402d4005800e000416180090016004400640018012002c00a80050002007c33f80e300c2) (ReplayFast.packedGroup 0 0x3000e000400685f50ada)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40099 : (runProg 6 (evenMask 217) (s40099,get4 s40099 0) p40099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3996,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z720 7),(R Z5364 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,Z6118,Z1556,Z1556⟩,⟨(R (R Z2449 u107 107) u109 109),Z6976,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4405,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z935,(R (R Z5494 u114 114) u115 115),Z935,Z935⟩,⟨(R Z1736 u36 36),Z6366,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2818 126),(R Z7250 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4776 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5718 u107 107),Z1118,Z1118⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6536 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7702,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z512,(R Z5015 u114 114),Z512,Z512⟩,⟨(R u121 Z1276 121),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z788 80),(R (R Z5388 u107 107) u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1590,Z6166,Z1590,Z1590⟩,⟨(R u80 Z2498 80),Z7040,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z270,(R Z4554 u107 107),Z270,Z270⟩,⟨(R u84 Z1004 84),Z5538,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1792 100),Z6406,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2874 u115 115) u120 120),Z7332,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4816,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z5759 u107 107) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6574,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7760 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z561,(R Z5199 u107 107),Z561,Z561⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨Z2196,(R Z6839 u28 28),Z2196,Z2196⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u80 Z807 80),(R Z5426 u115 115),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1639,Z6216,Z1639,Z1639⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7108 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4633 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1027,(R Z5570 u124 124),Z1027,Z1027⟩,⟨(R u100 Z1859 100),Z6450,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2950 121),Z7535,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z454,(R Z4863 u115 115),Z454,Z454⟩,⟨Z1196,(R (R (R Z5791 u107 107) u109 109) u115 115),Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6616,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨(R u80 Z591 80),(R Z5266 u124 124),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1391,Z6014,Z1391,Z1391⟩,⟨Z2255,Z6888,Z2255,Z2255⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4330,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z5465 u109 109),Z859,Z859⟩,⟨(R u1 Z1678 1),Z6264,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7178 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4713 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,(R (R Z5630 u109 109) u124 124),Z1072,Z1072⟩,⟨Z1897,Z6498,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7597,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z480,(R Z4887 u124 124),Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z5819 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,Z6664,Z2071,Z2071⟩,Z3412⟩,⟨⟨(R Z650 u109 109),(R Z5296 u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1459,(R Z6062 u28 28),Z1459,Z1459⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6909,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4020 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z5371 u124 124),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1563 63),Z6126,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6988,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4409 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5501 u115 115) u124 124),Z943,Z943⟩,⟨(R u100 Z1749 100),Z6376,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2827 63),Z7258,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4790 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),(R Z5735 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,(R Z6546 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3197 126),Z7731,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,(R (R Z5024 u107 107) u115 115),Z519,Z519⟩,⟨Z1288,(R (R Z5869 u120 120) u124 124),Z1288,Z1288⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6754 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4088 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z795 80),Z5399,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1602 u127 127),Z6182,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z7050,Z2507,Z2507⟩⟩,⟨⟨Z288,(R Z4582 u124 124),Z288,Z288⟩,⟨(R u84 Z1008 84),(R Z5548 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6416,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2888,(R Z7359 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4822,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5770,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6584,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7769,Z3318,Z3318⟩⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨Z1361,(R Z5990 u28 28),Z1361,Z1361⟩,⟨Z2207,(R Z6847 u28 28),Z2207,Z2207⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4260,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z5433,Z811,Z811⟩,⟨(R u80 Z1649 80),Z6230,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2630,(R Z7128 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4641 u109 109) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5579 u115 115) u124 124),Z1046,Z1046⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6458,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2954 121),Z7567,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,(R (R Z4868 u107 107) u109 109),Z459,Z459⟩,⟨(R Z1203 u20 20),(R Z5798 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,Z6630,Z2044,Z2044⟩,Z3372⟩,⟨⟨Z609,(R Z5274 u120 120),Z609,Z609⟩,⟨(R u84 Z1422 84),Z6028,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2266 u36 36),Z6892,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4340 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z5470 u120 120),Z882,Z882⟩,⟨(R u65 Z1695 65),Z6280,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2749,(R Z7217 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4724 u120 120) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R Z5643 u115 115),Z1076,Z1076⟩,⟨Z1909,Z6506,Z1909,Z1909⟩,⟨(R u57 Z3021 57),Z7629,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R Z4899 u124 124),Z484,Z484⟩,⟨(R u57 Z1242 57),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3420⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5305 u115 115) u124 124),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6076,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6916,Z2401,Z2401⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z742 71),(R Z5377 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1571 63),Z6134,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6997 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z969 u115 115),(R Z5513 u109 109),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1763 u114 114),Z6384,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2833 63),Z7278,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4796 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1132 7),(R Z5748 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),(R Z6554 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7738 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z5045 u114 114) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5960,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2183 u110 110),Z6770,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z799 80),(R Z5413 u124 124),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z7083,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,(R Z4594 u107 107),Z292,Z292⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5555 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1851 100),Z6428,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2939 57),Z7503,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4836 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5777 u114 114) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6592,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,Z7779,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z579 80),(R Z5227 u109 109),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1374,Z5998,Z1374,Z1374⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4278 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),Z5439,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1654 u94 94),Z6242,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7132 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4666 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R Z5606 u124 124),Z1053,Z1053⟩,⟨Z1873,Z6472,Z1873,Z1873⟩,⟨(R u121 Z2958 121),(R Z7588 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z465,(R Z4872 u107 107),Z465,Z465⟩,⟨(R Z1207 u20 20),(R (R (R Z5804 u107 107) u114 114) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2053 u36 36),Z6640,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3378⟩,⟨⟨Z621,(R Z5281 u107 107),Z621,Z621⟩,⟨(R u84 Z1428 84),Z6046,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2281,Z6896,Z2281,Z2281⟩,Z3689⟩⟩,⟨⟨⟨Z141,Z4356,Z141,Z141⟩,⟨(R u84 Z891 84),(R Z5477 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2761,Z7227,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4746 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5648 u124 124),Z1088,Z1088⟩,⟨(R Z1922 u109 109),Z6516,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7651 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z488,(R Z4947 u115 115),Z488,Z488⟩,⟨(R u57 Z1250 57),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2099 57),Z6698,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3427⟩,⟨⟨(R u80 Z679 80),Z5320,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1487,Z6090,Z1487,Z1487⟩,⟨(R u63 Z2409 63),(R Z6922 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R (R Z5382 u107 107) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z6150,Z1581,Z1581⟩,⟨Z2488,Z7033,Z2488,Z2488⟩⟩,⟨⟨Z266,(R Z4462 u124 124),Z266,Z266⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5518 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1787 u36 36),Z6398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2842 63),(R Z7310 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5755 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),(R Z6566 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 Z3231 63),(R Z7744 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z546,(R Z5052 u124 124),Z546,Z546⟩,⟨(R Z1336 u94 94),Z5974,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2188 u110 110),(R Z6808 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4224 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z803 80),Z5421,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6200,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7091,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z296,(R (R Z4614 u107 107) u124 124),Z296,Z296⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5562 u109 109),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u100 Z1855 100),Z6438,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2946 57),(R Z7525 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z444,(R Z4859 u107 107),Z444,Z444⟩,⟨Z1177,(R Z5783 u120 120),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6604,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z583 80),(R Z5245 u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1386,Z6006,Z1386,Z1386⟩,⟨Z2248,Z6880,Z2248,Z2248⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z5456 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z6252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,Z7144,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z319 71),(R Z4695 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5623 u107 107) u124 124),Z1060,Z1060⟩,⟨Z1888,Z6490,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z7592 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4879 u109 109),Z473,Z473⟩,⟨(R u84 Z1213 84),(R (R Z5811 u107 107) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z6652,Z2058,Z2058⟩,Z3385⟩,⟨⟨Z631,(R (R Z5290 u109 109) u124 124),Z631,Z631⟩,⟨(R u84 Z1437 84),Z6054,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2306,Z6903,Z2306,Z2306⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4390 u109 109),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z904 84),(R Z5484 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,Z6358,Z1718,Z1718⟩,⟨Z2770,Z7243,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),Z4770,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5712 u115 115),Z1105,Z1105⟩,⟨Z1928,Z6524,Z1928,Z1928⟩,⟨(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R Z7692 u28 28),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z492,(R Z4964 u124 124),Z492,Z492⟩,⟨(R u121 Z1268 121),(R (R Z5850 u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5338 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1497 u94 94),Z6102,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2417 63),Z6959,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),Z5366,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),Z6120,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6978,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩⟩,⟨⟨Z194,Z4406,Z194,Z194⟩,⟨(R Z938 u20 20),(R (R Z5496 u114 114) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1739 100),Z6368,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z7253 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4777,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,(R (R Z5723 u107 107) u124 124),Z1121,Z1121⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7704,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,(R Z5016 u115 115),Z514,Z514⟩,⟨(R u121 Z1277 121),(R (R Z5863 u115 115) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6735,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z790 80),(R Z5390 u109 109),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1591,Z6168,Z1591,Z1591⟩,⟨(R u80 Z2499 80),Z7041,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨Z271,(R Z4556 u107 107),Z271,Z271⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5540 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6408,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7333 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5761 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3306 126),(R Z7763 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5206 u124 124),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1352,Z5984,Z1352,Z1352⟩,⟨Z2197,(R Z6840 u28 28),Z2197,Z2197⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4246 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u80 Z808 80),Z5427,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1640 80),Z6218,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7109,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4634 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1028,(R (R Z5575 u114 114) u124 124),Z1028,Z1028⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6452,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2951 121),Z7538,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z455,Z4864,Z455,Z455⟩,⟨Z1197,(R (R Z5792 u107 107) u109 109),Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6620,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨Z596,(R Z5268 u107 107),Z596,Z596⟩,⟨Z1392,Z6018,Z1392,Z1392⟩,⟨Z2258,Z6889,Z2258,Z2258⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z5466,Z864,Z864⟩,⟨(R u65 Z1689 65),Z6268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7203,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4714 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1073,(R Z5636 u124 124),Z1073,Z1073⟩,⟨Z1898,Z6500,Z1898,Z1898⟩,⟨Z3018,Z7601,Z3018,Z3018⟩⟩,⟨⟨Z481,(R (R Z4892 u114 114) u124 124),Z481,Z481⟩,⟨(R Z1232 u120 120),(R (R Z5821 u109 109) u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2074 100),Z6672,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3413⟩,⟨⟨(R Z651 u109 109),(R (R Z5301 u114 114) u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1461,(R Z6064 u28 28),Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6911,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4024,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 (R u71 Z736 71) 80),(R Z5373 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1564,Z6128,Z1564,Z1564⟩,⟨Z2454,(R Z6993 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4413 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),(R Z5504 u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1751 100),Z6378,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2828,Z7266,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4792,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1127 u94 94),(R Z5736 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,(R Z6548 u28 28),Z1963,Z1963⟩,⟨(R u126 Z3200 126),(R Z7734 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z522,(R (R Z5027 u107 107) u124 124),Z522,Z522⟩,⟨Z1296,Z5954,Z1296,Z1296⟩,⟨Z2166,Z6757,Z2166,Z2166⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z796 80),(R Z5401 u124 124),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1603 u127 127),Z6184,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7052,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,(R Z4584 u124 124),Z289,Z289⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5549 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u100 Z1848 100),Z6422,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7489,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4824 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z5771 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7772,Z3319,Z3319⟩⟩,⟨⟨Z575,Z5218,Z575,Z575⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5992 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2212 u171 171),Z6852,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z5435 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z6232,Z1650,Z1650⟩,⟨Z2631,(R Z7129 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4643 u109 109) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,(R Z5581 u120 120),Z1047,Z1047⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6460,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,(R Z4869 u107 107),Z461,Z461⟩,⟨(R Z1204 u20 20),(R (R Z5799 u107 107) u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2045,Z6632,Z2045,Z2045⟩,Z3373⟩,⟨⟨Z615,(R Z5275 u124 124),Z615,Z615⟩,⟨Z1423,Z6034,Z1423,Z1423⟩,⟨(R Z2267 u36 36),Z6893,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4344,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,(R Z5471 u124 124),Z884,Z884⟩,⟨(R u65 Z1698 65),Z6282,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2751,Z7220,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z329 71),Z4741,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5644 u115 115) u120 120),Z1077,Z1077⟩,⟨(R Z1919 u109 109),Z6508,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3022 57),Z7634,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R (R Z4901 u120 120) u124 124),Z485,Z485⟩,⟨(R u57 Z1244 57),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z6688,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5307 u120 120),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6080,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2402,Z6918,Z2402,Z2402⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),Z5378,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1572 63),Z6136,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z6998 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4455,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z5515 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨(R u63 Z2836 63),Z7289,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4797 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R Z5750 u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),(R Z6556 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 Z3228 63),(R Z7740 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z543 u107 107),(R Z5047 u115 115),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5962,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2185 u110 110),Z6794,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4192,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u80 Z800 80),(R (R Z5415 u120 120) u124 124),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z6192,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R u57 Z2522 57),Z7084,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z293,(R Z4596 u107 107),Z293,Z293⟩,⟨(R u84 Z1013 84),(R (R Z5557 u107 107) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6430,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4849,Z436,Z436⟩,⟨(R u71 Z1172 71),(R Z5779 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6598,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,Z7788,Z3323,Z3323⟩⟩,⟨⟨Z580,Z5231,Z580,Z580⟩,⟨Z1375,Z6000,Z1375,Z1375⟩,⟨Z2243,Z6868,Z2243,Z2243⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),(R Z5440 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7133 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4668 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R Z5608 u107 107),Z1054,Z1054⟩,⟨Z1876,Z6476,Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z7589 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,(R (R Z4873 u107 107) u120 120),Z469,Z469⟩,⟨(R Z1208 u20 20),(R (R (R Z5805 u107 107) u114 114) u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2054,Z6642,Z2054,Z2054⟩,Z3380⟩,⟨⟨Z623,(R (R Z5283 u107 107) u124 124),Z623,Z623⟩,⟨(R u84 Z1431 84),Z6048,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u100 Z2283 100),Z6897,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4362 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),(R (R Z5479 u107 107) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2766,Z7232,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z333 71),(R Z4748 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5650 u120 120) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1923 u109 109),Z6518,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3032 57),Z7659,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z489,(R Z4949 u120 120),Z489,Z489⟩,⟨(R u57 Z1253 57),(R (R Z5841 u114 114) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),Z6700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3428⟩,⟨⟨(R u80 Z680 80),Z5323,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1490,Z6092,Z1490,Z1490⟩,⟨(R u63 Z2411 63),(R Z6949 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R Z5383 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,Z6152,Z1582,Z1582⟩,⟨(R u80 Z2489 80),Z7035,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z267,(R Z4524 u109 109),Z267,Z267⟩,⟨(R u84 Z1001 84),(R Z5519 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1788 u36 36),Z6400,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,Z7311,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),(R Z4804 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5756 u107 107) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z6568 u28 28),Z1977,Z1977⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7750 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z548,(R (R Z5054 u120 120) u124 124),Z548,Z548⟩,⟨(R Z1337 u94 94),Z5976,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2190,Z6814,Z2190,Z2190⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4226,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z804 80),(R Z5422 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6208,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,Z7095,Z2570,Z2570⟩⟩,⟨⟨Z297,(R (R Z4615 u107 107) u124 124),Z297,Z297⟩,⟨(R u84 Z1017 84),(R (R Z5563 u109 109) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6440,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2947 57),(R Z7527 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R Z4860 u109 109),Z446,Z446⟩,⟨Z1182,(R Z5784 u124 124),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,Z7850,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z584 80),(R Z5259 u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1388,Z6008,Z1388,Z1388⟩,⟨Z2249,Z6884,Z2249,Z2249⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4308 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5459 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R Z6254 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,Z7158,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4702 u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1064,(R Z5625 u109 109),Z1064,Z1064⟩,⟨Z1893,Z6492,Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z7593 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R (R Z4881 u109 109) u124 124),Z476,Z476⟩,⟨(R u84 Z1219 84),(R (R Z5812 u107 107) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u100 Z2061 100),Z6656,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3386⟩,⟨⟨Z646,(R Z5293 u115 115),Z646,Z646⟩,⟨(R Z1443 u124 124),Z6056,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2308,Z6905,Z2308,Z2308⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4392 u109 109),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z915 u114 114),(R (R Z5486 u109 109) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,Z6360,Z1729,Z1729⟩,⟨Z2771,Z7247,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z338 7),Z4773,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5714 u120 120),Z1108,Z1108⟩,⟨Z1931,Z6530,Z1931,Z1931⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7693 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4977 u124 124),Z493,Z493⟩,⟨(R u121 Z1270 121),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6717,Z2136,Z2136⟩,Z3445⟩,⟨⟨Z705,Z5348,Z705,Z705⟩,⟨(R Z1498 u94 94),Z6104,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2418 63),(R Z6961 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),(R Z5367 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1560 63),Z6122,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6982 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4407,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5497 u114 114) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1740 100),Z6370,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2825,(R Z7254 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4782 u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1123 u94 94),(R (R Z5730 u109 109) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,(R Z6542 u28 28),Z1951,Z1951⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7727,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z515,(R Z5018 u120 120),Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R Z5864 u115 115) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6738 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z791 80),(R (R Z5395 u109 109) u124 124),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1600,Z6172,Z1600,Z1600⟩,⟨(R u80 Z2500 80),(R Z7043 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z285,Z4562,Z285,Z285⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5542 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u100 Z1845 100),(R Z6410 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z7334,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R Z5766 u109 109) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7765 u28 28),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u140 140),Z5212,(R (R (R Z571 u16 16) u28 28) u140 140),(R (R (R Z571 u16 16) u28 28) u140 140)⟩,⟨Z1358,Z5986,Z1358,Z1358⟩,⟨Z2198,(R Z6841 u28 28),Z2198,Z2198⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4248 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z809 80),(R Z5429 u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1641,Z6222,Z1641,Z1641⟩,⟨Z2626,(R Z7118 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),(R Z4636 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z5577 u115 115),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6454 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2952 121),Z7561,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z456,(R Z4865 u120 120),Z456,Z456⟩,⟨Z1198,(R (R (R Z5794 u107 107) u109 109) u124 124),Z1198,Z1198⟩,⟨Z2024,Z6626,Z2024,Z2024⟩,Z3357⟩,⟨⟨Z599,Z5270,Z599,Z599⟩,⟨Z1393,Z6020,Z1393,Z1393⟩,⟨Z2261,Z6890,Z2261,Z2261⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R Z5468 u115 115),Z869,Z869⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7204,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4716 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1074,(R (R Z5638 u114 114) u115 115),Z1074,Z1074⟩,⟨Z1900,Z6502,Z1900,Z1900⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7602,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z482,(R (R Z4895 u115 115) u120 120),Z482,Z482⟩,⟨Z1235,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6674,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3415⟩,⟨⟨Z652,(R Z5303 u115 115),Z652,Z652⟩,⟨Z1464,Z6066,Z1464,Z1464⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6912,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 (R u71 Z739 71) 80),Z5375,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1566 63),(R Z6130 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2459,(R Z6995 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4414 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5506 u120 120) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1753 100),Z6380,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2830 63),Z7267,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4793 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R (R Z5741 u114 114) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,(R Z6550 u28 28),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R Z7736 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z525,(R (R Z5034 u109 109) u124 124),Z525,Z525⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5956,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,Z6761,Z2171,Z2171⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4100 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z797 80),(R (R Z5406 u114 114) u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1604 u127 127),Z6186,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),(R Z7058 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,(R (R Z4590 u107 107) u109 109),Z290,Z290⟩,⟨(R u84 Z1010 84),(R (R Z5551 u107 107) u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1849 100),Z6424,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7491 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4828,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5772 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z7775,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z577 80),(R Z5220 u124 124),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1372,Z5994,Z1372,Z1372⟩,⟨(R Z2213 u171 171),Z6853,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z5437 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1651 80),Z6238,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2632,(R Z7130 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4644 u109 109) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,(R Z5582 u124 124),Z1049,Z1049⟩,⟨(R u100 Z1866 100),Z6466,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R (R Z4870 u107 107) u114 114),Z462,Z462⟩,⟨(R Z1205 u20 20),(R (R Z5800 u107 107) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2050,Z6636,Z2050,Z2050⟩,Z3375⟩,⟨⟨Z618,(R (R Z5277 u107 107) u109 109),Z618,Z618⟩,⟨(R u84 Z1425 84),Z6036,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2268 u36 36),Z6894,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4354,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5473 u107 107) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),Z6284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2752,Z7222,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z330 71),(R Z4742 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5645 u115 115) u124 124),Z1079,Z1079⟩,⟨Z1920,Z6512,Z1920,Z1920⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7639,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z486,(R Z4935 u124 124),Z486,Z486⟩,⟨(R u57 Z1245 57),(R (R Z5832 u109 109) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z6690,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5308 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6082,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2404 63),Z6920,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4041 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R Z5379 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,Z6144,Z1574,Z1574⟩,⟨Z2485,(R Z7000 u28 28),Z2485,Z2485⟩⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨(R u84 Z998 84),(R Z5516 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,Z6390,Z1779,Z1779⟩,⟨(R u63 Z2839 63),Z7308,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z387,Z4799,Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),(R Z6558 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 Z3229 63),(R Z7742 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5048 u115 115) u120 120),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1322,Z5964,Z1322,Z1322⟩,⟨Z2186,Z6795,Z2186,Z2186⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 Z801 80),Z5418,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),(R Z7085 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z294,(R (R Z4602 u107 107) u115 115),Z294,Z294⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5559 u109 109),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u100 Z1853 100),Z6432,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2941 57),Z7513,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4854 u115 115),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z5780 u115 115) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6600,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3324,Z7790,Z3324,Z3324⟩⟩,⟨⟨Z581,(R Z5233 u124 124),Z581,Z581⟩,⟨Z1379,Z6002,Z1379,Z1379⟩,⟨Z2245,Z6869,Z2245,Z2245⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z828 1),(R Z5441 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z6248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7134 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4686 u114 114) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R Z5615 u124 124),Z1056,Z1056⟩,⟨Z1879,Z6482,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z7590 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,(R (R Z4874 u107 107) u124 124),Z470,Z470⟩,⟨(R u84 Z1209 84),(R (R Z5807 u107 107) u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2055 u36 36),Z6644,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3382⟩,⟨⟨Z625,(R Z5285 u109 109),Z625,Z625⟩,⟨Z1432,Z6050,Z1432,Z1432⟩,⟨(R u100 Z2286 100),Z6898,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4364 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z901 84),(R Z5481 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z6354,Z1706,Z1706⟩,⟨Z2767,Z7234,Z2767,Z2767⟩⟩,⟨⟨Z334,(R Z4749 u124 124),Z334,Z334⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5708 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7686,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,(R Z4950 u124 124),Z490,Z490⟩,⟨(R u57 Z1254 57),(R (R Z5845 u115 115) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z6706,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430⟩,⟨⟨Z683,(R Z5325 u124 124),Z683,Z683⟩,⟨(R Z1495 u94 94),Z6098,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2413 63),Z6950,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z785 80),(R (R Z5385 u107 107) u115 115),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1584,Z6154,Z1584,Z1584⟩,⟨(R u80 Z2490 80),Z7037,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z268,(R Z4546 u124 124),Z268,Z268⟩,⟨(R u84 Z1002 84),(R Z5534 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1790 u36 36),Z6402,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z7320,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4811 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1145 7),(R Z5757 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6570,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7754 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z550,Z5193,Z550,Z550⟩,⟨(R Z1339 u94 94),Z5978,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2191,Z6818,Z2191,Z2191⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 Z805 80),(R Z5423 u109 109),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1637,Z6212,Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7097 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z298,(R (R Z4616 u107 107) u124 124),Z298,Z298⟩,⟨Z1023,(R (R Z5564 u109 109) u124 124),Z1023,Z1023⟩,⟨(R u100 Z1857 100),Z6446,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7528 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z452,Z4861,Z452,Z452⟩,⟨Z1184,(R (R Z5786 u120 120) u124 124),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6612,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u80 Z585 80),(R Z5260 u109 109),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨Z2252,Z6885,Z2252,Z2252⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4316,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),(R Z5462 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),(R Z6256 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2738,Z7169,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4704 u115 115) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R Z5628 u109 109),Z1067,Z1067⟩,⟨Z1894,(R Z6494 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R Z7594 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z478,(R Z4884 u115 115),Z478,Z478⟩,⟨(R u84 Z1220 84),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2067 100),Z6660,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3388⟩,⟨⟨(R Z647 u109 109),Z5294,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨Z2310,Z6906,Z2310,Z2310⟩,Z3729⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4396,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z917,Z5490,Z917,Z917⟩,⟨(R Z1734 u36 36),(R Z6362 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2806 126),(R Z7248 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4774,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,(R Z5715 u124 124),Z1112,Z1112⟩,⟨Z1937,Z6532,Z1937,Z1937⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7694 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z499,(R Z4989 u124 124),Z499,Z499⟩,⟨(R u121 Z1271 121),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z6719,Z2138,Z2138⟩,Z3446⟩,⟨⟨(R u7 Z716 7),(R Z5350 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨Z2423,Z6971,Z2423,Z2423⟩,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4014 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R Z5368 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1562 63),Z6124,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6983,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4408,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),(R Z5499 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,Z6374,Z1743,Z1743⟩,⟨Z2826,(R Z7256 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4789,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R Z5733 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,(R Z6544 u28 28),Z1954,Z1954⟩,⟨(R u126 Z3195 126),Z7729,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z517,(R Z5019 u124 124),Z517,Z517⟩,⟨(R u121 Z1280 121),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6751,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z794 80),(R Z5397 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1601 u127 127),Z6180,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2501 u110 110),Z7044,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z287,Z4564,Z287,Z287⟩,⟨(R u84 Z1007 84),(R Z5543 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1846 100),(R Z6412 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7358 u28 28),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4819,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R Z5768 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6582,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7767 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z573 80),(R Z5213 u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1359,Z5988,Z1359,Z1359⟩,⟨Z2200,(R Z6844 u28 28),Z2200,Z2200⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z810 80),Z5432,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1642 80),Z6224,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2629,Z7119,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4640 u109 109) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z5578 u115 115) u120 120),Z1044,Z1044⟩,⟨(R u100 Z1862 100),(R Z6456 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2953 121),Z7563,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z457,(R Z4866 u124 124),Z457,Z457⟩,⟨Z1202,(R (R Z5796 u107 107) u114 114),Z1202,Z1202⟩,⟨Z2030,Z6628,Z2030,Z2030⟩,Z3359⟩,⟨⟨Z606,Z5273,Z606,Z606⟩,⟨Z1421,Z6026,Z1421,Z1421⟩,⟨(R Z2264 u36 36),(R Z6891 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z5469,Z873,Z873⟩,⟨(R u65 Z1694 65),Z6276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2746,Z7214,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4722 u120 120) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1075,(R (R Z5641 u114 114) u124 124),Z1075,Z1075⟩,⟨Z1903,Z6504,Z1903,Z1903⟩,⟨(R u57 Z3020 57),Z7604,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R (R Z4896 u115 115) u124 124),Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R Z5828 u109 109) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,Z3417⟩,⟨⟨Z657,(R (R Z5304 u115 115) u120 120),Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6068,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6914,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4034,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z5376 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1569 63),(R Z6132 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6996 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z5511,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,⟨Z2832,Z7269,Z2832,Z2832⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4794 u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1129,(R (R Z5745 u115 115) u124 124),Z1129,Z1129⟩,⟨Z1969,(R Z6552 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3204 126),(R Z7737 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z540,(R Z5040 u124 124),Z540,Z540⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5958,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z6763,Z2177,Z2177⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z798 80),(R (R Z5410 u115 115) u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1605 u127 127),Z6188,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2515 57),Z7082,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z291,(R (R Z4592 u107 107) u109 109),Z291,Z291⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5552 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6426,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4829 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5776 u114 114) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6590,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7778,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z578 80),Z5224,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1373,Z5996,Z1373,Z1373⟩,⟨(R Z2215 u171 171),Z6855,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z5438 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1652 80),Z6240,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2633,(R Z7131 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z314 7),(R Z4665 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R (R Z5584 u120 120) u124 124),Z1051,Z1051⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7579,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z464,(R (R Z4871 u107 107) u115 115),Z464,Z464⟩,⟨Z1206,(R (R Z5803 u107 107) u114 114),Z1206,Z1206⟩,⟨(R Z2052 u36 36),Z6638,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3376⟩,⟨⟨Z620,(R Z5278 u107 107),Z620,Z620⟩,⟨Z1426,Z6040,Z1426,Z1426⟩,⟨(R u100 Z2279 100),Z6895,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4355,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),(R Z5474 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2758,Z7226,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4745 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5647 u120 120),Z1082,Z1082⟩,⟨(R Z1921 u109 109),Z6514,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7648 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z487,(R Z4946 u114 114),Z487,Z487⟩,⟨(R u57 Z1248 57),(R (R Z5833 u109 109) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6692,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3425⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5310 u120 120) u124 124),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,Z6084,Z1484,Z1484⟩,⟨(R u63 Z2407 63),Z6921,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R Z5380 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z6148,Z1580,Z1580⟩,⟨(R u80 Z2487 80),Z7031,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z263,(R Z4461 u124 124),Z263,Z263⟩,⟨(R u84 Z999 84),Z5517,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1782,Z6392,Z1782,Z1782⟩,⟨(R u63 Z2840 63),Z7309,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4800,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5754 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R Z6560 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3230 63),(R Z7743 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5049 u115 115) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1328,Z5968,Z1328,Z1328⟩,⟨(R Z2187 u110 110),Z6797,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3517⟩⟩,⟨⟨⟨Z35,(R Z4220 u107 107),Z35,Z35⟩,⟨(R u80 Z802 80),Z5420,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6196 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),Z7088,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z295,(R (R Z4603 u107 107) u115 115),Z295,Z295⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5561 u109 109) u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6434,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z443,(R Z4857 u124 124),Z443,Z443⟩,⟨(R u71 Z1175 71),(R (R Z5781 u115 115) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6602,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,Z7793,Z3325,Z3325⟩⟩,⟨⟨Z582,Z5243,Z582,Z582⟩,⟨Z1384,Z6004,Z1384,Z1384⟩,⟨Z2246,Z6878,Z2246,Z2246⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z830 1),(R Z5455 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1666 1),Z6250,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,(R Z7136 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4688 u114 114) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,(R (R Z5617 u107 107) u109 109),Z1058,Z1058⟩,⟨Z1885,Z6484,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R Z4876 u109 109),Z472,Z472⟩,⟨Z1210,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1210,Z1210⟩,⟨(R u100 Z2057 100),Z6650,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3384⟩,⟨⟨Z628,(R Z5288 u109 109),Z628,Z628⟩,⟨(R u84 Z1434 84),Z6052,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6900,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4380,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z902 84),(R (R Z5483 u109 109) u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z6356,Z1712,Z1712⟩,⟨Z2769,Z7235,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z335 7),Z4769,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5710,Z1103,Z1103⟩,⟨Z1925,Z6522,Z1925,Z1925⟩,⟨(R u57 Z3034 57),(R Z7688 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,Z4956,Z491,Z491⟩,⟨(R u121 Z1265 121),(R Z5848 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6708,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R u80 Z689 80),Z5336,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1496 u94 94),Z6100,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2415 63),Z6955,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z787 80),(R Z5386 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1585,Z6160,Z1585,Z1585⟩,⟨Z2497,Z7039,Z2497,Z2497⟩⟩,⟨⟨Z269,(R Z4548 u124 124),Z269,Z269⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5537 u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1791,Z6404,Z1791,Z1791⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z7322 u28 28),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4813,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6572,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7759 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z555,Z5197,Z555,Z555⟩,⟨(R Z1340 u94 94),Z5980,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2194,(R Z6819 u28 28),Z2194,Z2194⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4236 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 Z806 80),(R Z5425 u114 114),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1638 80),Z6214,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7107,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4630 u109 109) u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1025,Z5568,Z1025,Z1025⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6448,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2949 121),Z7531,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R Z4862 u114 114),Z453,Z453⟩,⟨Z1191,(R (R (R Z5790 u107 107) u109 109) u114 114),Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6614,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u80 Z589 80),Z5261,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,Z6012,Z1390,Z1390⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4328,Z88,Z88⟩,⟨(R u65 Z856 65),(R Z5464 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1677 1),Z6260,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7176,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4709 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,(R (R Z5629 u109 109) u120 120),Z1070,Z1070⟩,⟨Z1895,(R Z6496 u28 28),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z479,(R Z4886 u120 120),Z479,Z479⟩,⟨Z1222,(R (R Z5817 u109 109) u114 114),Z1222,Z1222⟩,⟨(R u100 Z2069 100),Z6662,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3390⟩,⟨⟨(R Z649 u109 109),(R Z5295 u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1458,Z6060,Z1458,Z1458⟩,⟨Z2313,(R Z6907 u28 28),Z2313,Z2313⟩,Z3732⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4402 u115 115),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z932,(R Z5492 u124 124),Z932,Z932⟩,⟨(R Z1735 u36 36),(R Z6364 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2807 126),(R Z7249 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4775 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R Z5717 u107 107) u109 109),Z1114,Z1114⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7696 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z503,(R Z5010 u124 124),Z503,Z503⟩,⟨(R u121 Z1274 121),(R (R Z5858 u114 114) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z6720,Z2140,Z2140⟩,Z3447⟩,⟨⟨(R u7 Z719 7),Z5363,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z6114,Z1554,Z1554⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6973,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40099 ok40099)
