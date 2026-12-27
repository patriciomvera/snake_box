import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 909811793030365210) (lf 155653)) (node (lf 97318390292621) (lf 918833285130829876) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 1103492972131467326) (lf 3187075) (lf 3187075))) (node (node (lf 1207006484530044932) (lf 900825488791502912) (lf 1044928579018211370) (lf 1207006484530044932)) (node (lf 2039991) (lf 963870381587251254) (lf 2039991) (lf 2039991)) (node (lf 15101305037) (lf 1026940570264436826) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 675614716802023432) (lf 3506497) (lf 3506497))) (node (node (lf 118209782161559) (lf 954862082686615580) (lf 118209782161559) (lf 118209782161559)) (node (lf 97926681079912863791333380) (lf 105561572507706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004452) (lf 1103472078054785036) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 14630469660) (lf 11208532131) (lf 11208532131)) (node (lf 1486237360156401730) (lf 954868681233039424) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056437) (lf 1130494776941264932) (lf 2056437) (lf 2056437)) (node (lf 1116992772206690358) (lf 792714904183635988) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 1597579) (lf 105563317338140) (lf 8560172043696106668064) (lf 1597579)) (node (lf 352295) (lf 864790092957876276) (lf 352295) (lf 352295)) (node (lf 9003002017000365523092) (lf 136353133035596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 134703730999366) (lf 3260685) (lf 3260685))) (node (node (lf 9731940489) (lf 1026930676404617288) (lf 8191237178713918963774) (lf 9731940489)) (node (lf 1414164371814563866) (lf 864791191127326774) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708973774) (lf 126459138850916) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178833) (lf 6272640657369000624136) (lf 3178833) (lf 3178833))) (node (node (lf 10805780617) (lf 1116992771199516700) (lf 10805780617) (lf 10805780617)) (node (lf 125907840311429) (lf 14227767354) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071984270166999206) (lf 1103478675661520916) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 116558434197588) (lf 693631313126834188) (lf 116558434197588) (lf 116558434197588))) (node (node (lf 15369347237) (lf 1032220) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301387) (lf 1026926275271098432) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007269) (lf 1103478676869480486) (lf 2007269) (lf 2007269)) (node (lf 900825487650652224) (lf 693636810684973078) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 9463472261) (lf 1116987275789402156) (lf 792723700276658212) (lf 9463472261)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1026937270387376212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391773) (lf 1130525566220091472) (lf 3391773) (lf 3391773))) (node (node (lf 10134659219) (lf 14228324436) (lf 107758045675588) (lf 10134659219)) (node (lf 105565935550622) (lf 117659958689846) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 1103464381204840456) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 8560081958509419560968) (lf 3490139) (lf 3490139))) (node (node (lf 1279039888305635348) (lf 1035933474257109020) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964805) (lf 123153758814266) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016101) (lf 1130534358420930582) (lf 16712016101) (lf 16712016101)) (node (lf 116557292929052) (lf 792710506137124876) (lf 116557292929052) (lf 116557292929052))) (node (node (lf 1368229) (lf 112161729380396) (lf 1368229) (lf 1368229)) (node (lf 16040714443) (lf 7896161336625625464904) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 1103512761730449446) (lf 16577781975) (lf 16577781975)) (node (lf 1117002667811340360) (lf 82469278236694) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 145140366778372) (lf 864791194214334518) (lf 882796792335859750) (lf 145140366778372)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 125358687682646) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391797) (lf 5534689829625983565832) (lf 3391797) (lf 3391797))) (node (node (lf 117108257235077) (lf 1117015863091724384) (lf 1071978764487606342) (lf 117108257235077)) (node (lf 17248559281) (lf 12214681654) (lf 17248559281) (lf 17248559281)) (node (lf 15369789635) (lf 134699301781512) (lf 15369789635) (lf 15369789635)) (node (lf 3482023) (lf 999873890375745544) (lf 3482023) (lf 3482023))) (node (node (lf 158333969637404) (lf 13690830876) (lf 158333969637404) (lf 158333969637404)) (node (lf 48933703852041) (lf 109964048269376) (lf 48933703852041) (lf 48933703852041)) (node (lf 630829) (lf 1130534358689366042) (lf 630829) (lf 630829)) (node (lf 12080701492) (lf 6493947549655459119124) (lf 12080701492) (lf 12080701492))) (node (node (lf 58827831877675) (lf 11543593004) (lf 58827831877675) (lf 58827831877675)) (node (lf 8265082710607389065360) (lf 1008916276150272072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 138000521019440) (lf 2056381) (lf 2056381)) (node (lf 1008923973335646294) (lf 6272640667264605274138) (lf 1008923973335646294) (lf 1008923973335646294))))) (node (node (node (node (lf 1161964990027153412) (lf 15436177510) (lf 738678305724858400) (lf 1161964990027153412)) (node (lf 97318390243469) (lf 1026919677798334516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 138001460691006) (lf 3449251) (lf 3449251))) (node (node (lf 774698310208405636) (lf 1008911879848591424) (lf 855780692129726512) (lf 774698310208405636)) (node (lf 1482905) (lf 1035927976698921014) (lf 1482905) (lf 1482905)) (node (lf 69825498701915) (lf 14630764634) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 693629114103578632) (lf 3195205) (lf 3195205))) (node (node (lf 7895918115861830975622) (lf 12080021532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907571876035) (lf 109959619084346) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1130507969470382092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539327) (lf 7010429357724455305228) (lf 3539327) (lf 3539327))) (node (node (lf 11476983971) (lf 1035951066443415580) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 8265105220901695832128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 1103486373316771876) (lf 2056439) (lf 2056439)) (node (lf 105562444922938) (lf 882786895523250196) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 7158066364012550996100) (lf 119856968712220) (lf 999887084515278880) (lf 7158066364012550996100)) (node (lf 909351) (lf 8265042163909842763828) (lf 909351) (lf 909351)) (node (lf 65427317923927) (lf 8412679184486756958292) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227925) (lf 134705073340486) (lf 3227925) (lf 3227925))) (node (node (lf 10805715081) (lf 109961364357192) (lf 1044939574134489150) (lf 10805715081)) (node (lf 105565801316524) (lf 109963377180726) (lf 105565801316524) (lf 105565801316524)) (node (lf 1008928926440472734) (lf 15301853284) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 7674593206973476683784) (lf 3375445) (lf 3375445))) (node (node (lf 50031738707987) (lf 112155286781980) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412634141899923931268) (lf 117654858416186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 134700107235348) (lf 1908841) (lf 1908841)) (node (lf 123155503964256) (lf 720652910891106316) (lf 123155503964256) (lf 123155503964256))) (node (node (lf 125906229502117) (lf 819749697295401004) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 126456722931776) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 1103489671985922086) (lf 8523817079) (lf 8523817079)) (node (lf 981890281211904064) (lf 738672808166719510) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 10000375941) (lf 864790094702706740) (lf 1044925280483328036) (lf 10000375941)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 126458065109076) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 134706147213400) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 1026938372986011734) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 175926223028272) (lf 981884782781349942) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890896033) (lf 1103469878763061256) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342687) (lf 855758701897170952) (lf 3342687) (lf 3342687))) (node (node (lf 10805829783) (lf 105561572507676) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 15435874362) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960547) (lf 1130494776270176282) (lf 7449960547) (lf 7449960547)) (node (lf 9329000476) (lf 936825693676290060) (lf 9329000476) (lf 9329000476))) (node (node (lf 1908903) (lf 116559775957036) (lf 1908903) (lf 1908903)) (node (lf 1513262256791060552) (lf 9150539933640156676168) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2039929) (lf 138000118366250) (lf 2039929) (lf 2039929)) (node (lf 13691347020) (lf 909809594007109654) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 10268778629) (lf 1035927980054724662) (lf 1044926379994955814) (lf 10268778629)) (node (lf 12819292327) (lf 9150611980239078457396) (lf 12819292327) (lf 12819292327)) (node (lf 1558297154224209946) (lf 126458199326806) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 7231790284410349322248) (lf 3359031) (lf 3359031))) (node (node (lf 954846693886673028) (lf 15436284006) (lf 999913472794493008) (lf 954846693886673028)) (node (lf 4765294659) (lf 12214845494) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1103496267042521096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3252619) (lf 8560199052099731406856) (lf 3252619) (lf 3252619))) (node (node (lf 123705863905425) (lf 981901273039798300) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035269) (lf 7896125303430559924288) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735147) (lf 1130496975696117792) (lf 8523735147) (lf 8523735147)) (node (lf 100064618299446) (lf 6272613642368306118676) (lf 100064618299446) (lf 100064618299446))) (node (node (lf 94569476931722) (lf 819754092120686644) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229187940496) (lf 126457259802696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007261) (lf 1130517867491098672) (lf 2007261) (lf 2007261)) (node (lf 1117010364392734806) (lf 7010528444612839030810) (lf 1117010364392734806) (lf 1117010364392734806))))) (node (node (node (node (lf 1335429) (lf 136348770959466) (lf 792721500045443104) (lf 1335429)) (node (lf 792728653582860428) (lf 7527136372163099492404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 125358016593996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 1130531062570352702) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 12886147136) (lf 96762929397808) (lf 1302673)) (node (lf 2040001) (lf 100064014319670) (lf 2040001) (lf 2040001)) (node (lf 1576329145255452758) (lf 9150612004428334268512) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227975) (lf 7231844327605877866504) (lf 3227975) (lf 3227975))) (node (node (lf 88520954929301) (lf 864791188308672540) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747322053) (lf 1026932871938015290) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 1103496267310956556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 98966248153140) (lf 7674512144379207122956) (lf 98966248153140) (lf 98966248153140))) (node (node (lf 1351717) (lf 15301640220) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8412697187890150195264) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 1103492970386636836) (lf 2056419) (lf 2056419)) (node (lf 116557292929082) (lf 999880487445512212) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 2483101701) (lf 10201415708) (lf 936836689329520672) (lf 2483101701)) (node (lf 11879686289) (lf 7896125296833490157620) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 119860995244116) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 138004682096710) (lf 3277079) (lf 3277079))) (node (node (lf 14027071633) (lf 1026932875427872844) (lf 936853182003937342) (lf 14027071633)) (node (lf 69823350956091) (lf 918834387998048310) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 15436071014) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 6494019600652427411464) (lf 3539285) (lf 3539285))) (node (node (lf 86871821664394) (lf 8456192028) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687899719) (lf 1026940568519524410) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1130494776001740822) (lf 66527500738633) (lf 66527500738633)) (node (lf 1245319) (lf 747674508655378444) (lf 1245319) (lf 1245319))) (node (node (lf 6912663591) (lf 864785693569187884) (lf 6912663591) (lf 6912663591)) (node (lf 936861435992506508) (lf 105561572851776) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 1103492970520854566) (lf 8523800679) (lf 8523800679)) (node (lf 12886007872) (lf 792716003695263766) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 13221666949) (lf 963869286505037876) (lf 765703202024013862) (lf 13221666949)) (node (lf 1387137825643986964) (lf 8265123228703135580212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1117009264277127252) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 1103512766159634536) (lf 3326241) (lf 3326241))) (node (node (lf 1220629) (lf 1008926173499752538) (lf 1044946171204288582) (lf 1220629)) (node (lf 12953575613) (lf 9150593966940080570422) (lf 12953575613) (lf 12953575613)) (node (lf 1153045214564941984) (lf 1103473177297993736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 882780298453483528) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 1026930672914726940) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 16643981370) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1130507970409906202) (lf 7181262891) (lf 7181262891)) (node (lf 9060728860) (lf 5682272796012252938260) (lf 9060728860) (lf 9060728860))) (node (node (lf 1351817) (lf 9150548925446248644652) (lf 1351817) (lf 1351817)) (node (lf 114912858317001) (lf 963880278534307912) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307046488) (lf 1103509463463952426) (lf 206716307046488) (lf 206716307046488)) (node (lf 963886877550231636) (lf 1044917583902081046) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 1155211) (lf 109961363914810) (lf 1071947978161979430) (lf 1155211)) (node (lf 135801968320663) (lf 12080463924) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1117010363385987158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 8559955857719852957704) (lf 3391803) (lf 3391803))) (node (node (lf 954862087250813060) (lf 94565113888796) (lf 1071978764487606360) (lf 954862087250813060)) (node (lf 13624713411) (lf 954868679756480570) (lf 13624713411) (lf 13624713411)) (node (lf 7047258181) (lf 1130525561388253192) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 999873890375893000) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079192) (lf 1117009263874179100) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127557309112516) (lf 918839884214009920) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040902862) (lf 1103492970118201376) (lf 16040902862) (lf 16040902862)) (node (lf 918834388602028086) (lf 6272631656766815633428) (lf 918834388602028086) (lf 918834388602028086))) (node (node (lf 26941055131661) (lf 8043600170231632674868) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 13422805064) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 1103509463866605616) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 1117012563415990362) (lf 7231979445490303877146) (lf 1117012563415990362) (lf 1117012563415990362))))) (node (node (node (node (lf 1335431) (lf 136348502573176) (lf 8191210140623480274976) (lf 1335431)) (node (lf 401451) (lf 8412580087702768582708) (lf 401451) (lf 401451)) (node (lf 121510330671253) (lf 126457528238156) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 1103492972534120516) (lf 3326217) (lf 3326217))) (node (node (lf 1302663) (lf 954873082366558280) (lf 999895880608448560) (lf 1302663)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 123153758896224) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 720650713075810312) (lf 3195211) (lf 3195211))) (node (node (lf 10268893321) (lf 1008906378532012060) (lf 10268893321) (lf 10268893321)) (node (lf 117111478853765) (lf 1117004865827602490) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 1130534357749841932) (lf 131407143526567) (lf 131407143526567)) (node (lf 10201686074) (lf 8781316788803793485836) (lf 10201686074) (lf 10201686074))) (node (node (lf 15369281699) (lf 126452293746716) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 8412724209487914467392) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1103509463061299236) (lf 1859763) (lf 1859763)) (node (lf 1138746) (lf 999880487445659668) (lf 1138746) (lf 1138746)))) (node (node (node (lf 4630618117) (lf 900814493675225132) (lf 747687704002871332) (lf 4630618117)) (node (lf 3959857203) (lf 9150503893848021368884) (lf 3959857203) (lf 3959857203)) (node (lf 122060220809366) (lf 8486511196778003169364) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195163) (lf 1103509465611436106) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 963886878691082324) (lf 1071961172301512766) (lf 1543675923)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 16644030584) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342681) (lf 7231916385199915925512) (lf 3342681) (lf 3342681))) (node (node (lf 18143888236565) (lf 963875879145439260) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468229559387750471) (lf 119855223881786) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257893) (lf 1130507970141470742) (lf 15638257893) (lf 15638257893)) (node (lf 98965106622492) (lf 7453250294686092181516) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 15503646887) (lf 109962706092076) (lf 15503646887) (lf 15503646887)) (node (lf 14027448523) (lf 7896125307828606435400) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 134701315194918) (lf 7986798647) (lf 7986798647)) (node (lf 963880280480464968) (lf 8560145016600784257046) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 1237127) (lf 12080840756) (lf 855775194571587622) (lf 1237127)) (node (lf 12148056213) (lf 9150566944242804670516) (lf 12148056213) (lf 12148056213)) (node (lf 12691792317210438565960) (lf 8412724221582542372950) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 5903588682303826657288) (lf 3162407) (lf 3162407))) (node (node (lf 10182836931262867980292) (lf 1026943870544150624) (lf 122052099637318) (lf 10182836931262867980292)) (node (lf 12953559217) (lf 9150611981338590085174) (lf 12953559217) (lf 12953559217)) (node (lf 1859683) (lf 1130500272620437512) (lf 1859683) (lf 1859683)) (node (lf 3457383) (lf 8560172030501967134728) (lf 3457383) (lf 3457383))) (node (node (lf 14966841503) (lf 963882476215304220) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 7822320312737077985344) (lf 57730333745221) (lf 57730333745221)) (node (lf 876621) (lf 137999044771866) (lf 876621) (lf 876621)) (node (lf 819754097288069172) (lf 675621313871790100) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 1908873) (lf 9150593961442522431532) (lf 1908873) (lf 1908873)) (node (lf 114912724066449) (lf 8265123239698251857992) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284712) (lf 1130507971886301232) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 14228185172) (lf 720660607472500762) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1155085) (lf 125354526933050) (lf 792726997603581994) (lf 1155085)) (node (lf 1581239) (lf 864791188308705334) (lf 1581239) (lf 1581239)) (node (lf 15101305051) (lf 8412724223781565628506) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 152837888065559) (lf 98959939239964) (lf 152837888065559) (lf 152837888065559)) (node (lf 15235375299) (lf 1035933474257109050) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1103463281961631756) (lf 128108474425541) (lf 128108474425541)) (node (lf 3187075) (lf 8781695088973470040072) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 1026938369496236060) (lf 1335331) (lf 1335331)) (node (lf 127557309112456) (lf 7896161332227578953792) (lf 127557309112456) (lf 127557309112456)) (node (lf 811059) (lf 1103503965234642976) (lf 811059) (lf 811059)) (node (lf 981884783653765174) (lf 6494019607249497178132) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 1103489673596534846) (lf 17249018081) (lf 17249018081)) (node (lf 1035951068658057312) (lf 909811792090808346) (lf 1035951068658057312) (lf 1035951068658057312)))))) (node (node (node (node (node (lf 286725) (lf 1117018060974129252) (lf 1044919782925336602) (lf 286725)) (node (lf 103915460059301) (lf 954862082686664756) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 119860458373196) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139))) (node (node (lf 9887797121271134789636) (lf 918839887301017664) (lf 1071950177185087530) (lf 9887797121271134789636)) (node (lf 16711606425) (lf 981884780365168694) (lf 16711606425) (lf 16711606425)) (node (lf 14832804045) (lf 126458467762266) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 8191029983444245594120) (lf 3522881) (lf 3522881))) (node (node (lf 118209782145171) (lf 981883680853491740) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115941660810297348) (lf 954873077803057210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 1130494775330652172) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408255) (lf 6124985642184786214924) (lf 3408255) (lf 3408255))) (node (node (lf 11476967587) (lf 1117012562409111580) (lf 11476967587) (lf 11476967587)) (node (lf 1486246156249423938) (lf 116561118134336) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2007267) (lf 1130496975964553252) (lf 2007267) (lf 2007267)) (node (lf 100064618856502) (lf 855765297758978068) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 1335443) (lf 109961363914780) (lf 909815090625691680) (lf 1335443)) (node (lf 516139) (lf 7822320306140008218676) (lf 516139) (lf 516139)) (node (lf 1098999269653250196) (lf 13691240524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326221) (lf 138002265882694) (lf 3326221) (lf 3326221))) (node (node (lf 10805715085) (lf 109961364193352) (lf 936853181466984510) (lf 10805715085)) (node (lf 1414162721943142426) (lf 105565330604086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 15301689444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211601) (lf 6494001586253917896712) (lf 3211601) (lf 3211601))) (node (node (lf 720660063086346376) (lf 100064014286876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182341) (lf 1117009263874179130) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108013067185963174) (lf 1130507970007253012) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 116558434230356) (lf 693631314334793740) (lf 116558434230356) (lf 116558434230356))) (node (node (lf 15369412773) (lf 136347898544156) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 125357211287616) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 1130500274633703462) (lf 2007253) (lf 2007253)) (node (lf 918839886160166976) (lf 693636811892932630) (lf 918839886160166976) (lf 918839886160166976)))) (node (node (node (lf 10000343173) (lf 94568201568300) (lf 855774095059959844) (lf 10000343173)) (node (lf 12282388643) (lf 8486457135990288580660) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 125358553464916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 1103509466014089296) (lf 3440925) (lf 3440925))) (node (node (lf 10403094675) (lf 1117009266021957716) (lf 999906875724578884) (lf 10403094675)) (node (lf 12819284126) (lf 963870384271835190) (lf 12819284126) (lf 12819284126)) (node (lf 141302345490641) (lf 1130485978969063432) (lf 141302345490641) (lf 141302345490641)) (node (lf 3539291) (lf 7231979435594699227144) (lf 3539291) (lf 3539291))) (node (node (lf 1279038238836817932) (lf 105560230330396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259987013) (lf 125351439925306) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 1103469879971020826) (lf 15638241481) (lf 15638241481)) (node (lf 116557561364508) (lf 855760900920426508) (lf 116557561364508) (lf 116557561364508))) (node (node (lf 15637733541) (lf 9150503889449974857772) (lf 15637733541) (lf 15637733541)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 1130534359494672422) (lf 16577781943) (lf 16577781943)) (node (lf 109960223506504) (lf 999881586957139990) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 145140366778372) (lf 900819991233364022) (lf 936839987327451174) (lf 145140366778372)) (node (lf 11437512784544503578662) (lf 9150593965840568942644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 9150611998930776129622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 6124985639985762959368) (lf 3424565) (lf 3424565))) (node (node (lf 117110136316053) (lf 123155503890528) (lf 999910174259609674) (lf 117110136316053)) (node (lf 17248559265) (lf 1116992771199942710) (lf 17248559265) (lf 17248559265)) (node (lf 15369789603) (lf 137997836664840) (lf 15369789603) (lf 15369789603)) (node (lf 3359091) (lf 1044909887320539144) (lf 3359091) (lf 3359091))) (node (node (lf 158336117121052) (lf 1117004865827602460) (lf 158336117121052) (lf 158336117121052)) (node (lf 57729796874249) (lf 9150485886046581620800) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1103472079396962336) (lf 1957999) (lf 1957999)) (node (lf 12080734260) (lf 7010456383720266088468) (lf 12080734260) (lf 12080734260))) (node (node (lf 94569476931722) (lf 94566456573996) (lf 94569476931722) (lf 94569476931722)) (node (lf 941365585509941392) (lf 8486529204579442917448) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105589) (lf 1103492971191943216) (lf 2105589) (lf 2105589)) (node (lf 1026938371845161046) (lf 747682205236772890) (lf 1026938371845161046) (lf 1026938371845161046))))) (node (node (node (node (lf 1106053) (lf 1117019160485757030) (lf 747685503771656224) (lf 1106053)) (node (lf 103915728511117) (lf 12080070708) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 123158993305676) (lf 48933972369429) (lf 48933972369429)) (node (lf 3514795) (lf 1103503967247908926) (lf 3514795) (lf 3514795))) (node (node (lf 918813498284261508) (lf 1026926278358106176) (lf 882802288686039088) (lf 918813498284261508)) (node (lf 2039989) (lf 100062672142390) (lf 2039989) (lf 2039989)) (node (lf 69825498701911) (lf 1117012562812010586) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227973) (lf 7674539163777948139528) (lf 3227973) (lf 3227973))) (node (node (lf 7896026202252887867526) (lf 1116991671687872540) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117111747289283) (lf 954875276826345530) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1103489670241091596) (lf 61029942616103) (lf 61029942616103)) (node (lf 10201653276) (lf 7231790286609372577804) (lf 10201653276) (lf 10201653276))) (node (node (lf 12013887651) (lf 15033171996) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 963875880487796800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651)) (node (lf 109960223064122) (lf 882786896731209748) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 1089541) (lf 123155503644700) (lf 1044923081460072480) (lf 1089541)) (node (lf 909375) (lf 8412616116499787612212) (lf 909375) (lf 909375)) (node (lf 52232775720983) (lf 117661971955796) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 138003608223814) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 954875281389813836) (lf 1071961172301365310) (lf 11879456905)) (node (lf 1564735) (lf 900819989488533558) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 1117018060370149476) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391829) (lf 747672310840082440) (lf 3391829) (lf 3391829))) (node (node (lf 1270046982634954770) (lf 116553870163996) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8412670170696942895236) (lf 14362001466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 1103509461987557396) (lf 66527500755045) (lf 66527500755045)) (node (lf 125354527219812) (lf 720652912099065868) (lf 125354527219812) (lf 125354527219812))) (node (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 1035933475868033088) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 1130511269750145062) (lf 8121147495) (lf 8121147495)) (node (lf 1026926277217255488) (lf 747680006213517334) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 11074117765) (lf 900818891721736244) (lf 999889283538681892) (lf 11074117765)) (node (lf 29140480991253) (lf 8412679166894570913844) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 14227947604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 1103509466953613406) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 14362542166) (lf 999906875724726340) (lf 12013723795)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 1130491476527284232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408225) (lf 8191210127429340741640) (lf 3408225) (lf 3408225))) (node (node (lf 12819112095) (lf 954873077803057180) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 126452293746746) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 1130496975293464602) (lf 7449960523) (lf 7449960523)) (node (lf 1105948) (lf 76971720097804) (lf 1105948) (lf 1105948))) (node (node (lf 15637733513) (lf 9150539918246993887276) (lf 15637733513) (lf 15637733513)) (node (lf 184723389907016) (lf 954873080621727816) (lf 184723389907016) (lf 184723389907016)) (node (lf 1693419988264484952) (lf 1130514568553513002) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1117004866834595916) (lf 936831191771381782) (lf 1117004866834595916) (lf 1117004866834595916)))) (node (node (node (lf 13490069641) (lf 12215058486) (lf 936839987864404006) (lf 13490069641)) (node (lf 12819292311) (lf 1026919679543509044) (lf 12819292311) (lf 12819292311)) (node (lf 1558295504352788506) (lf 9150621006130030886998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 666607516339306504) (lf 3408183) (lf 3408183))) (node (node (lf 954862087250813074) (lf 1245290) (lf 1044949469739286608) (lf 954862087250813074)) (node (lf 5033730115) (lf 1116992771602710582) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 134699301928968) (lf 1876069) (lf 1876069)) (node (lf 3375481) (lf 936823495189987336) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454617) (lf 1008922871206674460) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958118) (lf 1103478676466827296) (lf 1958118) (lf 1958118)) (node (lf 864791193073483830) (lf 7010483405318030360596) (lf 864791193073483830) (lf 864791193073483830))) (node (node (lf 11476942986) (lf 7084369478396991160372) (lf 11476942986) (lf 11476942986)) (node (lf 1728595) (lf 13422641224) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 134701986283568) (lf 2007229) (lf 2007229)) (node (lf 117656804900950) (lf 765696603746287642) (lf 117656804900950) (lf 117656804900950))))) (node (node (node (node (lf 1597573) (lf 9329164394) (lf 792721501253402656) (lf 1597573)) (node (lf 846773498580123788) (lf 7822284277342989189172) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 9150611993433217990732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 1103512763341062206) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 1116998270905679936) (lf 999895880608301104) (lf 1695889)) (node (lf 16711688345) (lf 7379562420672666271798) (lf 16711688345) (lf 16711688345)) (node (lf 123710025195735) (lf 1026943868799320160) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260743) (lf 720650711867850760) (lf 3260743) (lf 3260743))) (node (node (lf 84122774184073) (lf 900819985864507420) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 1035940071326974010) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 134699570364428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 98966248185908) (lf 666609716570521612) (lf 98966248185908) (lf 98966248185908))) (node (node (lf 55528894341157) (lf 1117018059967332380) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448843) (lf 119859653066816) (lf 5436448843) (lf 5436448843)) (node (lf 2056403) (lf 1103496268921569316) (lf 2056403) (lf 2056403)) (node (lf 117656804573242) (lf 1044916484390305812) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 4630585349) (lf 1245212) (lf 8560226086891635212320) (lf 4630585349)) (node (lf 105564995944592) (lf 8265060178308352278580) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 9150566961834990714964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1103496271471706186) (lf 3293463) (lf 3293463))) (node (node (lf 14027202705) (lf 13691453516) (lf 8191291221909447508030) (lf 14027202705)) (node (lf 4362592311) (lf 8043735279319965663286) (lf 4362592311) (lf 4362592311)) (node (lf 53332689952801) (lf 1117019159881777254) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 765686708141637640) (lf 3359063) (lf 3359063))) (node (node (lf 119857371897994) (lf 900825483422728220) (lf 119857371897994) (lf 119857371897994)) (node (lf 1468220762355195970) (lf 119853881704506) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1621353597059760200) (lf 1130496975025029142) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 136349643497592) (lf 747674509863337996) (lf 136349643497592) (lf 136349643497592))) (node (node (lf 1324114369164140578) (lf 105564659515436) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 990906280989769868) (lf 136352327729216) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523800663) (lf 1130514568285077542) (lf 8523800663) (lf 8523800663)) (node (lf 1116998269764829248) (lf 855766397270605846) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 13221798021) (lf 981883685014552628) (lf 792724798580326438) (lf 13221798021)) (node (lf 169328347742228) (lf 8412697181293080428596) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865737) (lf 8412697199984778100822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 5460866824533992112136) (lf 3195173) (lf 3195173))) (node (node (lf 46732801122323) (lf 14630977626) (lf 114355115524166) (lf 46732801122323)) (node (lf 12953575601) (lf 1008906380545622070) (lf 12953575601) (lf 12953575601)) (node (lf 9445746397716005126304) (lf 1130494775062216712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3539297) (lf 7453367386077380771848) (lf 3539297) (lf 3539297))) (node (node (lf 14966579355) (lf 13422362652) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 1032250) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076801067) (lf 1103489671180615706) (lf 61030076801067) (lf 61030076801067)) (node (lf 94567328989228) (lf 5903633724897170210836) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 1908901) (lf 119858310889516) (lf 1908901) (lf 1908901)) (node (lf 123709085573325) (lf 117661166649416) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018103) (lf 1130531061228175402) (lf 17249018103) (lf 17249018103)) (node (lf 981901276059746388) (lf 1071939182068957206) (lf 981901276059746388) (lf 981901276059746388)))) (node (node (node (lf 1269899) (lf 112160387203130) (lf 8560289140584953397286) (lf 1269899)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 136353804124246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440955) (lf 5682272789415183171592) (lf 3440955) (lf 3440955))) (node (node (lf 1237015) (lf 11543085084) (lf 8781695136252470034526) (lf 1237015)) (node (lf 14161584323) (lf 963875879145439290) (lf 14161584323) (lf 14161584323)) (node (lf 7047258149) (lf 1103509461182251016) (lf 7047258149) (lf 7047258149)) (node (lf 3473785) (lf 1044909887320686600) (lf 3473785) (lf 3473785))) (node (node (lf 1008911880453079184) (lf 116556688949276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114362699776136) (lf 112163071557696) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040902862) (lf 1130514567882424352) (lf 16040902862) (lf 16040902862)) (node (lf 954863185621057590) (lf 738671708655091732) (lf 954863185621057590) (lf 954863185621057590))) (node (node (lf 3288703019) (lf 8264961099116549947444) (lf 3288703019) (lf 3288703019)) (node (lf 6107586627) (lf 7896161338824648720460) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640382) (lf 1130531061630828592) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 1117012563684425818) (lf 855768597501820954) (lf 1117012563684425818) (lf 1117012563684425818))))) (node (node (node (node (lf 1597575) (lf 98966247473180) (lf 8560145022098342395936) (lf 1597575)) (node (lf 401447) (lf 864790091615698996) (lf 401447) (lf 401447)) (node (lf 1098999269653364932) (lf 1035940072937799756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 134703328460868) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 963880281621315656) (lf 1044931877553242160) (lf 1695879)) (node (lf 32439015923739) (lf 8043645207327418089526) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162911) (lf 136354475212896) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244363) (lf 8191075019440519381000) (lf 3244363) (lf 3244363))) (node (node (lf 88520954912905) (lf 1026920777309929500) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907571875973) (lf 112158642372666) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1103472078591655956) (lf 135805726941351) (lf 135805726941351)) (node (lf 105563317919808) (lf 675616915825278988) (lf 105563317919808) (lf 105563317919808))) (node (node (lf 125905692565667) (lf 868380) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996941) (lf 1008911876761583680) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691)) (node (lf 136348502523962) (lf 1044916484390453268) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 2483200005) (lf 954857689203769388) (lf 7010528450110397169700) (lf 2483200005)) (node (lf 3959873587) (lf 918833288486420532) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951382) (lf 1008922871877861460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 1130534361910591562) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 981901277200597076) (lf 8560289153779092930622) (lf 1812111379)) (node (lf 105565935550622) (lf 9150539923744552026166) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457250336) (lf 1103458883646619656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359067) (lf 792708305905909768) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 981890277923356700) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229559387742274) (lf 123152416636986) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16712016103) (lf 134700241305622) (lf 16712016103) (lf 16712016103)) (node (lf 100064618266652) (lf 765688908372852748) (lf 100064618266652) (lf 100064618266652))) (node (node (lf 127005875298467) (lf 9150485875051465343020) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 8265060189303468556360) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 137999850078246) (lf 16712130791) (lf 16712130791)) (node (lf 1008916276754251848) (lf 882787995034877974) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 1368199) (lf 1116991673835913268) (lf 8560145025396877279270) (lf 1368199)) (node (lf 9002857884217955877012) (lf 981883683269722164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987498068) (lf 1008923971389489238) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260711) (lf 7231754255613330292744) (lf 3260711) (lf 3260711))) (node (node (lf 10182981046450943836164) (lf 1035951069798908000) (lf 127550328864838) (lf 10182981046450943836164)) (node (lf 12953559201) (lf 1026920779055136822) (lf 12953559201) (lf 12953559201)) (node (lf 6913040483) (lf 1103486371437723656) (lf 6913040483) (lf 6913040483)) (node (lf 3178857) (lf 8781532959386884407304) (lf 3178857) (lf 3178857))) (node (node (lf 8191210140627843104918) (lf 1008918473160097820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166948361) (lf 7896107289032050409536) (lf 48933166948361) (lf 48933166948361)) (node (lf 876589) (lf 1130525562596212762) (lf 876589) (lf 876589)) (node (lf 864790093561856052) (lf 5903651739295679725588) (lf 864790093561856052) (lf 864790093561856052))) (node (node (lf 1044931881714614408) (lf 125355869110316) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085556881) (lf 981894678385999944) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 1103489672657010736) (lf 2056411) (lf 2056411)) (node (lf 1117009264881107028) (lf 720660608680460314) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 42334217805837) (lf 1245242) (lf 855777393594843178) (lf 42334217805837)) (node (lf 12953510041) (lf 900819985864540214) (lf 12953510041) (lf 12953510041)) (node (lf 14832853205) (lf 123159932829786) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 675614715594063880) (lf 3375425) (lf 3375425))) (node (node (lf 1252047979033059346) (lf 864790088797028380) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 1130484879725854732) (lf 128108474425509) (lf 128108474425509)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 2617548835) (lf 14362001436) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 8043735284817523802176) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 1130525562998865952) (lf 679987) (lf 679987)) (node (lf 1008906381149601846) (lf 7010528441314304147476) (lf 1008906381149601846) (lf 1008906381149601846))) (node (node (lf 3288703013) (lf 819754096684089396) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 954875279644983372) (lf 14295916691) (lf 14295916691)) (node (lf 17248821441) (lf 1130511271360757822) (lf 17248821441) (lf 17248821441)) (node (lf 15033491552) (lf 936833390257684506) (lf 15033491552) (lf 15033491552)))))) (node (node (node (node (node (lf 548869) (lf 125353386295396) (lf 8781695098869074690074) (lf 548869)) (node (lf 95119232770189) (lf 981883680853540916) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 981896877409255500) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 1130517868430622782) (lf 3260675) (lf 3260675))) (node (node (lf 112711552868493) (lf 954868684320047168) (lf 1044928579018358826) (lf 112711552868493)) (node (lf 1581237) (lf 1008906378532044854) (lf 1581237) (lf 1581237)) (node (lf 1826911) (lf 14630600794) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8559964864919107715080) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 1008905279020367900) (lf 118209782210711) (lf 118209782210711)) (node (lf 112713432342723) (lf 963880277192015930) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099005867796758692) (lf 1130500272888872972) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3441023) (lf 6272559594774731063308) (lf 3441023) (lf 3441023))) (node (node (lf 12013838499) (lf 119855223881756) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 9150539929242110165056) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 1103478676735262756) (lf 2007251) (lf 2007251)) (node (lf 100064887291958) (lf 855765298966937620) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 1597587) (lf 116558433779740) (lf 936836688792567840) (lf 1597587)) (node (lf 909355) (lf 7896107282434980642868) (lf 909355) (lf 909355)) (node (lf 1761367) (lf 1117004866230616140) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 134704133701702) (lf 3178773) (lf 3178773))) (node (node (lf 11879456909) (lf 13423018056) (lf 104459510792254) (lf 11879456909)) (node (lf 12953559213) (lf 9150449851752004452406) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708973726) (lf 125352782151780) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244369) (lf 7231871349203642138632) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 105557411708956) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 116556688949306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365787996326) (lf 134700107087892) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 117657945825366) (lf 6272613637970259607564) (lf 117657945825366) (lf 117657945825366))) (node (node (lf 15369281669) (lf 98967589650476) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 9150611986836148224064) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 1103486373450989606) (lf 2007221) (lf 2007221)) (node (lf 954868683179196480) (lf 720658409657204758) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 11074084997) (lf 819754098428919860) (lf 936838887815823396) (lf 11074084997)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 9150611997831264501844) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 134705073340504) (lf 3490077) (lf 3490077))) (node (node (lf 12013707411) (lf 116558434123860) (lf 1044942872669372484) (lf 12013707411)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 1103466580228128776) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162463) (lf 855758700689211400) (lf 3162463) (lf 3162463))) (node (node (lf 1279039888305586188) (lf 12885426204) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 40136939708425) (lf 15301640250) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 1130493676758532122) (lf 16712016073) (lf 16712016073)) (node (lf 117656804573212) (lf 8560145011103226118156) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 1450151) (lf 918828890439909420) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 8412670170690432434248) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1130500274902138922) (lf 16577650871) (lf 16577650871)) (node (lf 963882479503720524) (lf 1044917583901933590) (lf 963882479503720524) (lf 963882479503720524)))) (node (node (node (lf 145140366778372) (lf 981884784526180406) (lf 91265371258918) (lf 145140366778372)) (node (lf 11437512784544503578646) (lf 1026919678201331764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 1026938371241181270) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 6493920521460625080328) (lf 3506485) (lf 3506485))) (node (node (lf 117110136283269) (lf 15302066276) (lf 1044946171204403274) (lf 117110136283269)) (node (lf 9445602264933595480224) (lf 100064014712886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1103492968507588616) (lf 15504007363) (lf 15504007363)) (node (lf 3391859) (lf 1071931485487415304) (lf 3391859) (lf 3391859))) (node (node (lf 158336117375009) (lf 112158642372636) (lf 158336117375009) (lf 158336117375009)) (node (lf 57730333745161) (lf 900825487046672448) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 1103473178908606496) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116991672695062580) (lf 693635711173345300) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 94569476931722) (lf 136350985551916) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322190992) (lf 125357748158536) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 1130514568956166192) (lf 2105565) (lf 2105565)) (node (lf 1035945571099918422) (lf 747682206444732442) (lf 1035945571099918422) (lf 1035945571099918422))))) (node (node (node (node (lf 1138821) (lf 1106026) (lf 7674593220167616217120) (lf 1138821)) (node (lf 103915460010125) (lf 98964502691892) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 1130525565012131902) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 1035933477612863552) (lf 882802289893998640) (lf 1187979)) (node (lf 16711590041) (lf 12214288438) (lf 16711590041) (lf 16711590041)) (node (lf 69825364451415) (lf 1026943867457142880) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162439) (lf 693629115311538184) (lf 3162439) (lf 3162439))) (node (node (lf 7896026205551489900678) (lf 98964502642716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125907840311491) (lf 963882476215304250) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 134699570216972) (lf 57731273252903) (lf 57731273252903)) (node (lf 10201686044) (lf 666609715362562060) (lf 10201686044) (lf 10201686044))) (node (node (lf 15235113123) (lf 123153758814236) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 117660629778496) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 1103489671851704356) (lf 2023635) (lf 2023635)) (node (lf 109960491499578) (lf 936830091722801172) (lf 109960491499578) (lf 109960491499578)))) (node (node (node (lf 872488965) (lf 125354526933020) (lf 909815091565248544) (lf 872488965)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 134705744511046) (lf 3211543) (lf 3211543))) (node (node (lf 14026940553) (lf 963882480644571212) (lf 909831584239665214) (lf 14026940553)) (node (lf 35738356244535) (lf 8412634131997808754742) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 15435907174) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 8560036922513145774088) (lf 3424597) (lf 3424597))) (node (node (lf 1270064574820999186) (lf 125351036928028) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8412670172895966150788) (lf 1117010363385823290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 1130531059751780372) (lf 57731273498697) (lf 57731273498697)) (node (lf 126454038847590) (lf 7010501415318493364236) (lf 126454038847590) (lf 126454038847590))) (node (node (lf 8412526040113556504708) (lf 94565114003500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 12885770304) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 134701315047462) (lf 8121147479) (lf 8121147479)) (node (lf 1035933476740448320) (lf 747680007421476886) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 13221601413) (lf 918833290231250996) (lf 1044925280483475492) (lf 13221601413)) (node (lf 169328347856932) (lf 117659824472116) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882121) (lf 136353669906516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 1103512765488545886) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 1117010365533585494) (lf 1044942872669519940) (lf 14161207443)) (node (lf 1441187619047604256) (lf 8486511180285328752694) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564942032) (lf 1103472077786349576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440993) (lf 8560145008904202862600) (lf 3440993) (lf 3440993))) (node (node (lf 14966595743) (lf 963880277192015900) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 868410) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960491) (lf 1130500273828397082) (lf 7449960491) (lf 7449960491)) (node (lf 136348502523932) (lf 1044912086343794700) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 1450149) (lf 963864885371519020) (lf 1450149) (lf 1450149)) (node (lf 184724396580936) (lf 8043744296414825070664) (lf 184724396580936) (lf 184724396580936)) (node (lf 206716307161192) (lf 1130517867088445482) (lf 206716307161192) (lf 206716307161192)) (node (lf 1117004867103031372) (lf 8191291199919214952470) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 13490135177) (lf 100065759707190) (lf 999890383050309670) (lf 13490135177)) (node (lf 12282290327) (lf 126455917625396) (lf 12282290327) (lf 12282290327)) (node (lf 122610245066955) (lf 1035945570495938646) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 7674512142180183867400) (lf 3424567) (lf 3424567))) (node (node (lf 7822230218758660702340) (lf 16644243576) (lf 1071971067906162768) (lf 7822230218758660702340)) (node (lf 5033746499) (lf 900825483422728250) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 137997836812296) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408249) (lf 8191291192222633558024) (lf 3408249) (lf 3408249))) (node (node (lf 864779649745617040) (lf 1026937269984591900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595131529) (lf 8412634137495366893632) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902862) (lf 1103486373048336416) (lf 16040902862) (lf 16040902862)) (node (lf 864791193341919286) (lf 720657308937617428) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 1417261) (lf 7527091336166825705524) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 109959619362888) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 138000521166896) (lf 1810621) (lf 1810621)) (node (lf 1008926172627337306) (lf 792718201510559770) (lf 1008926172627337306) (lf 1008926172627337306))))) (node (node (node (node (lf 1138823) (lf 16644104312) (lf 7674701306558673305632) (lf 1138823)) (node (lf 846771849111306380) (lf 8043645206227906461748) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522401300) (lf 1026932873683042380) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 1130534361105285182) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 105563317846080) (lf 1071953475719970864) (lf 1302667)) (node (lf 2039961) (lf 7527136373262611120182) (lf 2039961) (lf 2039961)) (node (lf 123710025195727) (lf 126458870415456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 7453205256490795139080) (lf 3342663) (lf 3342663))) (node (node (lf 10268893333) (lf 954863182198259740) (lf 10268893333) (lf 10268893333)) (node (lf 112713432342661) (lf 112157300195386) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214755541699262988326) (lf 1103509461450686476) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 100065759780918) (lf 8191020978444014092300) (lf 100065759780918) (lf 100065759780918))) (node (node (lf 10773348923200854310916) (lf 125352782102556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 9150566950839874437184) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 134701180977188) (lf 2056371) (lf 2056371)) (node (lf 125353654517818) (lf 909808494495481876) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 1409392645) (lf 136349643374620) (lf 1044923081460219936) (lf 1409392645)) (node (lf 1466419) (lf 8412634130898297126964) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 981901275455766612) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 134703731114058) (lf 3326231) (lf 3326231))) (node (node (lf 7674638256168252833928) (lf 1117004867975446604) (lf 999903577189843006) (lf 7674638256168252833928)) (node (lf 69823350956087) (lf 8412670160794827784246) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 16643981418) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 765686709349597192) (lf 3178841) (lf 3178841))) (node (node (lf 119857170497674) (lf 918839882200645660) (lf 119857170497674) (lf 119857170497674)) (node (lf 1468229558448218178) (lf 14630469690) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1621361843598311496) (lf 1103478675795738646) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 10201653374) (lf 6494019602851450667020) (lf 10201653374) (lf 10201653374))) (node (node (lf 12282290339) (lf 7527172396562072010796) (lf 12282290339) (lf 12282290339)) (node (lf 990904631520952460) (lf 12885934144) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800631) (lf 1103496269055787046) (lf 8523800631) (lf 8523800631)) (node (lf 105562176995392) (lf 855766398478565398) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 7231862348606289805445) (lf 1008905282778824756) (lf 792724799788285990) (lf 7231862348606289805445)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 119861129461846) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 5534653800828964536328) (lf 3227941) (lf 3227941))) (node (node (lf 46732801187861) (lf 1117012564556841050) (lf 999913472794427462) (lf 46732801187861)) (node (lf 12953575585) (lf 1026920777712959542) (lf 12953575585) (lf 12953575585)) (node (lf 1153045214564843680) (lf 1130496974085505032) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391845) (lf 7674728314962298044424) (lf 3391845) (lf 3391845))) (node (node (lf 12819095703) (lf 1117002666804314140) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 136347898544186) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 134700509741082) (lf 61030076604459) (lf 61030076604459)) (node (lf 11543863340) (lf 6272568606372032331796) (lf 11543863340) (lf 11543863340))) (node (node (lf 1450121) (lf 1008900881645305900) (lf 1450121) (lf 1450121)) (node (lf 123709085573321) (lf 9150548940839411433544) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130793) (lf 1130534359763107882) (lf 16712130793) (lf 16712130793)) (node (lf 981901276328181844) (lf 6272613645666841002010) (lf 981901276328181844) (lf 981901276328181844)))) (node (node (node (lf 1400971) (lf 116558433779770) (lf 8781650069469870669862) (lf 1400971)) (node (lf 1499317) (lf 12080627764) (lf 1499317) (lf 1499317)) (node (lf 9224371956933029609626) (lf 14362329174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506491) (lf 5903633718300100444168) (lf 3506491) (lf 3506491))) (node (node (lf 152835740327954) (lf 1116987273641295900) (lf 152835740327954) (lf 152835740327954)) (node (lf 15235326147) (lf 981890277923356730) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 1130531058946473992) (lf 6778560549) (lf 6778560549)) (node (lf 3506553) (lf 1071931485487562760) (lf 3506553) (lf 3506553))) (node (node (lf 8265006124671624741008) (lf 981902372551442460) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1044949476249731208) (lf 9150503900445091135552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974931) (lf 1103496268653133856) (lf 974931) (lf 974931)) (node (lf 963870384875814966) (lf 6272640663966070390804) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 24741897609229) (lf 819754095341912116) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563509310) (lf 1103512762401538096) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 119855828156506) (lf 8191210137324945391642) (lf 119855828156506) (lf 119855828156506))))) (node (node (node (node (lf 1204363) (lf 100065759117340) (lf 882793492593016864) (lf 1204363)) (node (lf 516145) (lf 105565196386356) (lf 516145) (lf 516145)) (node (lf 1098999269653364884) (lf 13691076684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 1103509465208782916) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 981894680130830408) (lf 882809985267433534) (lf 1695903)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 15033417824) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260747) (lf 8560009900915381501960) (lf 3260747) (lf 3260747))) (node (node (lf 10805780629) (lf 100062672109596) (lf 10805780629) (lf 10805780629)) (node (lf 125908377247941) (lf 963886874261880890) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365787996386) (lf 1103473178103300116) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 105563317952576) (lf 6272586616372495335436) (lf 105563317952576) (lf 105563317952576))) (node (node (lf 12148121765) (lf 136347495776284) (lf 12148121765) (lf 12148121765)) (node (lf 5436448781) (lf 123158187999296) (lf 5436448781) (lf 5436448781)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348770959418) (lf 1071938082557329428) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 4630683653) (lf 963864888458526764) (lf 765702101304426532) (lf 4630683653)) (node (lf 12282405043) (lf 8043735278220454035508) (lf 12282405043) (lf 12282405043)) (node (lf 135254360342678) (lf 123159530176596) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277083) (lf 134704133767248) (lf 3277083) (lf 3277083))) (node (node (lf 5570207763) (lf 1008922874964869204) (lf 8781695118660283990078) (lf 5570207763)) (node (lf 12886466742) (lf 954863185017077814) (lf 12886466742) (lf 12886466742)) (node (lf 12986944728738332016672) (lf 1130480481410842632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391835) (lf 7674638242969750470664) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 1008911876090232860) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 15033172026) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130514567211335702) (lf 15638257865) (lf 15638257865)) (node (lf 100064886702108) (lf 7010555458514021908492) (lf 100064886702108) (lf 100064886702108))) (node (node (lf 1035927981061849222) (lf 8265060173910305767468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 918844282260521032) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 1130525563401519142) (lf 16712130775) (lf 16712130775)) (node (lf 13422878792) (lf 882787996242837526) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1122313) (lf 98966248079412) (lf 8781505954281794551846) (lf 1122313)) (node (lf 1499191) (lf 8412724202890844700724) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 123159664394326) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309863) (lf 630578719320277000) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235091) (lf 123155503726688) (lf 130849266401350) (lf 117108257235091)) (node (lf 106115557105825) (lf 126456051843126) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 1130507969201946632) (lf 7181492323) (lf 7181492323)) (node (lf 3342697) (lf 936823494653034504) (lf 3342697) (lf 3342697))) (node (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 8043681241621995257920) (lf 57729259970569) (lf 57729259970569)) (node (lf 827469) (lf 1130531060154433562) (lf 827469) (lf 827469)) (node (lf 900818890580885556) (lf 6051225691885624573972) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 1008916274808094792) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 1130511270421233712) (lf 2105595) (lf 2105595)) (node (lf 116557293273172) (lf 6272631660065350516762) (lf 116557293273172) (lf 116557293273172)))) (node (node (node (lf 1206988891270258692) (lf 136349643374650) (lf 882798991359115306) (lf 1206988891270258692)) (node (lf 16711688375) (lf 918834384642457654) (lf 16711688375) (lf 16711688375)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197)) (node (lf 3408193) (lf 7453160220494521352200) (lf 3408193) (lf 3408193))) (node (node (lf 118207768879251) (lf 900818886352863260) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042054213) (lf 12885426234) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 1103466580496564236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 117656200593436) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1130534359092019232) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1026920779659116598) (lf 765693306419363860) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 97318390292645) (lf 864790088797077556) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 141303889002688) (lf 134702925660222) (lf 141303889002688) (lf 141303889002688)) (node (lf 1117015861950873696) (lf 84668301492250) (lf 1117015861950873696) (lf 1117015861950873696)))))) (node (node (node (node (node (lf 548883) (lf 125353654730852) (lf 7674584212968361459744) (lf 548883)) (node (lf 103915460059277) (lf 1008905279020417076) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 8412724216084984234060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326211) (lf 134702925807678) (lf 3326211) (lf 3326211))) (node (node (lf 112711552835717) (lf 981890282084319296) (lf 855780690921766960) (lf 112711552835717)) (node (lf 12953493657) (lf 1026920777309962294) (lf 12953493657) (lf 12953493657)) (node (lf 53332690034775) (lf 136354072559706) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 5903651732698609958920) (lf 3178821) (lf 3178821))) (node (node (lf 6715326495144419672198) (lf 1026919677798285340) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111478853827) (lf 1026930672914726970) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1103486371706159116) (lf 1892455) (lf 1892455)) (node (lf 3506559) (lf 6493920523659648335884) (lf 3506559) (lf 3506559))) (node (node (lf 15235063971) (lf 1026943867054456860) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 954868682575216704) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 1130500274499485732) (lf 2007219) (lf 2007219)) (node (lf 105562176487482) (lf 8191210134026410508308) (lf 105562176487482) (lf 105562176487482)))) (node (node (node (lf 1597603) (lf 117657945423900) (lf 87966836375584) (lf 1597603)) (node (lf 516135) (lf 8043681235024925491252) (lf 516135) (lf 516135)) (node (lf 52232775721031) (lf 8265105231896812109908) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 16442392646) (lf 3195157) (lf 3195157))) (node (node (lf 14026940557) (lf 1117002668952191048) (lf 999903577189695550) (lf 14026940557)) (node (lf 12685058221) (lf 864791192469504054) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708908190) (lf 136354743648356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342673) (lf 747672309632122888) (lf 3342673) (lf 3342673))) (node (node (lf 50031738724379) (lf 109955995090972) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 1008923970718318650) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 1103492969312894996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 119856969113690) (lf 7010483400919983849484) (lf 119856969113690) (lf 119856969113690))) (node (node (lf 99517413499013) (lf 9150395803058917769260) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301381) (lf 1026926276613275712) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 1130507971215212582) (lf 2023543) (lf 2023543)) (node (lf 963875882433953856) (lf 8191075027137100775446) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 13221568645) (lf 98966247522356) (lf 90165859631140) (lf 13221568645)) (node (lf 819754100241744018) (lf 9150539922645040398388) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882133) (lf 1026937271729553492) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 134705744511064) (lf 3522845) (lf 3522845))) (node (node (lf 14161191059) (lf 1008923974476496982) (lf 936856480538820676) (lf 14161191059)) (node (lf 35738356162593) (lf 9150566945342316298294) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 1130488177992351752) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1116998268757737500) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 125352782102586) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 1103473178505953306) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 119856096296988) (lf 8781505939988143390732) (lf 119856096296988) (lf 119856096296988))) (node (node (lf 1368201) (lf 954857686116761644) (lf 1368201) (lf 1368201)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117028512710705334) (lf 1130507971483648042) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 13691314252) (lf 1071939182068809750) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 17717329929) (lf 1008906382290452534) (lf 999890383050162214) (lf 17717329929)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558297154224275482) (lf 1035945569153761366) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 7010429355525432049672) (lf 3522869) (lf 3522869))) (node (node (lf 810731505810817156) (lf 125354527146084) (lf 1071967769371279434) (lf 810731505810817156)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130514566271811592) (lf 15504007331) (lf 15504007331)) (node (lf 3424627) (lf 909801897425715208) (lf 3424627) (lf 3424627))) (node (node (lf 123705863954585) (lf 963886874261880860) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 7822338327135587500096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960551) (lf 1130494776672829472) (lf 7449960551) (lf 7449960551)) (node (lf 98965107228724) (lf 693635712381304852) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 11544125578) (lf 11543756844) (lf 11544125578) (lf 11544125578)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 1103496269726875696) (lf 2105533) (lf 2105533)) (node (lf 14362402902) (lf 6494019610548032061466) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1204357) (lf 1138794) (lf 747685504979615776) (lf 1204357)) (node (lf 846773498580123812) (lf 7379562419573154644020) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522516036) (lf 1008918475173527628) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 1103509464806129726) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 105563317682240) (lf 936845484885590064) (lf 1187975)) (node (lf 1581209) (lf 1116992771199549494) (lf 1581209) (lf 1581209)) (node (lf 1576312652513886294) (lf 125359358771296) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3211591) (lf 8559982879317617229832) (lf 3211591) (lf 3211591))) (node (node (lf 7896026205551422750854) (lf 100059450884124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377182403) (lf 1008918473160097850) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 1103492968776024076) (lf 61029808136231) (lf 61029808136231)) (node (lf 94568201674796) (lf 7453151215494289850380) (lf 94568201674796) (lf 94568201674796))) (node (node (lf 8338730055520019054755) (lf 125351439925276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 963875881829974080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 134701180829732) (lf 2023603) (lf 2023603)) (node (lf 112159514787898) (lf 81369766608916) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1409359877) (lf 126454038577180) (lf 8560199065293870940192) (lf 1409359877)) (node (lf 12953460909) (lf 9150485879449511854132) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 963886876946251860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 134706147213382) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 1008918476918358092) (lf 8560199081786545356862) (lf 11879587985)) (node (lf 4362592315) (lf 112162400469046) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 136354877866086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 8781397851398063046664) (lf 3490133) (lf 3490133))) (node (node (lf 1270064576834265106) (lf 475164) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8412670172896167501956) (lf 117656200593466) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 1103512760522489876) (lf 66527500755017) (lf 66527500755017)) (node (lf 10201686122) (lf 738667310608580620) (lf 10201686122) (lf 10201686122))) (node (node (lf 1368103) (lf 11543199788) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 1116998268758081600) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147447) (lf 137999849930790) (lf 8121147447) (lf 8121147447)) (node (lf 105562445267008) (lf 792716002487304214) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 11074183301) (lf 954862087250280500) (lf 1071946878650351652) (lf 11074183301)) (node (lf 169328347856916) (lf 9150548929844295155764) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287332425) (lf 14228111444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 1130534363252768862) (lf 3277089) (lf 3277089))) (node (node (lf 14161240211) (lf 117657945751638) (lf 1071964470836396100) (lf 14161240211)) (node (lf 175926222913568) (lf 123157516910646) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 1130493675550572552) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490145) (lf 8781505937789120135176) (lf 3490145) (lf 3490145))) (node (node (lf 10671579287) (lf 1008916274136809500) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 8456585274) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181459499) (lf 1103486372645683226) (lf 7181459499) (lf 7181459499)) (node (lf 136348770959388) (lf 1044912086343942156) (lf 136348770959388) (lf 136348770959388))) (node (node (lf 15637815461) (lf 117659287601196) (lf 15637815461) (lf 15637815461)) (node (lf 1513262256791060552) (lf 8265105225299742343240) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 206716307161176) (lf 1130525563669954602) (lf 206716307161176) (lf 206716307161176)) (node (lf 112159246762060) (lf 999881586957287446) (lf 112159246762060) (lf 112159246762060)))) (node (node (node (lf 7379382255801213173892) (lf 105563317338170) (lf 1044926379995103270) (lf 7379382255801213173892)) (node (lf 105015642742935) (lf 1035926878798266420) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 14362165334) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 666607517547266056) (lf 3359035) (lf 3359035))) (node (node (lf 954862087049461892) (lf 1245310) (lf 1044957166320730200) (lf 954862087049461892)) (node (lf 6644392003) (lf 918839882200645690) (lf 6644392003) (lf 6644392003)) (node (lf 6778806309) (lf 1103503963624030216) (lf 6778806309) (lf 6778806309)) (node (lf 3424633) (lf 8560226073697495678984) (lf 3424633) (lf 3424633))) (node (node (lf 1008894837821472912) (lf 14227767324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035209) (lf 8486421113790339317824) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958094) (lf 134700912394272) (lf 1958094) (lf 1958094)) (node (lf 900819990092513334) (lf 720657310145576980) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 26941055131685) (lf 7822239241346715402292) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 136352864600136) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 1130525564072607792) (lf 1153058959936684220) (lf 1153058959936684220)) (node (lf 14630871130) (lf 792718202718519322) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 1204359) (lf 16644137080) (lf 855771896036704288) (lf 1204359)) (node (lf 846773498580074636) (lf 8265006135112823734324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 1035940071595622476) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 134703328313412) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 918844285347528776) (lf 936845485422542896) (lf 1695883)) (node (lf 1116998272919437464) (lf 7822284278442500816950) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025195679) (lf 15033253984) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457353) (lf 7674566185375712411656) (lf 3457353) (lf 3457353))) (node (node (lf 10805780631) (lf 981884780365135900) (lf 10805780631) (lf 10805780631)) (node (lf 125908377215173) (lf 13690830906) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 1103512759985618956) (lf 131407277777063) (lf 131407277777063)) (node (lf 100065759813686) (lf 8559955859918876213260) (lf 100065759813686) (lf 100065759813686))) (node (node (lf 11611185315) (lf 15435874332) (lf 11611185315) (lf 11611185315)) (node (lf 5167996997) (lf 981890280339488832) (lf 5167996997) (lf 5167996997)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795)) (node (lf 9329000506) (lf 936830092259754004) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 2483134469) (lf 10201579548) (lf 747687702794911780) (lf 2483134469)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 135254830145746) (lf 8412724220483030745172) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162395) (lf 1130525565817438282) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 112160387612748) (lf 1044939574134636606) (lf 1204243)) (node (lf 8523358271) (lf 954863183674900534) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 1032298) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277145) (lf 7010555456314998652936) (lf 3277145) (lf 3277145))) (node (node (lf 981871590588432522) (lf 954868679756480540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736550504451858498) (lf 1117012562409111610) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108608659657) (lf 1130500273559961622) (lf 128108608659657) (lf 128108608659657)) (node (lf 10201686142) (lf 7010528436916257636364) (lf 10201686142) (lf 10201686142))) (node (node (lf 15503515811) (lf 900814490588217388) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989720716) (lf 1116998269160849472) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986798679) (lf 1130517866820010022) (lf 7986798679) (lf 7986798679)) (node (lf 105562445430848) (lf 8191210135125922136086) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 1122439) (lf 1026919681288339508) (lf 855775193363628070) (lf 1122439)) (node (lf 12685058197) (lf 119858847760436) (lf 12685058197) (lf 12685058197)) (node (lf 103972048137830297584173128) (lf 9150566962934502342742) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3309861) (lf 5682227753418909384712) (lf 3309861) (lf 3309861))) (node (node (lf 46732801122309) (lf 119856969007194) (lf 1044949469739221062) (lf 46732801122309)) (node (lf 106115691323553) (lf 125356540198966) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430625952) (lf 1103478674856214536) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3424615) (lf 882780299661443080) (lf 3424615) (lf 3424615))) (node (node (lf 14966579351) (lf 954875276826345500) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 7527172407557188288576) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 1103492969715548186) (lf 876645) (lf 876645)) (node (lf 1116987274916986924) (lf 7010438369321756573716) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 1908913) (lf 123156845821996) (lf 1908913) (lf 1908913)) (node (lf 123709085556937) (lf 963880279876485192) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018089) (lf 1103486374122078256) (lf 17249018089) (lf 17249018089)) (node (lf 1008922873824018516) (lf 7010483408616565243930) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 1663115) (lf 123155503644730) (lf 7010555475006696325162) (lf 1663115)) (node (lf 12282405017) (lf 1116991672091082804) (lf 12282405017) (lf 12282405017)) (node (lf 9224362949183415074970) (lf 1117010363788755030) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522875) (lf 7010438362724686807048) (lf 3522875) (lf 3522875))) (node (node (lf 152837887811602) (lf 819754091852234780) (lf 152837887811602) (lf 152837887811602)) (node (lf 14161633475) (lf 1026926274868150330) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1103512759717183496) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539321) (lf 8560289124092278980616) (lf 3539321) (lf 3539321))) (node (node (lf 1008911880453030032) (lf 1008923970718318620) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 127556839309448) (lf 918839885556187200) (lf 127556839309448) (lf 127556839309448)) (node (lf 974899) (lf 134700912541728) (lf 974899) (lf 974899)) (node (lf 981884783385329718) (lf 747678907909849108) (lf 981884783385329718) (lf 981884783385329718))) (node (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 116561923440716) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884026638398) (lf 1130534360165761072) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 119856096591962) (lf 882790194058133530) (lf 119856096591962) (lf 119856096591962))))) (node (node (node (node (lf 1335435) (lf 10201022492) (lf 882793493800976416) (lf 1335435)) (node (lf 909361) (lf 9150449850652492824628) (lf 909361) (lf 909361)) (node (lf 1098995421161226388) (lf 112158642618444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 1103512763743715396) (lf 3244301) (lf 3244301))) (node (node (lf 927828394321723526) (lf 1008916277895102536) (lf 882809986475393086) (lf 927828394321723526)) (node (lf 1414164371814629402) (lf 8486367065097252634678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099679) (lf 1117015861346893920) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342667) (lf 738665111585325064) (lf 3342667) (lf 3342667))) (node (node (lf 10268876937) (lf 12214255644) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289221) (lf 1026937269984591930) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1130494775867523092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 109961364430920) (lf 7010456379322219577356) (lf 109961364430920) (lf 109961364430920))) (node (node (lf 11611185285) (lf 16643981340) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053)) (node (lf 9060728890) (lf 6272586621870053474326) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 4630814725) (lf 11543969836) (lf 7010555471708161441828) (lf 4630814725)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 135254830145686) (lf 9150593983432754987092) (lf 135254830145686) (lf 135254830145686)) (node (lf 3375389) (lf 1103503968455868496) (lf 3375389) (lf 3375389))) (node (node (lf 1812127763) (lf 1026937273474383956) (lf 936856480001867844) (lf 1812127763)) (node (lf 12886466718) (lf 8412679167994082541622) (lf 12886466718) (lf 12886466718)) (node (lf 1585320401054597152) (lf 1103463281693196296) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440987) (lf 792708307113869320) (lf 3440987) (lf 3440987))) (node (node (lf 18143888187405) (lf 1026926274868150300) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 1117015860944044090) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 1130525562327777302) (lf 136904835899593) (lf 136904835899593)) (node (lf 105562444922908) (lf 792710504929165324) (lf 105562444922908) (lf 105562444922908))) (node (node (lf 11879637157) (lf 918828889097732140) (lf 11879637157) (lf 11879637157)) (node (lf 14966972619) (lf 112163608428616) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 1103509463195516966) (lf 16712130743) (lf 16712130743)) (node (lf 13422911560) (lf 936831191234428950) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 17716813828) (lf 100065759150134) (lf 882796791127900198) (lf 17716813828)) (node (lf 30239992635415) (lf 8486511179185817124916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 630578720528236552) (lf 3375413) (lf 3375413))) (node (node (lf 117110136283283) (lf 15033630816) (lf 1044957166320730182) (lf 117110136283283)) (node (lf 12953460897) (lf 1035927978309894198) (lf 12953460897) (lf 12953460897)) (node (lf 15504023779) (lf 1103489669972656136) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 74772696842248) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293661) (lf 112157300195356) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333810761) (lf 8265042170506912530496) (lf 57730333810761) (lf 57730333810761)) (node (lf 827437) (lf 1103512760925143066) (lf 827437) (lf 827437)) (node (lf 963869285364187188) (lf 6272586620770541846548) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 3959791659) (lf 126455380754476) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229322191048) (lf 9150593976835685220424) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 134701986136112) (lf 2056413) (lf 2056413)) (node (lf 981902375571374166) (lf 738675005982015514) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 1207006483456303108) (lf 10201579578) (lf 93464394514474) (lf 1207006483456303108)) (node (lf 1499289) (lf 954863182198292534) (lf 1499289) (lf 1499289)) (node (lf 15101305045) (lf 125358956118106) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 7674521149379438624776) (lf 3440961) (lf 3440961))) (node (node (lf 118208171548823) (lf 918833285130780700) (lf 118208171548823) (lf 118208171548823)) (node (lf 97926090784102505085681668) (lf 1116998268757737530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004484) (lf 1103469879031496716) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359103) (lf 5903624713299868942348) (lf 3359103) (lf 3359103))) (node (node (lf 2886000675) (lf 1008926169741606940) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 8412670166292385923136) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 1103473179177041956) (lf 2023669) (lf 2023669)) (node (lf 12214919222) (lf 7010555462912068419604) (lf 12214919222) (lf 12214919222))) (node (node (lf 103915728511147) (lf 900818886352912436) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134467) (lf 117661435084876) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 138001460543550) (lf 3162371) (lf 3162371)) (node (lf 15301927012) (lf 1044919782925189146) (lf 15301927012) (lf 15301927012)))))))
set_option maxRecDepth 524288 in
private def p26876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e845a749e3935a278c15889b095f72a8457d47538bc201d403882130ea52ec62c08d4d175e08746a84baf8b02471c8ed8d4c935346cc0e0820e8b03077c2c091cb11d516065a685811aa22ebc1588cb68b032d342ca8589230a07141398581154208bc4f182b913512a8655082ad05722ec2550cae505622a822c0c5910b0207340eb8501230a16542c481c504e6362c7088baf1c9e13cc56a4e4f969a08b411d8e4f053d2ebe5d78bac9c9f0b248ae866e975f08bc4f04ba1856a2a2a0efc1df1699286e8b2824c93eb16cc24585f483bf27d40f6918d1c9e05440ef8d4a93eb27d46a881ed14352b8e11c824c9437286c0ef8dc6943701cc0f349f5a3ee47cc33787010dd6197c8fd8a1b056227d250dc1df055647d48c291f893eb16042c889f504f20a0413a8bb1175e286c2d485cd049a14a40c88501174127d62c0859115ca2a844fa8291049a2b8c0c881930b52173456a85290a0147ee0ef82ab23f547ce8f982ab03be0a8c11d91fb847247e48c291f5056227d450d8275154147e60f6918d1a952e8613c82751436064c5d051f7857232da099c2e5028e04ca8fac5810b2a16442c48ae504e607040e485010abe32928f9c1df054146160a79184a3df176c8f751f180e6176c0178d2323df030c09a49f584f20a144fa51ed84760ae414f51eb8146460a8f4c3bd0add1bfe38086ff22d1189e31386fb0c2133c66788cc6a3cf0f0c2b751e5877a027a8f1c21923c3086c6cf51df8a0e15aa8dec0a12379476e8ed8e4f23bb02742b751db845a468a8e8c23923a14766016805ea3af00b403f51d58c9a474e3748612a2fb02dc05f917ca347180410f91a2a3a309348a7829ea39f1c0433751cd8062017a8bed17d1a91472e147827f057947268b285cca38f05448c4411b8086046a8e2c02f00bd459e8b385cca38736cc2878e22a3831bec30e51bf80e2029c04451bd80e20104044518b82aa462a8ddc6e90d2137b62138deca3730bb4217833aa36f008c0f551a38c0246048cdc2291b4546160399184a30318041129181234646348cd8600a36b017c00080f4a30307048c051b18dd218ba8c1c0712305469e37c862aa303460402d85910b1209a40de81c90a39466e10f8dc48c7b1b7c31e51818022178403891b3041e06d48c080888c0317848cd860100e2469c8d491b1041e46ce0c481eaa36346948d451af8a0e0cea8d2c2d3234946a66e191a91bee466c3008201044237528d6c25d23570b4c15e51a98436370a8d3c601233608141048dd5043237da8d2c2690579464e13482c28cb3464c32c4e4f858609e415f46018c0202547274601a336468c2f086011baa085411081bf1b85393e8cd91a31c770b4c15f4d198df618e2300cd192336468c16b8d7d03da176c0fe81eb1b3a008c013803722fa358409d807d0c36180431b91a5057e02740ac8155071e393c6a08e3b017e118c09651a5a3360b4c8d1c5e10426085c8d0c075030607aa8cfc6f90d190b5e0a582d7057d1a7631e86df0d39466e8c68dd5233637dc16982bd04d208846e1519d82960b5415f519ba31a08646ea517d82a245f28ccc04b0111465e0608106a32b18ac8c9c6f90c1d4646325918f8df6189a8c6c07503cd462e13582c2a24f01dc89351858bb646128c4c5db230f01cc0995185819204da8c1c0490111460604882c2a2ff16a42f991050b9545f62ed917b80e604da884c5a9221145e62d183110906106a8a7d14f0cdd45de20886af0b9e182e30586f48c1b183437f5175853e15ec2335173873a12ea8b8c5ab0a5e172a8b7c127028145b635782390c161994127516b81a2048a8b4c5a90be9451e8a3866ea2cf093c8b2c6ed0cc31bf433051638dda173a304c6ef0c1219fc164460d8c1a1bac2e751618af6093a8afc5a90b9d4576306867aa2b70fbc23351598b6a17d28abc60d0cf60b2a8aac2cb04ca19ec334c7010cd1454e0af82ca8cc7198c16586090cfd454637f914f8e02197a8a6c237049d452e0368378a29311f42f746e78dce15f2356c6f10d591aa635486bb8e021aea8a3c7010dd54516304866d04c910ce21986a90d671c0435951438c8645063788662a27f008c01284e887d312dc37786f10d990f7e1ef809307d113fe2d084fea27b16d415a8262a277111489cc3ed081d095612a80c501cd44de08891358182039a899cc210a563062898d1311dd60d2476f5131a25a3bbc1a68edca25f0a942f7512d86be0d1c771411b80ae02a408d806ea2571a4c894c6df0c61061e04b809b005106160c281870b39449e1df838ea24b0f0c04f4407818e101a891c48107651b1637c86c4a24312041db4177811e02640b9417182ee02440b8511f898a44761dd83e685bb0b7488dc0af04651a861e4868d0df21a8221fc43f0b1a10e288cc4cb099217ba88bc4c3098217ba678cce708c633c2888c5a503461412252c07705e24442250c4a5013a128288ac14d098a0eec253511380ae02b41b5806ea2230e7c1dc838883c706240f146d58dfa1b52887c5930b0a443624085eea2170f541ee809ea2131734883c5f3220b1bac881c7010dfd44068808c3d088e3172880c44b08a230aa87fc5af0b9d43f61fc83fb005143ee87d855b034629c287dc1a10346269287cc23b055a0a7287bc189037943d61f8846497132e24225844d16bd2e265ad84551711) (q (ReplayFast.packedGroup 6 0x6400a801b013607ac3194b419682347c8c58e0c9a47348c1108dce9a4701d40f3821b045e37ba68fc2991b9e01d4682d1b3044e36f25a0c0591352118c4f18b39878215ba4f1d18b1c0526a614c838da3d2118c00185df0bb61b9403b83c1071a0e3c01382f1076e087404f81eb014a3712372cdcb00ea46cc1138db28cbb34fc2318d3c8c7704cc6e382251c2918e62c984850b1211042ed8b39165e118c2178d3c8267088c6e94003800607140994633871e372a099c003026602743198d4d0c7237640aa8159230234dc6f7857323de02fc2838df31bc20d4421780f722560ce231cc003238e18cc1118dc48c67000c8e3809d0ade4604315d1af040b08746e34003813a15bc001815502b70814114815a840b370c1138e148007000c69891dd045235020bcc11d01d1000e1028179013a000c315462f8dfa1b942be462b8452278a001c179000602748ce82291af9184e8ce8d7a840b089c0bcc09d0c26000c6b3919d02b708ac6d3400382b605e48d68179040a056c001917d0266352404e8afb0276340c1008d9f044a184e2b78dc282f3056c04e856f2345000e0ac800302f2193437486130c5e017c00080f7043637bc2178de082f3000c0ac816502f218ac37c860f00be00ac0168033043637bc2598091012a34146ee865d1bd105e60b2800302b204cc0bc8d5b096235620bcc159017e03dc0bc8209843637ba0bcc5db090e122c8e588d6800746b4001415b840a04cc0bc815b043618cc6a88dd9017e393c57d862b02761be431d8d090c1e018410480311b1518ce113815b82ba03cc099863302b505e60ae80f30266056c0bc86339b4e18cc68189a90c72369a4d4c201043a368a319c1331a92081404a813b02c218cc32782990dbe367c31081e703da00b403e46398446367a319c0bf0c7204aa0bcc26102f203cc31d89a8840b03cc162820504ba0af431982610c7605e44d4c9a9168200b40188d091b16082410d91f4968304cc6a880bf02ba03cc0ad85df0bb61774030860f0df218ac07b842509ae12824d4c63b0266354405f815d01e6056c04e80950bb62d04030860f0df217fc315800901ee0b9c212838f0942380c25689a89683024404a802b005a00cc684865d1bf526a60998d5100c2183c30986f90dd217fc326800902c60bac5a08dfa82f302540bc817f135118ee19e8d1f1c0a18ec6fd835b1c11347e1b08e088c7704cc6a880bf013a024431d80f70c561be430d86491682058c25683e107220ea48eb8d089683024404a81390276348c68480490cbb0ea4045463b9c1210b46ff46398bb618ec31c86e90df618bc32580f702c6196e21284ad094118ce162820504ba0af46d382ad056a04cc6a4815d012202542ef85dd126204e409d815f1a3e340c5a08049011636ec26b83a907ae36ac1ad8b08840b04cc0018d491c9e18ac37c860f040a47346c042058122025402f802b005a340c10480891b4608148f140038266086c0018d4d0c6635140f482211a9518ce099809d02f618cc11486c71ac219748da4003843634e4727862b0df2183c00191d91a09000e72786310dbe196c31586f90c1e0274110805f0452000c0188d83236b06cc6cec5070ae5360e6ea81e91b3934e669c8e4f0c561be430786310dbe196c04e805f0436088411480030062361c0d982010a0e15cc6ea4d398266086c1108d4d0402352a099c0950bb646d46c191c702a204cc6e391c7013a08ac2b78dd482670544099822323e104ce0998d39012a176c8fd51af844608646ec4133a36a054c0a881331b7a38348e391858446373a099d1b5012a176c0998d839b0647dc6cf4d83a36a05441118da68267360c01881330d1a1be4307805e9ba708ac6ea4d8382a207046c182231b15360e8e381c11b0504ce69c815104ba04cc8d791c7013a02542ed82231b9637240e4838f085e374c1739184a35f027404c80950bb6380c1c78dff004e0b9c21791af037946161a883328267471c092813302a246142aa822b1b8d46168e38d3902a202748c28573238e141c8dc8dff044637228c2ce150446375269cd1b502a246146988d39238e088c69951ef813a145c2b951b582a246148fc822723dd18ce30b8633236935f62b78d7ca3df47bc0a880950bb647c48fdc05f0c1e1be431580f5016e04d28f7d1ef02a246148fcc2271a7147be0a8826123e2017c30786f90c5647ba8fbc1eb004604d28f7c15102a638348f78d23017203dc2178dfea3df02548f751f59bb2098469b51f3817e0a64130812b1c9e46868d8863a9b0f361c8d08dc4a35709ac8d541e9830607a2345c6e90d15476e33c8694840301c410081e6a38f01d48d941fd8ea60b3a0f4c07503fa07a28cccadd057232c28aec5910b12148a8abd1d30c3d393e05f80f49c230fc424384669763121c6494baf82a20afa5d0c2b105912d3e38186718dfa19c257dc16101ea46c432646238cf2188a104c071014a08248cc47538d5619fa305c60b0d5d1bbe2d485cc8d7b1bf435e466fa2ae19ba355c6f10ddd160637e86aa83bf08e4127413383be16045d78753176204cc6ec82191b8e46cc550c21b1b4d278e2b78e14935307ac6e34133a30a1d4c2f085db0bba26a44f1813315f5278e3a985e10b2a162413991b3038209e410789e293531d4c2f085950b120b144f18aa1135209ca550c2c51542) (ReplayFast.packedGroup 6 0x176c23b44718bb611c2083c059020d043602c810c821f0164087406f80ae01ba045c07101150226038808882170164085410980b20422282c5a10a09140e2d085028847168c211441f8b46107a20dc5a3083510862d18420826301cc098413580e604d20f3c37d03cd2ebe02d90f69683000c6764b398006339a599c00319c52c9e0018cd89627000c6694afb8006332a550c0031985278e0018cc69353000c67a46e580b2052408b81068d3f052402c8111232d1a6605d813902551a5625a836115f51a3e1d483e28cbb0b8c2f746378b7a176216bc4a709520ff423b41e981620f8a0f3c01503ce07a2100c6790d3d07a632e801505a60afc0ac82d70d1e07a4100918d03da07540018cc7199633c46678cbd017e00dc09d807d025a186c37c86368d1f07540018cd30442335232ec0152356000c0ea8cc2826707e401b807c802b005434781c702661972347c00319ba087466c468d804a0cb232dc4d107cd18ee06180288c73016c0a4826d020d00560e280148c67009c196462b808e444a00ac62b002a1972315c0150265188e8cc8b488c0312b40b245898aca2ba2104c0b3040b0eec04f4015800600540ea8003044e334a0c1c5db0b12164c0c14137a2ba15aa00ac1d519b9000e09b80150006464a0f3c2d3175d00560019189026e000c15f80151a92086c1698d4c826f005409b81e71aa1060e21e84aa826f04dc0c181e7800646220c1c0150456358209bc015000604dc8c48d50826f088c00a8003026e471c8c48d4a82b7467c30741378ade025c11380150006176c6a48d9f236e04da031c16d09a100560f3815b2346018c10c8063002a47a46e680752366086c6db415b80c6079c32d91c70c55018e0f3815b00c6468a0adc1e71bb2018c1158df680c7079c00a91e91bd100560f3815b2346018c00a8dff238e018c311401582b6018c00a85910b12060c718415b80c6000c0ad82c304d2079c6f0821b1b5d056e03180150bb6056c8e3856f078218020adc06302b62a84031821d02b7079c6f0406383ce00542c8858900c6056c8c091a90307149c0c1415b80c6056c8e3863a82b7056c031c56f00c6000c8c981e7235e018c8e382048307176c6448c850aca320a031c1e700c6056c31c91a880c70f0c0f38063041236f2031c1e700c607748f182211b45018e1e080970696079c34781eb03061a5410d8db31b0200c4031860f0df21a34319469583ce37946c382ed0062018c30786f90d1a37b4199468fa3c2371232dc1e70cb619766d3821b1bb1196e0f38132840b079c1028dc48c4700542ed8dc905322cd2300cdff1b92197471141e7838a26a4311801503ce15bc6ff86011b4e176c2c885890cb5079e0f386231c0a369c00a85db0b2216241de8dff0a4e1a3c300465b8a4e1a3a311c65b0c451a3e2878c828cb7196c0ad465d85321544599465b83ce0ef41138db683cf188c0f383c302b5079e0f38dff03ce089c6d741e783ce188e2b7815a83cf079c6d3815b002a0f0470182ed0c4618ce8ef84d28c471a3c37d869907020e541108d090402371a0f3c15b03ce089c6de84271b75079e1e080970696088c11386e51b3e0bb410081e70666340c0f68695072a188c31846138cba0cca00ac613002a18cc32d91c70ade18048c082251b8d196e30980150c6615bc32d4613838a184a351c26f0585184e00a80030ade184a348c5db071f01dc1c746139c76056a00ac633002a0f0c3098dff2346000c31989e30c2718cc00a83c30776184c70291a3000618cc00a83bb0c2638ec70246138c6600541e18601044a00541e186330c261a448e391811b8d1a4600a83c30c2618cc32dc6010c73087c8cd46138c66184c8e391a51b8d184e3198015078618041df83bb0b22162429386130d221a8c32d82010c711a8e2ef8079072a0ecc30e4691a3862d2230ecb151636159458946138c66005400181270c26187432d82011c76371a32dc633002a0f0c30082291a05184e3198015078618041df86128c3b00b4176839500fe187c30e86e90df61a44351865a8c67088c3194afb80ce47540b2465d800a018a32dc5db06960ccc32d83c88c6708ac00a91e71baa01d48d98632826708741138da2802b19740998e0d002a468c4d4c0031c75197600a865d1352089430049e39c7637fa4d4c2230cbb005400185890b2604cc300865d238e37246e382c3057e460412e826f058a0b5c69984411ad202fc2178afb024e2ca42b48b2e8cbb005409986010006056c10f8229057e0b4c6d146018c02385231cc2291b3d04ce00a8639238e04ca31cc0150c670aac0ad4631805a0202309c2291b65005659c91e9002a15ba269c2ed071b0d2c19a4015802a390404b8e2b09a638343098dcf00060b0c1a580151c6e0bb41c6825d0d261b7c31882211b7a09bc727865c8c27000c15f91b31a4636f2269c015012e34148c2438da3be0cd200ad1e90ade00541c6861308c6177c2c485dd0b260f047118e0313c6110432e8639085e1224593821909a60b5c6f2461388c615bc00180970782380c6e582bf2366079c6d9821b045e37921c6c22308c6176c372838d00ee0f0400d838e802b049c0948b41002a34fc0018d1f1c1a0b0c15f825d058a2bec3094015967200542318b410252049c001865d1c060b0c15f825d058a2bec8ce8d72802b118c2ed82991352))) (q (q (ReplayFast.packedGroup 6 0x1d479a813d1ef13cf60fa81ef1e793cb6376866115c53c9679681f1207d1db603a876d1e4a04ec09e8f689e4b1db403880751e0a04e47924f1f812a0b0c00a4d618a521402400c3ef08211d0e03b807308f61d0a391c8011ac20b547ab47138e1a1c4c06a87229ac33d4477d813b1ea520067aa82991ea11fde20887d5849e1e6633386b0842701c403a82128e870fdc23b473d80e201d410a4267a3c21d0c133801d012a041c15d873d052a1d3a3a3c2a70e8d1cf608b873c8e871e648f087428f0b0a9403880750fa9099e13387548edb01c403a80731e3a3f5409f8f5e8e871d0c3c282b10ed9099e133807500e217b410a81cd04251d262ad87488eab203c2ad87548fab08bc10947799002155c4074747833a085239ec11500e201cc372cf1f2371099e04a801d021e472c3cc8d6104ce1d1c37282c3012a007408791cb0ef237a408387f700e21cf478f816b0faa3c9e7c2813d1e853c7e8db8f6b027a3c9a39ec07100e63fcc7b18f1f0faa04fc0b58fd68dcb1e643a387790b5e08ec079809500e20aec3d482ad22aa09948db829f0ce219aa133c095003a043c6b08de90f3201c403991e10576099c39e876d024e1e141588f631e3e04fc3728fd684cf099c3a1c2ad23bd099e0798743024e16bc11d807500e60a7c7f486730cda088413347438b5e08ec3a1873f07de0ab4132866b0ce218bc87c854f0e91478e8a28704a37346e47eb51e1812a00741478106a3bf0ae43db51d787ce0eca6b0c01d012a35828eac48908cd472e03b807323870ff423b47f785721fda3f6d1570c611f563ea84510fd945562d7823b055a45528dccf63027e3c7a8dbc13902763c223cac13d1e551e3e3c7855d0f2946d6080818d87ea10f20c5c18b031a1672365c6bd0d9612e28d9c4a901220f928d7c0b307c917fe0bd85fea35b143c19c4eed896212d477651ab82a204c28d4c5b10be54696057814d013d462681390a523120b7c16a908685370a6c3174045808a01ba8d0c53117d146762af8ca8a33714bc2958be4a333329c2af89e48dff1bfc375519780b210fa8c9cdbd21fd46366be833284031adc30c4009840200227e3c0b101463c427e2cfc51f8e142c7d5518b869635f419c518982960b028c2c6e90c3d01f68ab807c8dc702fc37180f6999f00f4667518180ea027a313c35b081a189c030517d817202fc77e46278c4e036a8bbc4e522bb170c2ce5131812615ba896c5090669053e0a780c9021d447e0a882baa233450433f511387da110c20850f787da110c4fa84110d5a1c12846c47f0835422e1fe847281e3030c09840eb81e2003c0754e4185f6103a71bc41b1c63165c27f4e2b87ee45e2711c3f708350cbe2a085d8864b0c94009832e9c2b01341d282f1064d38362ec858b0a0138262cc85029c0b122425c4e0388f60fdc20e4dff87da160420742a185620a826fdc1a904b537de18e8420888317142204df3862e37be1fa841e9bdb0c5c2114de987ea10726f2c31d0a0537863398ddda282077a6ecc44722ed37562c0848b1ba71b2c25b4dcf8b8a040421d4dcd862e13fa6e5c4e300510dee036837a9b931b2c36685810d5610442ba85ce9b8b37141274dc789c613840144dc58aee173a6e1c5a10bdd36f63a982ca9b7703540a14db7a39e18fa6d9c239054536be35585ce9b570fbc2354da780e2028c04f4da38bda0eba6cfc47d08ed362e026808a8df702c437d4d8185da0d446c04205829a02c41024d87885e46e489580fa9b0700cc1a28d81866a35f60ad80609af735cc848835b211535ce1a2834f211935a624e83fd08e1359e0a780c90261135626a85e5099d340e03e8d0302c5358608a81069ab7098407a4d5987fa11e424984709aa3030c0a381309a9b183c0304d4b806201826a4c4e90b3935161fa841a9a8310ac07b4d3f8ac201fa69ec4c502e90f3635383cc9a7304540734d3782ae041a169c2d3057534ce24185ee82570a640954d3182b24492691c1630c9e181268fc3f522f13426060810e9a0b055402c91e49a0747043254cf5878615c2314c6290c3d33c61b084b500ce33b68ea816299cf08e414e4ce38906107266ec4b502c533660ae812299ab009c194462581ee469c3124cd3885e03ea667c40d01b5332e0ac82c0998f03dc8d0812c9987097415d4701a3a6018237ec5a50b3e0a5a37dc4c502e51be606391788097012c051820d01111bc68d38e4e8dd3474c02f46e7884e0cca371d19500bd1b8617a82f30b391b7e02f91951c9d1b7688c83e68db314a489846d7800633c2368c361225918de2cf86368c73045c31c46cf8de21b9a342c6f10dad19b6378866c8c831bf432046558dd21952314c6e90c5117fe37c85fe8d071a1434146778d0a19da333c6850ccd191e34286468d931b4436746c18da21b02357c6d10d5d191636886448d8f1b8436c46978dc21a5a2bec7010af919e633c86dc8d7319e436446b78cf21ae2353c6790d4d195e36386568d131b7c35b464f8dbe193a301c6fb0c05194e37d86888c0f1bec329457d8dc615f2004c6070011181630280088c07180c00445ff8bfe002212ac04f04a932f6058911e871301dc1c445018b42140212dc5a504b50e2e03b838a837b016c0de41eb80ea07aa0f2c07503c9078e03a81e28bb3167c2ec441d8b461072239c5db08e511d62ed847488ef) (ReplayFast.packedGroup 6 0x445c12b809901e2026c90f8417063a367c255920da41a47c42a3521f802e002c077521d81320afc00a521b8036002c2d185a1065547a68cb91e90fcd2ce600d800b074e10641934691802e002c2d285a301d9079e04d805b00ae006c34881e71671197632e81dea3df1b343fd50458132023c08e816e9f331bb47c8c66122993e3602d906523de418a7b6d04706c24112731ce6306c20d8c86d4e63a1a60d9486b46938d26015c7358e631ecb3e341b08f8e9ccb160420a4e6380ae1a4c7358f9100b20cf404d808f23ee13147c7812306b63e247328725088a1c8470191f50d1e3d947318f6c9ccb015c02c84c502463db400d800b05aa124c19391f507523d94731ce651e191a4e7318351069e3e6c731833d1f321a4c7f3c34f06963e5a7ccc33d1cc60d141a7834b24363e647cb809b0132016402b84c51f16048c7f3921d1c0612aa90ec01b001614e41954f2982763ca290dcf9905aa124c7cb805700b2006c00584c51f163dbc0918327075247d47898f671ccb04ec3854e6380ae39941a68e631ce1399602b8e6e9cc7015c02d8e630436075c73252198afa1baa903c42d0e4939b673783471cd9336602b805919b11b3619e809b011e015c25684fd240e1b341f38e6c8d9b12b427e8715243211543668733051e484a90cc4fd240e0cf404d808f00ae0f9c77546cd88aa113c22487330fb61fa40718fc30eca17143c084bb0d9a453290bc4df0a0148562cb858b0879484e3a6815f0f6548260eb9096a40f48241a7920709fa0cf404d808f00b60f9c908d06b03ae483e10d9096a4131c5490484551029482627e833d241148362e08fc2a413026c047920ca40f13f419e809b011e481c9048365241b0f9c869520b851203ba904c33d0136023c1f390d6a40f0d3c1a884fd067a026c04783e721d5149633082528a4314942c58520a40b120c6f4520387d217428fbc33d0d253ca6016918500fd18a609f86289e433c847ec813d1e513c8609f81391e4113f627e809b0132480c1b084a923ed37de1fa84831bed47ee2d485f089fb480c1ab836306c247ec19e87310036002c86d90c109fa481419544fd80b6419400c84eb09fa411c01891cd02f61844303819503da08840f2907ea40b016c83280991f861714113828f05824292901d1fb078e1c5402b920308aa113c25a84490f961fa43ed87331d26120c08e8de8a40747ec02b8edea403089c2fa51fba3f60d1c1a591ff80b6015c75591fd83ae086c75f51fb86920d1c1a580571de547e6158916887030bb41c051f58132005c8bd4e5981320b4416047238e46174272bce571cb204f47434e57827e04e472b462980fe18a406d51e18cc6077a8a4c6530c211c568f0871523ea45248fbc0571de20d2c86c51f58e2a0f148fa82950e3d478638a83c5052a47d48f085bd1f9947d602b854506f1360e1748d82a3e316f47e151ef80b6015c1a383611d4d1eee3dd8443089e1ee23ddc7bb088a1f827e5c09900b23f2c13082c121611c568a48714a3c31ca47e6871f1f86113c39050f38136026402c84a921e6129a7e6c7290e3e11243924fc380b2063238ac29100b63f0c83680591f9e026414a82810e2a098416090b49f87478402c91ef1f9a0a548f480591f860d3c38f872908861c8404d808f00ae15141bb831107c947be14891e1085a0a54140809900b6419c38a82610582429a8f4c05900ae3bc4741842d1dc1478602c843f23bf0a5439251498136026402c84a9094e16f4879c3fd0879438600b800b01d141d62ed809b011e45241f05073a1c241cc833850920e9438687990df0a164382879c50d0a1e43ca8ebc56f0a49472e15a915923730b24897c6830e1140fe330824e9fd308b40ed46cda2821b327f3c72d0e3e0cc43924fe180b6137c29147018a820caa349c09b011e0f9a309c6150d260d2c30946a58b2e166c0c7469b85d20d0419943c987921c04352404180820284037468b8d161a6a097c463025d3f76047808d05e20144014411182220422745c05106f20ca26b4c45f024e461c745438588fa0e146b44cc7817e04e46634fd78646013c2814fd59b7a17427cfc559155d3dfe266919722153de660e856113c13dd62ac8c189ee302c42684bf78ab22fda7b5c55911653d867b08674917f215c41680d5117d3da602c805702d6048a388c70b0e4203543884f618d82119a7afc3f50b8a16727aec5fb225d1fde2ba85770fed3d561fb84c508e635447014f538b52172a3b6c4df0ed90c6e12080df04b50c26184831b00511a36007868c9e6b0ad41654f1f80e201d40d482148f0b0c5c1bb476d8a6e13fa3a4c097011a01dc03891d68e5f0f5c26b47278a7a0dda391c6ed0cc2077a387c15d028107d60fa8785051e1c3a38cc24f0cbb199c37b85ce83eb07d432e47138b8210f232ec28f0e310b5623f8de883eb0a141478f1f04ce0254046801d001a039c39782df05aa0b6c0b787490e461c9c0fa87130b4611fc32e4727803a00340738071024e0a643938f0903e23dfa391c2d505be1c5c00e800d01ce01c403a80730eda049c79a87271e0a07e439147278e261d0c39347238e463dec7b8826103823dd23b6cf1d1f3e3f9c7f4826103f23f840e08fdc8e5f0a3c386801d051e003414280e70eda078439741f580e201cc77e81f103ea3d840e68f5c9ea30ae48844f3580e2)) (q (ReplayFast.packedGroup 6 0x16402b84cb1dbe3a042178e61a32e1f9a265c0031cc2079c2654e6d869a0d6476844cb890a39b48cb805900ae3a145998ce11d7639ec21585ef0132015c2fd84cb0f4e3a4c16391fd0e493a162429197084e1f9a738c5970a0539b62f38ed909a139860018485232e016402b8e6b1d723982348c09b011e0f9c170c5fb0bde0b6c26841e780ae079c1708e6b1cde0d340eb8e7085c3079c1708351069e075c7cd42e19f1e0d940eb8f9284af095c7f38f6484af015c7368e6a83cf000c0f382e104ad196e2588e9685c3179c242833d0136023c76c865a83cf079c12b41ad80ae060c36c81ad068e3bba0f3c00303ce0b8419e809b011e075c1f383e3039a08cc2fc839103da3a84742869306a20d3c1d4904d0d223d3a742c003090a465c02c80571d0a3a0475cc42f0fcd3a16001805900ae109c1a687e90fd63a1437792070dda0a2413f86610ebe45343ba4ea1811e0cf404d83e3090a465c02c80571d423b7c73d8eb388561f9a750c39109860ea47508365208e1a447a54ea1a0923d34348c031239a455c04044c3898643041b290c489870d6c1ae90da83cf121419e809b011e079c348921b023a3a8426883e709851b36713835b1c2d1a4e1a28351069e4332261c4c306960d141a790c6898738941ab8e1683cf079c2f74183869e060a260c485232e016402b8e991dd63a04259842f0fc10b66242919700b2015c7498edf1dda39ec21587e084af08b402b81d704ae1b4416c8eb31db90b661a6834f1ddd095e0d681831d6506b602b86d91de5060e1a5835121d5000e19e86cd0d2647bc0c184c306960d141a784c104ae0cf41a58345069e13047608351035a000c2f78ed90132023c16c81cd03ae413481a803100be185432781630466082c0788f4f0276400a6bdc1d72199130675c90cb0982431a12bc18309861a4c8f781ad1af6095c76c84d684af060c261834f068a016c12b90611ae7086c6b942578306130c1a7835100b6095c15dd06f0436426a12bd1ef0306130c1a78d7b00b6016412b8fb104363eb212bc6930306130c1a78ed90d9a0cf404c805b0036002c15d90552026095c0e99041006205ec8e686110c2a181c327816302ca0b1415481ed032a03c42758fef065204ec1d48f4085771a4c0c184c3069e3b64366805b0436403c0e990390062017c30a864f02ca0b1416390590132016c07882bb1fca097436f4d7b867a0d141a78ec1035a35ea760d21b1c3535ee00185ee89871a4c8f78183035a000c19e84c31d820d6c1b090bf1c4a35ea760c003067a434c7138357218235ee75c91f289871a4c8f78183098606b4001805b098235ec8328e270bde396416c805b20ca023c11981ff044241fa72cc21b212135ee0c1836523de1a4c26184c1035a000c6bd8e2d1d8217bc7f48e5921513fa602d822720d13b067168003002e002c13f8ec10bdd3af62e291b49af7060c1ad8ebd1fd2075c6bd4fe980b6086c82f4ebd811e0cf404d83e323de1a4c0c184c3098206b4001921b1d7a17ba798c44d088a1f6a75ec33d0d26095c00b800b01de039c18e920d052a1f9c22688149673016c81b8f310f6300c40fc91850c61130e0d68003067a4364714835b06c2430c86a8b391fd213420d6c1ad0f623acc26190d921260d940eb90de9d67398c0eb908f06c242423d8c34b06a20d3c3d884c3241243aa3d8d0ef03ae42620d6c05b035a0d2c1a7821b20da130c83541ad80b6086c83384c31f19060e8f78693067a015c8f48183035a1b647598edf1dba3b8c1a98ed11d7a17ec2fc84c703ae3a4c75d922124020b1c3d8520180ae02648fecec504fe0b0275ec0571d7233848f94eb380ae1b6475e805b00ae3acc7554ebd80ae1b648f48183067a026402d834706823aa47778ed523fa17ec2fc84c703ae3a5c75e9221244a480491187b2a44b026402b87b524470b1c13f82c11d8d48062d486ef0dd6440c90052218e361cd439982c7243b1bfc37751fd9d72015c67491f389ae3fa62f78ed9823a005c0058ec184ae039a75cc01b0016106475bc481064d06b619e809b011e06b41f14ea39dc60d0476c41ad80b6015c0d68ea31dbe3aac76b83431d6747f47794ea3835a015c7518ed106b2015c77181d71d76016c10d8ea69d47016c02b8341069a3a9476c81d704363ae2750c05719d60b46670834119bd0966675834d19c106b68f7869323d213140c1833d0132005c00580190752486c168911704ae096475b81cd1d463acc077831d035a080c0788ea09d67005c00580e69d43015c04c805b00b209fc15d8eb31d423a047558e991cbe3a3475a8fe91d913ade34991ef23d20ea419e921b05a209640c1911704ae131404c808f002e002c75b80f11d4608cc0ff80e70132016c02b827f05763acc7608eab044e3b22759c05b00b2015c73d8ea71d2639747448eb31d8a3fa609d91f29d83016c02b834d1d5a089c7664ea380ae3a8a75bc2d100b6015c7f44ea180b6015c1a6821b1d59096675b82591d41060e04d809900b2060a12cc259002e002c14780e69d6f015c910911705b23a8e7608ebb069a3afa168c33d24360ea48f791e900b6015c0e9921d1d42488488b82d105b23adc1138ea2a443015c0f38b269d4308b475082a5042d3a8600c81e500b6015c10d82191d41487e2d791c922994876349833d243647bc8f4839f243a) (ReplayFast.packedGroup 6 0x15c00180d100b207fc091873084af04fc38541ff810607fc8ff81ac83ff020c001833d0136023c1f380b90132023c02b8017001612b426291971de210bc04486350d721d14247845f22f63a3409e84631cbe3b9c1d1808a83cf16342cd827283cb026c047868e811310bc07b40838112020c001833d0136023c0f381ff03ca42441b0908f07c6095c79f802f07220b64308805e85b3016c829802f238201fc09e82e31fd907960ff80030106079412b821b1f19079602d81e505b20d9410d906883e3006c005839f094a380c19341e5805e0cf40f88f8d238a18448e0860703a63db40f28f4906c23d2a0f2c17b0036002c0f281f907220654275832883e3026c04783e30722074c10d8b3883cb0064040817903da07c40f2903c84af023c00583a9011507fe04480830006095c8fb84c50992015c59986cd05c207fa16cc05b043641920ffc09900b601640ff8fc120ca02e48e2860f234e356c8528e591ffa330c72741ff867a026c047805906b63eec05c91c50c1e469c1f380591f7613146a090c283cf07fc0eb81e684af095c1b0835b217d095e860835721a507fe0eb82df045a057402b8b33067a0264047805b1cc60b640b682dd03fe09fc12b836520d2088484042d98136023c36e425780b64624113906483cf0cf490d8e2d06ba385a044c0830112079c808825706ca409a12bc1d72055079e044805b0436402a044c08904ae020c001802f00b20b6c7df80b9238a183c0f391a7095a03dc16c90d285b7020c001802f03ce12b416d42578112000c04c80170272095c0988ffa84af005c04c800301060d8c098825685c7005c10d82272356421a12bc13900b63f8c7ff81d704363fb2044c33d0136023c1f38083000600bc04486e90c99022625680830006026400b8163011204c479040898272015c59980d10132023c02c80170016022c1d483a304ae0b8c8bd8d590112385c7dd91172186048c860842b0e49022602b8b3306b6389c047800b01160e8c1d484810112034402c8057222e11c409184230b361c44390825b05fa06a439542e39fee0d6c7fe4257811e002c0448139005e026402d8059002e081c10681311ff23f7c7f58ff71fc63e8417591cd0172095c308408380ae000c26080831dbd0b6e25984fc852704fc03f425782fe180a041c057067a0264047801b00161894204844f081a114c768832704ae020c240817302de0a4c3fe425780ae01640688099002e048c3dd87250e523a2421f849322f5020e02b8ce11666020c2f782e302ee131c2fc80d9a32e1fa2041c0570132005c16d8ced00ae016473d80b901ee18b48c791c10036002c193839100b63a9c04780831cba0224103820b04ad020e05c8035027a020c06c81ed04920aa2312c05701a2026400b86290c4a45ec744462580ae034431486251cba023c005808b0e821e443ef81270f251e4690287d3024e1e423a0c745240a1d023ddc05700b20344749812302721c2a312c05700b239ec05c91f51d121894734462980b2380c3e8843f090a124c38a84cf8fae11543ed44c18006015c02c8e7b01a20cf426084cf1dba3b7c368842b089a0d4c7708ed10cb61eec26b86291cc23b1402b805b044e3a9a734c035027a036a730c2db01320afa72cc099002e04c2676c1311d1118a632d80570c511eee02c80570bae131c09187328cb7006c005847f1d6d18a66708b330bdd133e001805700b239ec26084cf1d2602e4068833d0136023c1f1839109023b7c09184450e42108c1d48e5d006a18a2267c05700b239ec2628ee108563b7a265c5970841130602b80591cf63b7c16cc42b0892113438a87fc850f120c1fa842084af086c1108eb083cf33b402f417983f20202074c48f0d7218d2001c1e7000612148cb833d0036005c0058179090211fc1938257050e03bc14480e8851b16b42e74257802e002c12b80ef01d20a3479887d108a61fa212bc05704ae39ac1ad8f8884af0d3c1a08e6882f305e40f38003090a465c19e809b011e016402b83e1074e120c12b82871f9a0b64091829302ed0a1e02b8e6f1f1e0d147c5425783ce0cf40bc809b011e0f842f285e90bda41d48fa83ab09060e9c1c883c5000612148cb805900ae005c005904521c203bc146828705b2095c260842f1d020d147de44c18fc21f443a287e90f4e37240af84be85b30cf43dd8f310fa1095e02b8edf204e3d2c7948ffc82f3079c0018485232e005c005825702f2411426082d90996434c81383570966430439484192415132e19e80590f760d6c1b090bf1f7e106421587d0898312140bc9045232e0cf402b84c10f760d3c1a3842706821f4420c8ed4898306b402d84c1069648420bcc0170016135423f817883cf000c02d805703ce132c12b8e59099e3afc10d8eaa899f39842429197067a015c1a38427099e3f343f0811d0cb5133e8cb84ce9cc3015c242919700b23b7476f8e7b095e10ac3f084cf899e04743924e59890a465c02c8e611cb20d847df842b0e4a0a5408e87e909aa11543f04e599cb23e32730c05b069e0d2c907906a8997079c001805909963a141a78ea11cc23ace10d8fb09cc3000c742842f090a3982750c485232e016c02c8eb91f593a160018485232e016c02c8e8520ca3acc7d54e8583ce0164742821b1f5d3a1600181e7090a465c10d8eb32121132e8fb8003090a)))) (q (q (ReplayFast.packedGroup 6 0x3aee2988a2c9d7314c44a94eb7871e0ee41db4eb3813a0b02758c5750be920c60af88308c7701dc20d841d05e218ea629c48b18a536be2d48dae9aa335442684c5b88aa113462d4cc3998632d2752c2ad23251f0600187c09d432fc4658852d1951374e35e8dd29d13155c65443d987b2027a742c15d059507f60fe85ce9d07040421f4e7f8b6a0ad42f94e7d8b8210da00dc4dd0b56006a73dd14f19cd39e60ef91650ddd2f565ea87049ceb10040144e738b2e162c21b4e6b86261db2734c5cf0e031bb433085810e01398e05883e69cc3198c8a64e5d8a82203272dc6af1cb51fc611787f09cb7113c2084e598b7a10da72bc56517d139562b28c489c9f035441b4dd9889611545e0448f880216720c1c183091d35ee06a88209af30b3c3a985cc99830fb46604d73856217ca6b4c6ff0b9d356e198851096570ac45954d59845e085a660c0d519813506189850299db14e42804cc38aae329a660c5ad1bb132ce7cc90fe97cf0c845f1c1ab0a052f5635586ee9673267c06a8c4c9667051c04f4aa1a2824532515c0d5105525460d085028ebb000c3ae480d834214123fec44f08a22f9a3fcc1a10a011fc60d082168fc3057c0a047df8a7a14823ebc06d02451f4e399899a8fa3150c28247bb8ef62eb23cdc55718c11e5604881eb004604c23c9c44f08a2110c5ea4791889622e23bdc55717451d0611882168e67155c4c8472d8aae323a374c6e9095e12d46bc472b8aae310a394ca6d0aca29d2380d16108211bee40685570ffd1ba66bb84b31c891b762278451145d1b66228885a8da3299c366c55714e11ae679e8f248d270eec8d944358b5a10d20bcc03702f1130e34984c28d4711fc7aa46918b463d7a347c52b23410b660a982d885b70b5416d4293806a0a4a088c1490221196e0aa86a28cab0ad48ac4629829a1bea312c5db230e054400a460d854e3c7a304c2e9066d16de1e0856c89fb056425344cf8992328c2ae8c1c899315642ab8c10886b111c1f68434898f3c9c7f944c1904a208c2298834856f0adc3ca8fda897b11fc20e44a38b6e16b42d98cb28307060c36c448f83063bbc3688ef288df28ac5e280d512a1060e0c18e6288632f9c8cd8be280fb00b403e440f87ee11ca19dc15301e1095e273802880fb01f402f4181830206f20b7c16f1eba05b20f8c1f10fae112c3e841f188a2111c3f041e587ca0dca041c4db0a56006e90c85cc8007016402d801b0106000c0f2834f1f5a0d447e881d71d65079602c80571542034419e8099011e33047408347068239fc73c81f103ca39f472a91f70cb6095c8cb86911d06109c19d87e90bf2134414a816c8677016402b8e810132005c22986290fbe118c8bd8e7284af016402b80d1098a048c12b8e74864f187c32a819485c7120c21042e187de103a16fc60d0be10b7630485d085b311bc8bd41ff811e0a3c11941ad8b423d7200dc08303fe0d2c1a7801b035a482402d821b20d5006e0ff808306a20d141a7805b05b2020c00181ff00360cf41a7835100b6079416e9035201e075c10d901285bb396402b80d100b2048c38582b7827e04e4791401b80360cf404181ff000602e406884c5232e0b7c0f882b70e4a10bc16e42df83fe020c1a88345069e016c16cd0611af635ca15bc00301a2006c7b484c5232e0574256833d010607fc1a78351017207c416e842f01120b643d386350d72174424886f70d060adc16542dd81060d44001802f069e016c877906d21c60bb48e2860f0bfe074c82542d9885e0b7a00dc08300360b64242842f232e0b7c39242d98106006c16c81ff069e000c1a580b901a2016c02c80570e2a1ccc091815d097a1b4c34191f720d60a3c3d991c50c1e469c6ad82ca85b31ff416c871480370cf404d808f07ce006a16cc485085e465c3f0401b83fe020c1a8834b069e016400d843f090a480c16c872885b7016421f809b01320b8a16cc05b20d60a3c13f8fcb0ef5006e04181ff06960d3c1a290c7035a0d4400180d1067a026c04c801b00160b64198842f086243a42e584a30dea380c364832b096e14e43fc42d9800607fc041835106960d3c068805900ae1f8439285d102461bd40ae86c9097d07fe041800301a2015c0ff8347068210b416c8ed505b60b743f0845505c10b7619e809b0132016400d800b087e0b7419382e39c06129a170c33d05be3f3216dc08303fe0d041a3805705b23b540d68003085a034419e82db05c2477c00d800b05aa1c02170c057013201643f4843f09261d343f88d690f350b6e04181ff068e0b64001834d085a034402c84530c520b6c21f82d5090a1c843ee8f69243a0adc3d242db8132015c3ef87451ad21e4a16cc00303fe020c1a6842d01a2016c02c82d902ba0b6c17084c9098a3da48cb87a7052a1fa422987d1083a16342cd82e305960aac1398775056a1faa171c67f0d561bbc3f542e1867a026c04783e105ba1f8422a82df852a1fa216ec059087e48142428715099e113c22987fc85b70164392843f090a131416e42d9885a0d0405c80d1067a016402b81230e4a10fc24282dd09260b6c74880f70c5a18d48e091db05b10b6e0f291f505b50b76394871508aa1cca16dc0571cae1c2a16cc341067a026c02d80571d4a0b64396850f0ae23b6a16cc09b011e015c283833b07c60014176839105263b4c1d18e5a83ff) (q (ReplayFast.packedGroup 6 0x3f3438547358ce21f3a0f8c0d52299079600187b90b1a026c047805703e245e43e281e500061ee418b87348f9f08e414f47358aba1f8a2f8c3170f9e157440242618b4e17d42f882610a1e1e042e1880a8e4b1cd42458724a46b206424587e8a4671dd42458782900719c414e47cb8b7a026c04c87c11a3e465c3e584a71c460c5c2ae88028efb120c20d47718ee215743be523181de048a917c28f0e6148b600080f6a457016421e457d847215f26a6c0310bfe3532914c47b0bdd37fe6ff86eca44f062c0f547f1854a1fc2847c53d211d475623c91d482230304088518d8c260d2c89480f7000e00048c6522588fe135a911c1a1242d4886021806ea43713fc7cc8308a43303540ef5211854e17ba907d16f2287450c0ef4dbd9b7a1732834d0692335483665a855918411bfe37f8f52a4173fcc1138fe4a41301c403b83b4a40f01cc03b8476a313130c76b91891de5480e081843ca403118c1c0448f93b2123a8ffc31d09fd47f626f8f64a3ef138418784fea3e7071413951ef89c606640da818ea3d334643084c6b8b5231aa8efc48509a14686158885ea08f0fdc1fd917a9f7f138c0cd850081db01440764b9f9f7e2e7c63e4bd5a3422eda5adc5c5208d128e2518bd496b32d64223845316b54756249908aa323464406d51b9892613428dac30f07f2108283bc5610ab62c5281dc5770be93cde2b0855b16e11ae635c90771e6e07e481d51a980ee46a28d9c2b1053d31c61dd84a898af163429142d785ae11d21f0c09107c1300662b8c0118e146a61788028817302e407b46638cc6093284cc09121311186338862f08c20a7a635c4a318d546865aa82ad15d5466e15882caa3130d0c76f51618b8627642ce4aa5a2c22a9281bc2b114f5405681b9014a10b03342ce448f8b8a123a11fc23f048200a24ecc243210926ee4dd89d9089e272a842c2450051227e44c8451113d414e2d490528533421485b829920050b7e2d482de954b2bfc15c8aa4897f0f1c25f4b9f8916315a5b1c31b04b608fc0144b5f8b8a1004122859c95030ac415a8a809447288c5b18b85089e2e7a511ca2308a611445af515d9cfe45742f94b0588a62c128c2c2b105394596156887ea2c72bc415c8a96a2c30ad48aec2b1151d110608284409e5b2e542448b9e818b0314063859c950b08e411b8a8498db3cb43774bd58b5631b2453cbd523f520ee45388c2907320ec229883896f3114c45c4b5996b211345bc48cd8496104a453c8a7088a233269bc43d1a6e10da89dc5a9223316b463a51078a5629b2874c58d083531ae2d88c6aa1c7024416050e18a5a32ba600c37f180143562428654a1870ad4164509ba25e17ca84cc0930955424e22588c89853112c61444e58b82167412bc4e504ad37662738dd8941f284468f8a0e9ad316a46b44daf93ea36bc382508f8b8606e4843c4e50a4542060368376a0eb1aec8ad4f938b5e3e4a463c447118d4116822865e93c327842ad855713b541be32a91511ebd41a688c824e87b30f441ec50678a8a18da82fc0930951414e88385ce87c302741f0504d8a7e18da825c0cd021505d60588175209302741f2504787fe1672822c6bb08cd37562278dd522753f2e1df838a9bb306dc29143e987d2173a62fc5a109be4572613c3ef23a926f64de8fca96fb06942824a6388a2114c44f4a3f9896156c4e44a29846e16bc131469f8d3e10e2511cc2716f91b7636e8a2f14c6113c52346dd94521b7422a8a22945328a42298a3e984f11545ac4bdf91c2229c22788c28e3f000c38f479397be1e4c6ec904497bf309c62f8bde984f309c61f844d1785317e2238453179d2f7e5ef844518bd41166168449179141062d485af0b562b7a708c4e30332140a6e9ce11090e374a81ec56f0a3940e642a844b10a140de22584551135405644f844d118d12be25790b3096a4062257c4b1095e4052259d017216212cc85a50118b5e16b454c4eb79d6e0ed2805c2f107153fee65b855b13cd3de67bc85590ab62702642cc850ab6274a7fcccb50ab627927fbc55b135514e62e181b909be14e428f4fed8b1a17627f5d1b90be53fa624691fa937b156c2ac89bc9fcf034438c4fe38ab6275a7efc5c913363f6e7a58cb49c4711ec7114e5987ea39624f0cca30abe27827e6c15f09713f2e604856113a92f46225845517a1314e2448c529f83170c273859c9f7f12342448c5e896f0f1c25b4d7982be35e21afc35f06b20d3485f4fbb891a31627d8c44d18b13ebe23d83f70836380c1788fa180a20ca27ccc4e30332140260dc5a90b56306a556c55915593e4e11b862f22c53e360af8f26959711445654f898afe160c28e47d58faa10527b6c48b0be13da6198852f089a173c37986c70a21372e11b85b90af9297e2288a5e9ab713742b28d5a8643141428083211b953d962e18f289437286c87f470f8c8a1c3a790c5ab1e413d7e11b824c9eab111c2288c589e9b324c7a5c4511e9303547344f3f845a083a79ec4511cd13cc61dc84cc9e5306e42914e698fee39a2793c2b51cc132367938c8d0aba3022793c5590aae301a792c2f909d13c8629585cc94cb28d42ac8a649e3f45842094eef8aca46a2776c1a1041d3b862238976943708dc50d4edb89060e7c1dc841b07f20fdc1c74ed987720f9a769c1df049e08dc5434ec182be23626acc2a51ab1) (ReplayFast.packedGroup 6 0x1fe0368f31067a11bc19b802f00ca02f4307919f00fe38e416c8e2c80ff0cf4237806d1e620cdc01780650c224704307919f017a074c0eb807f12da04fc344cd6f05b235c203fc02f0b4601fc206896e80ff1a2403f896d867a0e5668782d91a1901fe03f813307291a2619e8d9105b225b21cac33d1bb6378c1b482d9072a389219bc5eb19e6332465d81d303ae04fc666821719ae07e447940bd80da0344798827f024602f4344813d066d25b66868d8f0266377a19bc02f067a019430891c1066e3432344c57f0b0a1a2205ecf3101a201b413f81230afe161405e8689829e032421b40bd9e6204f419e802f00ca184423791c1017a103419b8d151a1633fc1b48cf11a210cde0178d3f00f902f601780650c2a1a24308918f0c1e467c23785a10b46169422e8383120225b406d85af0b9a001c05e86eb066e136c6e542e785ce0cca798cf310afe161408b843c979317a42f18a2f82ce126c26849558b3e168c2d28bc9145e03544aa4ebb8bd2178c0b3815909a136f66de8e17069e076466f4dbd86820d6c0ec8ce0937716bc6de47fd8b4a167c2d186dd0b4226ec0c98c450ffa3242237cf911e6a16842d1846f201614c4621446f8b42168c2d2845308de169475d80d512a5402e2d18bc69f233cc42948f910a3a402c79f50598b3e168c6264f7f89323dfa805c5a11fcf239429588e89f9f114446f4f3f8b3e23b228ecf3f0b42160c2bf85a30b0a1474291843d086e06e40ab83c3020e099c0078025013e01ac1bc837707b20cb27d3c20f13c129a62d0859f0b4616945344f919e623cd4294806d1e7e15fc2d18585087a10dc1bc810101fe099c885828f1f22262c228896e9f23121407985a51f22114406a8a609f23168c2d28ab9170629146278237056a1c527b8c57f0b0a10dc1dd837894d3311453480d513253cfe2bf858524553cd62cf899f0b3e168c2d28c4d01aa29ca798cf310b4a293406a897a9e63168c6154dff814e02841bc48b98bd2178c1ee816909ad209e2d185a510a2209c06a88b89b9f170c139446d855a43e416481dd1e7d0bde17b846d071d36be19d847099ab004466a4d4381a237a269cc483063a106a247c48f005133f60ed806d052d33b62e28cd9820210f25d5c5a30bb648a2345c48923f50e0e412827f12290c0617583830d160c02595c3f51bd2106c02887aa95f30fd46e74a9f85aa11fc4f1c051083510ce89c83ed0865202e15c823b053920165d58af905722a7a3fdc48308451fae8978f348fd33dc426647e5971a2cac63a413d827a350c09f8cfc827b04f409c8cfe864f3c4c7b3813b1edd00de01b81f9064e05e23f1c02301cd1f6e05f80f68f97031407347c588be45ea3dac7b5069e0d3474747b59d1a0d4480147b38c4a278a3d5c0c11a710cd617683348f4f024404e83e28f4b033408747a38772402a3bac00f0ee91e8611d829e8f03054c0984775804a0ca2123c027004a091c37044b3873e0f8a257c4af09651dc602191348ed72254471815f106d1d9e26f8cec8ecb0454085c0c10215125624a8f3108e1182e89c860b05191d6e2258dae8e9b034425e42f98b2e11cc23b82f91f951d162cd858f08751ce624183b68e6b100421e4725a24e10da390c5f90bb11c6e2238dff22bd1c562da91e322b1189e0a38131002e369a302c2eb007e18122f8c42b01710b661768332825b02ec09640c981920b62289c02f0c4d103e1748341081a0bfa1c4c0a707720e8c045801307110b6e39a867c83cb11ec207417783be1e6488940d99f221c0a04dc09b245e16f438a87fb00b2015c0bb80d902461c9206cc09b002e002c14a80e68137036491787fb01360264289844b08a211540f287a70f4a1e848cb8d1f094e1e8c71183170aba1eaa0f2c7fb01b2144c22581e5245e05dc3fd80d90a261154228809b0132005c00585c5232e129c2f880e705b61c822f8d197090a016402b80170016048c0778e230be21c6c3b78d1f062e1dc22f8c7c31a3e17c238dc05b00ae0ad432a91cb243a1c2411685290d06076c39c819120dd144e91787fb2426144a385d15103bd144e3b2922f0e1603643a681770a261fa43fd809b0132016491a84a91f4e10b481445138b8a1e0440c8f270f9603543ed4261a25e466a06cc71b245e144c06c809b084a0264254871510321fec385805b00b243648368fcf04c21c1c3648fcd0e991c6e91785130e16036438a809b0132016c3f485c50b821e04405881905820ad485290590a1e15c485c40d9a45e144c38587fb0132016c242871b01b216fc2dd85bd058248cc3f287eb056a429482c85d50a1a42da38dc5130ff6109491a82950ff61094392470b8ff61ecc38a85bd0e35144e917870b0a2612143fd91970e371e9c24587b48e171d6c3fd815f0e161fec289871b0b4e1d6c0af8745046e1c640688cd88ebf016402b81228e8b1fec242874509161d423a2c74500b210fc3ba47458b8a1d123adc5a70b9e1bdc34182cf043a0b2a38dc5130e361d9a39cd1530e711c6e24287fb00b2122c21f875e8a271c6c13f85a70b9e1bac881875b0a261d9c32a87588a271d6c3fd85a70b9e1bd43648fcd0e3648bc3b541b18362144a3b5c05900ae05dc39d8123046e3f9a3adc71b245e169c02c80570eb61dac11b817722d61c623dcc5c9052d1c6e3fd922f0b4e1c6c2e786f50d92))) (q (q (ReplayFast.packedGroup 6 0xcca28dc51b00cd18263048f0a8c03071c729451b86a23c3228cc1c51e0d145e78481c5043a3c1a199d1cd1e010b161a8805b04fa0bb41628507175e06f40c08f0500463c0410c80311e0e0184307919f0666109428b8efb085e2f8c6988f148a2f055408742c59b0200c45e240f584523c62003c093012202340038e53178603d2003cf0d0a2e3c5c018835100c2183c00380f584323c1a003c0af1dfe02cc78880930122469c8cf80310a0e33ec67c8f0d0696462c1c68061084a001c30a864f044608947848f190a32146c65e8efb085e03d478a825d199612a41628600997b09bc08780cb2109196632c806097c73c340558e5301663c448c6842f1e2a089467a8f1897bf467c1348baf1e1a141c28b833917ab0d4478b4bc583823c025e1c0570156027a5e0cf03044e3c225c7c26d1df5055e0ab81089697075478343bf868e3c4a17bc3bf05ed2cbe78587a3873e1e8a56fc1c91e052a2608c8e53069e3c4a531cde10f9d28965128ed70696431a512c33f068a3baa44fcbdf113e298c22a88bc942f20944158451106920164028b4b055a2b7a4e1cadb174e0ab45a3496d92da2a7415c8af692db0ad41588a8692ab201415a82b1151121b63f5916511291fae3f5886c929f2a945ea494d88a2285c22880d51279252e5c2894701aa287a430c55d13851f263e488c4904f3944716850f1b7d205e02480ee85e301342d085a305e1203e02880ee85e30bc467846338b42168c008863290132024285850d1c5d20266e085091b591fae8d088608f93393c42e42d7894e0b5c04f4797815a48823c0c2b5206d1d1e55e8b25055a2e1a39bcb2f15860ab45c7471d86aa434a38bc15f22dd09f63bc87550a5209f40d0850506261b5213ec7bf04fa14a4297922310111c360d187668dab1f242ac880e8d430fb4223841083c343fc8a390f880f7078403d432780e201d43a3407b80ee01c403a807300f63ce478e837f024e1e5a15bc2b7064d1a6e241831d24111a2618b8d448d0f11fc6f646538fd619521d9c07700e20eca16bc5db012e025403b807305ad194603880750bce085213ec27d0516205a13ec817052a09f228ec23920d109f613e8095011a05b428e427d84fa07d228ec00d003a039c04a807100e61c3439b828105221c5c160871d056a1b92289c50d1dc913de09d81628997179431b446f89060c742658de488b300942018d9f0f0211c2207c32317c5029610a80a501150f96271819b1bc90f26158909b23350b6e15882db23350c0e67983031c8501160548044872b149c2a3432d8b0615fc7944303869638b217fd10714cd06ce0bd81b2819316bc8e48f5e8107056c16c403d807a020c064424b8afe161424f81050875020e237803d104e020c2d180d51181020e2d185a50b4222fc2cf8825106a130440d840d08160bfc41784db0b56173404186ed04961b5427b42ff8a7a1472173c5e90bc63dfc04f40c98b4a216201ec28f08de00f40ec81d5038e37c410d8dbe80ff38741a08e2c80bf08a410d8df4807b00f403f805f05ce16842cf80c900ca183c308919f0ca60bfc2a381c903ae141c19c8dad0436377a17fc46f0b42168c70e8e2d081a103c2ae8bc4819336f4261405f85ce032417f8117197a017c181860f069e469c69d85f11c510bfe2d185a1064a0ea41c882ff069e017c6b78d0d0c22470414942ff8b46168419283a9073e0e44032860f0c22467c8e0839505261a22064c5a30b420c941c882ff06c20c0c0648e150792342a064c5e901920eca181c57f0b4616942c28117087a2f0451280d51299032606885e90afe178c2cf85a30b4a161409184d70dba1e4c4aa8303086e1144064813d12950bfe173805f0c1e11bc7128e43069e0bfa181cbc301aa253a17fd19f0b42167c2a38507067101fe2378cf30392075c03f42e788de00bc01d8cf3199a070c0e7807f99a2086c66b403d80da01fc4b681d3007a00bc01d8ccc807b01b479880d1024609fc133807f12da07240eb8cc5007a0dcc2d085a3009a0cf4350832d1a160bfc25a8e2519d235f417342ff80da3cc4068812304fe099c03f896d0392075c662803d06e60cf435085e90bc6135c2d08c8c82c330f43748cff1ae900f619e836905fe00f40b042ff9b52086c6ed4161881a058467080650c22144c329800705fe15741814161881a029c174816107220e8c17f8d470d0e01948cf82d919c9058634d80651992334466b822919ee34141de8cdb07ca0b1c256816108b21adc328469b8c1e467c34d4cc580da0344798807f12da075c0e4853d04fe048c6888369198a35ac69fc21b1ac9331619e81391a7e0e446b38cc49a8f183c308919f0ca6351c70b82d91c31351e206840f05fe0bac7104cc59aa633146aa803d081e45240324d3f814e022c0158d671a8e34fc0328cc49a7f183c8cf8d3f05b2355c2db82291abd34460368f3104fe01fc4b6853d03ae072419e85a10b460dcc0268d0b02721a846c5832d0126344401780650c1e467c1738d3f9bbe355410e911f1bf9344666882290ae233da350cd0b07220e941e48ce919ca338425a86a105b10f2601780650c1e467c68882d907923892688ce33079312d41e44d0b809a16842d18d6f199200bc032860f233e0b641738cf11ae133fe25884b51c7d33c61d2832c92db01b419bc37706f237fc05ec3a91b15) (ReplayFast.packedGroup 6 0x1f3a0a2c55d054e0a9470180d1028a323c4c88e0301a20a9c1528ba314ce057c28e8b44828b15745d38b47132a324c535815f03be199432286c922e6051267dceb9132133e6110829c826304c423b44b7891612da678c2b922b11e6e3cd8c6e958716bc2d48ac299a72e7c6454ccb81ba0384014469f88fe1a7a22cc5b31ed90cb629e832c870f0e1c22c4c57829a34f224ac47909291dc62cb8c5681eb0a9c07a411382261dc2664c02d00c133162e09086825b04e409644a38b92128a54fc3f5153d02f605380bc997b11fc21148998b5a3da2251c5a9094520ee44c883a8e5f12043974bd984863f025e6cbcd17b6122c5ec40e981d202e2652c0a31b15289607380eb00a2388a3cbc11f0f2d12ce1dc84b2839f073c512834f068e0d0476a41cf839e32941ad83531db9329685f83611da1073e0e790c098b311fc2fc84cc911f12041eb8313075d20c6418888e97c744741dd809109512f7e0af86528f4b1e94684841c8863150c2184bd5860e106a5e2c313101b150c4064bc38a861c6a5e0c1a1171f37942cb8d3896fb16848864b7988fe13325b2c2ad0f4204e48c9469f95f20b541fa869e8ea71d4c8cd41cf839e434a5a5c2a5045e3bb2597c0d502812b7e644812713412a66645812713452a266578565196928be1de83e693eb2e1c06a89489137139c0f54899913211345bc48999132111c44d48cd84fe09d4075469f8d3e1342463c43d018234da128c23904a122d62c088cd0c5d22be38a87030e121984338868303be466c66391b29157347c577486d970a0a0c442480388aa457a3f5c54d10051f7e15889f48f230ccc274913f0022039a38dc3130a091bc68b487030ce21af48ba46cb9f02086c7bb4131826204d40a984708d1f0ab415c8b648cb70d1416ccd7d05b119662ae85591949195e6d791c28c73371c0d485028c2f0a9c0d48b628c13028c045c0490115069e0d485ed034e382412d460195022a6228dc4890d96119a28bcb9f193d001e00385170a6214bc6504517a1c2329a218d21b1f32371c1848b7c85c70c7c17143c38bca0eda1e0c1b90fbd0efe2f385ed145d0d5e2d48c8886730a9c6fd4333804a004c07342d387ae4482162cc030aba31fa138c8ed04e2231c45e427188a21e42137c8ab115e114445a41cf944a0d5c76f41c387ea34e20dfc0d522da10520d3c30f064610645b141898b4a48420aac3110ff5043e2c58dcc820f2ff42ae8c5881f745448ac40f985f61c6a07ac1a701ca096a066c1a10ecd02263f5886d056a0ae4437400788621a3c5f7400197863c0c28b8bc31e060714003825d17863c0c1388e53019a000478380b5043e086478c8f051e1a2b7c5d782c50a0e3c3c6c18b2e800f022477d82711ca6001c07a8f07043a3c247868adf06a2019c8d5860f0de23bf207ac1cf1e122f0c78180891df609c4729800723563bf40df86de819b00040578f07043a3c2410c8f05043e3c6410d8f0304e2394c78680cd0c1e2f7c1378f12819b000407a8fc68113022407d8f0d01f2467c000808901663c44066842504e2394c1a591ad05b20ce478c8f0f0a0e16da07cc60f000202240598f1101eb09c47298f1306c2019a044cf0702aa001c04480f504da041a07acf0d04e2394c07a860f239a3c040e18bd500cd03d60668f07084a00041388e53000e467c31c8a89038202d416c8f131e023c3c8e6860901f103360038089021e146c3008007011209b4087400181ea05540008f1100b62b7c07a808904fa027c1de821f1e31000602d80f504e2394c04481c91e2e09f41b1809f06663c3410f8f1903120f0c1e081bd1e2a3c3c12e8b8f085e033416c800123b6186416943339e2e3c3428382711ca60d8c07a821f1e320f0419940f581ea3c1a169c34b00c103d607a865a82a305ec0188061032a195c30b40f581f605441388e5301ea3c341a8805b1e060b4c12e81cd1e0206ce0d980310cb10b4e07a83bf01120b4a1dfc05b178103d607d80f504fa09c47298089077e3c4404f836307823c34199cf0f09a6476c30c827100ce394a138cb4b043609c20c4c189178903e65f18f0901f23bec136833281f3183c5f18f09234e0ccc12e80f9085a3c325f1c269175e2f1610c8f0484df001c0448425085a3bec137810e95bf3c5c56f865b04363c1a304c5070f46182232dc1d71e2d0cce5d783328a330d4489643bf81664792138c1c71e0503ee0e28f02800f2f8c0038f19043e1462066c27101f5001e5f180b70046001c1de83c307823c447868f151e1e196c0de825d077e033477d842f19a609c689582d8819b008c5f1865b037a33ec67c80cd04e209bc78492270665196e003850707823c3c1e18f151e1a2f8c05b8023011207ac78282231e120b0c32d825d1b0e3bea003cbe3002e00740118089013e07ac782856d000e2f125f1cf031787086c78382271e12022471d451b84d63c22199c2231e09073e113821d0a323c0a0dfc031037e3c02044c1cf1e0e02240ea8e52839f0ccc0aac21b1e0505462868f0c81133c345e18f0902a2056478a81551df645f428d8f1706663c0c044821b22523c1c30a91cd039d2f0e1998601844e3c0a0e7c1cf1e01146e1998f031e1a0d441138f090a36465403343e1873e0f82199c5170666469c786851b82aa05440ac8efb22fa022478a43338c1e180428d8f170386)) (q (ReplayFast.packedGroup 6 0xe7600c849b14fa20cc15382a50bda17ac2f0816f014621fc24d82bf098a461c44a815d159e03ac3e48f970002483c61a81bf073a0bec8908c04959f05741fa8a9f05aa034489b8acf1fe6049c4b28b1b19152b3e16a80d1055a483c5648ab78b8a063253ec2a710b91fa61fa8b1a80c71fa40314a3b963606342e282969473179c2f085eb0bda1fa4268816f1447052421f4a1182ba477a4b2c2cb0cfa19fc33086ab1b89255e8b68800927b0a740be8d22913f17b42f585e10bce1fa4268814702dd1db64fe91ed13d512768a0849c8dff47e45a78b468c7b12741588621a07646ca24ec94b03be287a184c2ad0f4109be15882ad124509ae499844f127905168cd8747059503ee0af919a803303ec1408d050926121407d8019028a0ff415382a50c4209ac1848a7d04de04043898c1b0c7a12745b3845116d5127629485cd0dd6440c24e91f9142118f65858451161d127650091f914750c2653e85290dfe12741848b671616255c0af8a22893b2dac44f8b0e861314a437f8f4b093909ae310826b1a0a124c24280fb0b8a00640a283fd0bda481c15382a50c7a3efc1848cd904de127451c8c1b0b9e1bd4364896511050c262f0876d18be3f84122830892cb227c7e68b0e913f2adc6a88a108c7b133c310c26b1a0a124c00c82a7054a2f14310426b81f617141fe8cd904d518863688d3b0aae266c6258fdb192d09ae0a2826b11651276494893511fe25944b18239159d0a4e066838484d717b46828493054e03ec688849f093a34241528171003203ac2e2814507fa117c21e8d6723860a04135889f05260adc04282d68527227c4118b1f02e203ac1499013043a405a149c2931f0208747c24293852604b47f9821d1fdd0a4e31e862105263d0c10e8f40963f01041d18e15039d2c6617e81be959f16a46a88719161603544944ab79402354451d4ab18aae307a53ec96314732fe451c80d51631288e3a98a11981e25947a58bfa8dff28445008a3b14720ac437f492f8aae2d323a9c75322bd24768a18b2e915f035444246cd8a821fe221cc931164a3d2c5aa432f903e035443a40fb80320a9c152832f01f62bf42f68a7d0872195e590892f01aa282a21ccb3d16a624bc7c68a0a81f70cbc15285ed003205141538657176a10e415c8b67142224d467f80d5090a03ec0ef4439865e0a9432b8bb5057208ec1fe84390b1648544578436887310e45e28019054a17b421c8657065e0a9c5da82b914fa08ec1fe891d144606843fc85030a520bec36691590dfe1c0c4a58e65170924762de8437087a22be24280f30e29195e2f6832f123a109422f8cff090a22bc2498657193922be156823b115e195232bc5ed065e0ab448e8cff090a006455886550e0a19b432b4ab1989e26840af80d51cc12476153832f123a17b43668a7517be242248ec5ed14fa2982197c2a713ee006421c8ab10bce247453f890f1e960cbc547491d803210e455885e7123a2af44918f4b065e2baa48ec2a51546006455882b104720ff42f6891d123e057c06a82db0596049433e867b08e619c48818485156e2b3c14e491d856208e4127851d0cbe057c88191cf053e0a740928473090a2474567c54d0bed2ac62f68acf14fb124c67f4439854e0a942f6843892bb2c7c0f8892c887310e446ece89196d10e63dd84390d9b121467f443988721c1433686d1070e195e11b91cb043644f221cc655070f2b5c2ab8ae080330ff42f682a71636257400c438591d602d62ab88e480331b341c285ed070e0ff490382a7054a179c14b8de911ba106c5d38b2b0cae047c08e8019074a0e7c21c849f1a1202d404f4a35810e039a4f6c1eb042125761538ab08d9b0ff42f68a7d1c06195c06885e7174e351418389ed0c6e357c0a282a7054a2c643668b110aae2c52366c1450d9a0a9451a8b6d12ba305428e815f180d28d60ef86670dee05141fe85571e423f2c73e8c168d9b0a9c3668a3494fb357c2f68faf07fa195c0988775084127b60a282a7054a17b42f3852907fa380c5d380d115622c6c58c89ed14f92c6e2de8aef965610f2558ce0307fa171475e843d0182289253ecb77142239e457749ed94fa28ec47f89ed140228cc158815f137529f65588b1b161e29f47c68928956308e473c91670b5e2ac258cca3912c62c645ba8c0d1a7a30926afc5ed1c460c746af8de88f2b1e541084d0984620b5a46ec3fd240e37a45d38ccb0137026c7e14831906223720a2cd09028a380a6b4c8df1122057c4194145828a34241c88d5f87fa17b420d830f0cae0a9c5958fcb0871354e2c7843c9a13051468485e7065f16f41974d098ab2354c6848d5f169934261538a73148a114453091d5092634226afcd530ab20a942f685e71abe267c6268bb301aa32e428e815d02be46e464d4d5f854a312c2288d05090a124c5ce898b193a0354385c70b23f1355e09c919a9aa7354c6ab855918963d244cd4d578ab232d26aac2fb037d354e2ac82a714e135461588d689a8f26445338c431e92329a69ec15f0a39270e6238f4d132925b64b689c2828b0a94153855d028a34142498d3b93222e8c5338ca91886323c0af8f4b01aa3c9c6538ad705062392688c09b21e5342e3f08db7168d34266b3843e828b179c2f68e03174e341424281449a0b17b467fc3fd2116359c21c4ba7a3aa124c6a84b478562) (ReplayFast.packedGroup 6 0x459a175cb010dde2bfa11ac235046e08e43488a7884130a942f682a700ba1fa41048aff05d62bdc298855d11562bb2104c2a50032017416a80d10bc217ac2f682a70fd204cc00f8a9f03be197c8e7820905ea0e765ca8bb7024e1f3c552838996be3af407342f580ba0b5406885ed054a0a9c00c87e90266007c10481df0cbe473c17582f51a3e2e8c19dc55d16e50bd65b0853111162e4413f812712da1f3a175c529003e1fe2104c529054a251c10487f9127d0826298855d1266347c49a409786ae459a00fc2eb00ba162c7e1863105ea179c2f085eb0bda0a94153801905aa2a7c1fa801f012e13a43c8818b030a0efc34f818d226e135c05e82090421025e2c58fc31b8e030490a401f85ea01cc00f809704fa1cfc3c487a90f6e1eb43d784e90ae6049c2b284f920090bae15284df0f7504ce15382a51439045e21f84d1022e0524031405d826617b42f384d1054a01741ce42b7824e035448e4197824e03547b1405d826617b42f3805c8267006415382a5090a04cc0cb88868447419c5ae4197910a20840cb886e841b419c576419787de0832099c2a5176a0a9400c8b93032e04042e2813307d610f2099c133054e065c1418485054a088c5c28a13126e16a411c812708ce1afc36186cf0cee36cc2a78b80844704cc15382a5090a2514106ca1d024e088a0cbc019090a0a9c1528197052a0832137c12707de41140ef4267824e0fbc0b4420d854e0a94099894504ce2a6c1068a9684cf0ae41338b85022a2dea133c5b50572083450a85f501aa0362111c46701aa377435f420d87de049c23386c30cee1db46d982230f9d065e5538949160228845cb8b8713ea0fbc093846715421afa0b4cf610f4104ee53c81f113f904ce1528afc822b049c37840f7810e0c5416940a790da287c5ca894b12ad00d601a827f01ed01f61538656806b03dc2f685e7006a135c0b4815d099a12642428019077e461c21282a7054a0af408e811702420b5403e80a7022a3d9c7378f591f2e1f6c89486131f1d045608a8653025727a448780d514fd0456506893101aa2c92053c485084a029c08a80bf055a3fcc8588fb51d921f6c894861321490456158919b0cfa19ec33891030bee17d42bb8225053902fe4fd892301aa2af2053cf671f0a02fc15882ad024e2b2203ed187014e01f408a891113d62a6c54b80d512ad045615c8ff31f0a3b2401782b904761b8c38a40a78f0e1e2404f407d972e28845c389f512ad00d607b827f003203dc1df9187006a01f415282bd038a482a03ec0f704fe03dc00c83bf230e00d47f782a5057a08747f94079832e067c014403581ee179c2f6803500bb134408b843e806b12b407b849b0932131401a807900fa109408a805d1e361f6c8948615239a3cbc10181c11e760884799405d898a03dc03c805d006a12b424d849900fa0454091833b054e01c440b80a7002e027a08ac1150d96000203ec05d054a0344017812300b2040413382bd00fa04e4099864d0c96474c68c80610d3202fc7a190a5017a0d1484f40bf84de1c444a4407d898e3caa03cc035098a03dc256842500f202fc03e91290fb604ea05fc4ad01ee131401a80790176006421282a50c9a192c32491b11a321f6c05f8139041a040408c82bd1cbe3b24103812b1d6908367408f1b0712083405e8fc91f523ef4175803b0bfe071c7d6407d895a03dc262803500f201f409dc0bf026704e40b140bf9d3204647d2407d8176034401a84c501ee12b400c82a501e6048c03e80bf0712083405e827f038e0af443f8163205a4024302901e817f049405f407d81a20494256807d017f3cac15b816280fb03440798123095a0a94103820d04fe071c15e887f00fa058c804407d82fa05ec82840798032109403e87db236244a43268079017e047c72f8207041a3ad40be8e9e817f0004103820d1efa05f47b9407980fa02fc099811f1ede01e40b141339cbe0e2410680bd1dce3a7c3028ed680f3049415b8389041a02f47ca8f730c0a3e2a01ac0f7095a10940f68079027613dc681864d006a00b48d887db00fb01f408a811f1d0101f67ac81191cdd01e62628425095a01e409281330fb63e9408c81151d320adc03e413380f2049431687b52382047c0ea81d1056e404c0999008867703dc00c82a7054a17b40f68b2b0c6212942f3869f098a0b54256811f06751c4615c8910867702f41fa842506761c4c75e82bd0e221ed43ed8e811f4a04ec03e47b5a36244a4326861509ee476474c47119e86089c1118f33175e3cea19dc0bd067640047918e8d005a3a342128ebd1ffa0af47f9822705b23f940e487b481ef0a9415380f70bda0b5454f80e701820fd451d46cb840e082c38844c7814e027a0b7c8bb01aa214a07bca3909360a9415f80191472126c8c38499054e03ac07b8833054a17b42f585e10bce1b2c26b816f014602bc2638a23065e0ac44578848865f0cbc4234a23843a3e02365c019230e0a9c0759115056e01c410580a70d96027a43fc139202e089c80747119efa08647c046cb81d6016c38886ca81ef0a942f685e701ee13441ceca2300c503de4198019084a0a9c2f685e703da126c8c3839d09ae21fc46b812701ee18c407587c91ecd18c61fa908c81ef129431580bd20023a3415b8f2300a2039c05b80c11f4603dc31691c1073618c244ac12711ad))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00c82a7054a00d400f802b041202fc069805d028203a4156829f0ce243e42f685e7028a057426884850432472a0a2c5af044a0f22074c5e70bda034416a8141055a03a44c2897307de2b7c197816881d310942f385ed01a20b5407485af055a0af42fb860501aa09cc335867d0dda0efc0a2812714520b242e6918702ba47440d7822d0a52135c372819119fa02f45e583591fe103a615685ed0bce03a44868a5b1492049c13387a1090a19c4268867d1d0903a62d782ad095a0a7c33890f90f4203a4480890307de0a6c2a78a7081d3049c09c865301d245520a0c0d105aa0ab42f385ed084a050453b8a591216291c2da812704ce47b424286770ce21344384867d02ba457410f82cc8283050462880d513450506156823b0b6a05048cd82db0792194c33e82eb130611842a4899c82830ab411d84ad02ba134424286550e2a1c0c05c867123621e8432682eb02c5017605f801f01a60ab411d85e70bda00ac1048019054e050402e824f0cbe440c8e790f90f422a642da822522b9017653b8a591216049c8f686750cee1914384805d142219520a0c0bf003e034c00c85e70bda08240cb82a7022e09340a08a75054205740da9155090a03cc21f42a184fa134426b849b22150a7e2f685e70cfa1c0c1658a1123f109362d782ad137617340ae86ed0dd613443389103090a1e848fc890d024e296a0a0c01f017e034c08b81410b5e0ab411d85e70bda0a9c126853105420bbc8fc848509a205748cd867d053e19fa177ca6b019a29ba150c23b0e061c1414fc6710cda33e4131424d803e02fc0698117054e28b20a0c2a70a5e28b208bc2ad0476093c32f86610cd219f451480d984360b2206bcf27229a057432f84d122064352069c0d3003e02fc06b8485054e2d4c50580d90ca9035e15285e70bda045a069c2a701a20b5432b40bf803e0a9c015801904122a342f385ed017e0ac40a0848501ae034c3858921158e049c2ff8b4681a70ac406b84ad01a20b5406940d793e223dc08a89f881a7034c06a829f157604e437f40d384720ac448b8921122a16a48fc83ef01a6035c38187050e121b3c33086710d7a1a0c126846523360bbc49e41418bce17b4268815d0282034416a89f7123e0a7e06a8ab3024e0b6a0a0c2b10a3a27c447b89f9024e45bc2d4863f2206473c2f982a10a9a29c205fcac9124627ec05f812703be197c33286bb239e19146d9814102ba134424284690aa22b92104c02b00320a9c15285ed0bce082424c8a911592248c4fd8127017e077c14f86650e1e134205fc0d105aa02fa14fc48513f608e44918ac9024e077c32f86bb239e119c14f83eb07de2c6c3a344998412007c00c82a709320a5442e82ad0c0a077c32f91cf09ee1e82302c0d105aa1f222fbc23b0cc219c412787a101a2049c16a827289332d4c104c2a50bda179c104832f890a045a104c5bd054e17b4104801f0b9200d42568019084a0a9c24c82b50caa194c38186610ce20cbc11d91ed0e2a1f6c31a91b10d6e193422d816304ce486452b432f8caa1c0c3308295065e453442344998056007c24c82b1052a217a24cc02b003e006415385f709320a5407545f7825617dc4f888f713de049c1f784670d861b0433b87070c4117de11c85f7122a2acc09391b30bff19d433b86c10e123ac423345f781aa0a5440e449980560a9415e801f00323e1c24d91871ec61264541890f14fe0fbc2fb867b05960b248db820704323dea2fbd1030d7617dc232854b1515126600f802b054e126447b81df0cbe1984881867d0bee087c5d0449980560a9415e80191f0e126c8c38f63024e0a5443241978056007c00c82a7054a179c005801723ea465c15e8485093247c407785ff0c0a1cec3b487590eee1dcc15881968c0b005c00591f101de465c242805900ae194c0ae812320ce1c7a2ffc79f0f061f743a887f5055a099a24cd197090a0a94015805900ae005c005801f054e17b414b80030932048c06880ef0bfe1f043e1875d0e161e2a2ffc6890df5126601582a5054e0a5c8cb848500ae007c00c815d0c5204742ff82d506f214a424c879f0f06206415689ba8933194c3b4919b093206d22ffc0030ede194c3e145738936110227bc895106d131e0388210893319f433d86610ce2440c8fc863d133e0bae0938c3301aa2962015c27f005509ce61a80d514b509be2ac8a36836b0ac428e82cb0cfa19ec320910322d2017652c916f121500ae1758019054e0a942f685e7073a00ac0da805d090a20dc46b88c504de21720dac2a70f9100ae1538019003e0bac140839d005623b40da8485056245a43848683233620cc0b781390de106d615285ed0bce017602e806280570bac00f82b1054e0a9400c8281073a03ac2e2825d0bda179c24c848509a2465c44f8063012a04140a584410e8a3d8c7ab827308020ffc0e381b50052399c01586de89330ac4263849910b5131e38588c3106a235409383ef1ec22d1a24cc81b022a214a1ceca9f05aa039c0608ab687132d3417ac559162d0bae13f887a846b371c1c4420987ea2bba099cb170aba2d1202ec105087d007e2f082a500ba04cc00f82350bce17ac2f682a700321fa416a80d1153e0824127865f0cce473c37b82eb05ea0e744a342f5849e199c37b86650c8a197c35d86ef12922e5c8b7812702ba134424284670aea) (q (ReplayFast.packedGroup 6 0x255c0a1894a8177249405d813b0f3220020a1c0d5052a208202ec2a7054a050c02e8295109101761538143003e00640ae8a0b14c2295c0af812710b20a0c02e89f682c7049c02e415d854e24220a1c2a7006a29ca099cf2d176d045e5478f8d16a904568a1871681e731f409380db15a23af446f40dba29a453c18440d987de20046d58413089e15441cb84f5007e0c02069cb470fc2327a05fc2db18a1026e6f48c3e80bb0ab43378308806b02fc079805d013600d406c84550e4614bc29880d3054a2ea2069c2a5019a2e8a05fc0f300ba026c11c8035003e00640ef865f0d76473c06980db017e39e48b3857506ae049c6d9846b0aa2326205fc019006a017404d80f301a6036c08b801f0a5e14c405f8453022a30e45668ebd11b504560668c8e817f03cc00c803500ba026c06980db03be197c8e7801f0cba0d5c09380be81b7077c33386f70cca19144018adf0fc1034e02e8035013603cc00f80db01a639e44c640db80ba00d404d81df0cce1bdc079833d08aa200c2e8917101b62662079c05d013600d400c85ed01b203cc08b81150266050c34480e88287244c75e88228267077c330867d0cca191407d871717b617b43448d1f0589045602e8035013603cc0ef86650c8a036400c81330e2e0452099c03500ba036479e896e822b3cf40ef86610cfa25a407d8c3481e7036402e8035054a03cc79e8b611706017401a809b00320a9468f8133022a0cec75e888a8267077c33286450cbe1aec11c82a50b5e1c6419d893f17222db4093916f028612c41cd8468822b2a742ae8a9481e7006415280d900ba026c01a85ed01e61a245b040f39e7a077c32f91cf0d7608e45bd8937024e057206cc01f054a2e7402e80350136077c32f91cf003e00644c580bf024e31ea05fcb471939026e00f8b3d01b2026c01a805d017e114459040bf9cd224ac0af80be81b3026c02e8035054a3cf4578409b854a2bf402e80350bda026c06c8455124e347c34489290aba24b206cc81f01b21bb4330824f046e3af448740e99a3e133a06cd15f1261026e02e803502be026c05fc0bf059e07f433e8577207d02fe0af821d12c9026e22a80d90bda37a4153845501d2037400f809b07ea106c028805d006a17ac2f080bf22a619f433f86610d56453412782530aee173427980f314f608d458340f38d123af476940e990e2347c34488730aba21e206cc5ed0f1a347c344878e817f3af405f80cf8f022c2205fc5ed1a3e1a2409940b98aba2c5a02ec035003e006415382a50bda017406780b9140e27f450280bf1406036422a89ff1a3e1a24500855d141103660af80e90596464c34089e90d92036457c40e99d7a27a415a8a0c81b312147e640bf82be11446e480be81730a9c00f8a61019e017400c82a7054a172401a80b9142a057c06c80e9090a06d452d40e987ea2be44f882ad22aa26ec8c982cb01e614a422a867f0876289c35585c1021e29547908a5281b3017400c82a7054a02e450a815f003e05f43a98a5a8173017415382a5006a049c05c815f01b203a4509845110021aa48ad40e9854a0a9c01a805d019e02e406c815f01d23af44f582b9144103a615282a700ba045451040d982be058a05cc12722de190c31f86470c8a1ab435d86d30d0202e406c8a1301d2058e2448a2081d312e423484bb08aa0e4c50740d9855e0b2a067c05d003e006415382a5006a211c42988551092049c3f086450d0203ec42e407d80fa3d6a05cc4511001017600f82a70bda241402e845508a223f44808d1f0d12058a02ec2a711f20a9447d80b900ba23da05cc2a704fe206a03ec135019e05a201ac0b901d20064153803501b201f40b7890281b30a9c07480b9006a213a03ec2a7003e03a401a885500fa172415286d91092036442e403584fe00d20beca5108a228f201ac0e9006a0a9c47b80b913de00644f882a5003e27ac4f9815f00fa049c22883ef0a3627ea0b4d18702a611020b1c9070aba23fa0aec2a302c6057423441638aa22e020aec489170d03a60748035054a057406a891104fe20820aec0b9054a2e0c074c0e901a200d42f68de901aa2ae407480d10bda37a406a827f1181051629b921682832fdc62540e981d203442f68de9006a050422883828283007c06885ed1bd200d448c896b04fe28aa074c07d0472007c0a080e91319050603e8019028203644d0414184722614074c2b122be1bb437b86710d060a7410c8ba081b7033467d40d989123542069c5310a5e261c066898880fb03442f68de900f902fe7028a0c806b17b40688de9054e00d432b40bb81a224944fe80d51bd22bc201ac01f054a00d406882a70bda02ec6f4894d170502ee00c82a5006a16bc15380bb017e24ec47d83ef14363e4c2e7819109de1364376893f0b02390428140bf81aa287205dc2a5006a2e0c05cc5ed1a8500d611d85af055a00d487f86ed0dd619c433480bf21f100d6156823b0b5e034400f8425054e17b40f68de901b219c487c80d3047616bc15680d90ce21e8487c85c90272285c05c82650cda19fc01a40b98272057405d866101a203cc05c8cc7024618b48c7860700da333c36e8f5f007605f40ca860301b613bc1f988b481b30ab411d85af0cd619f406c826281a70b2c33f866d017f0884131405d855a43fc37686f70ce21a0c87c803584320b22015c21f2185) (ReplayFast.packedGroup 6 0x111c22141fd84fe113c13c81fc826b030c09a41fd83fa09fc46541fd880e14c413f88a503fa09fc12485c3051a045417c889111a621ec1f88407227611ac38188ef087f12348fc428d887e09fc247840703fa44ec14686ed0dd61984234887a891f09fc66088c088d7198411c8ae309da18ba234c65d073211a2221c28d0dda1604221446995c613b42be44678aba44ca0fec27f11be09fc4658279087e09fc21c81fc889f09d442c41fd912216b40af828d03fa1bdc341821d22a5110e2789138887f09fc419443991be112c46544318aae31ba209c103032d10462948f650782479c739440784fe239206fc0df005110160ff833b09790be623c85db0b4638ac7018a2501860be406244038562414a1ffc48b08960b7a1f9c99118863d2c53340a78926029a1f7cbcd091212345e743d98aae2fb21e4c2b92206473c8ac84850f4204940f243bf832a2f921cdc2891149033e0678a93019e1a3c57640cf819e0ab43c08aaa87330fac3a6430187ea0c021cbc1ff08390e0e118809e81e7024c04e816c8007000c079424d800609320cbc003032d05a6001816882fb000c0be416f800605ba03cc00300f10cee0018cca865f000c30b41a78006069a190c0030c71095e00182568603000c27242e780060b9a177c00322c10bae0018dc685af000c16b42db800610c2167c003235108fe001823e859b000c5b142b780062762157c00307b10a8e00183208543000c31d429f8006469214ec00323010a6e0018da6840b000c1024283800634c204fc003013d096e001910a8053000c01441ff800643f20cac55717d5048e0a3816c81df0c2c3be40998c12039c37c80ea80071cc41478002811f06a410b405b8b36354a02bc05704b50166390858d0979015e2cd8420801742f482e850d2155000e398827f0006002c3de4017832a3eda005c2830fb20a0c005801703a6015c1bb83110535005e0e987d900ae1e12005c05b00b2015c00b800b011e0264144854303b607fc40683172461026614d808f00b2015c14480990a52048c02b8017001603bc188837681330a2414a877f053a034404c429d811e1d7a04cc761243e2052047c099011e04740b9829d02aa1a1c14d429d85061f6214dc7ff0aba1f1a141c2890efe0a0c14d85af053a14a42e686ed0cc245343b0429d8812002c00b80ef00ae0164091837906ee18a417d843f04e61f9a14dc74b01aa1d82141c295102909ce223860a84d710bc7e94267832a3ed2132c9db0ac23042131c53f062e17642f28e3684a325fc4bb848d131909360398b32846b09349028234849b485c1954235a42e0ca2112c3430e39088e86690db067e43aa106c20d212a089483c420d8432087c8414209900e155c40941b59922318c62290f71955065e2e2843d242a164c2cd8196835f16b4561419796b6123a0cac195085e10ac8524195a14e10b485a417d9996107a0b4c40502d105be38983ff1ce905a6201802882c7135c0a684cc82bb105c2034143889a232a09dcc73066232ba099d101193631cc2218c4c825b31340df8a72822f04b48f491c4822b111c46040f380ea449206dc091013a0f9a06ccfbb1925034e244848717ad02fe2d18d32817743fc8828e7e814f0ff421d409b9066035442c4081951232e203ec42708563eca02ec05d182615844ee405d8abe218201cc55f0aba270200fc3fb1469006601c8035133e007c01a80190072029c02e807d167e17b40408c3f01e6034404d408198fa049c06a92190cbe19948e7864501a501f600c8039006a321c01c803500fa049c5a8407d80ba01f406a8409014e057c01a801900722cbc321863f22821ab435d91cf0102309c21c825101b236ca040d219166d01f6053815f006a006401c807d18662c8c09380350072029c59180bf00b901f60538035003200e402e85ed00fa02040af80bb024e2b1c6f482ad01a2478205dcde901a2342c06d8aea810301f40538035003200e402e85ed1d7a23546a1811480fb00e401a887d0bda37a40688039006a029c02e8ebd022d00e6053805d003e006415382a50bda1fa401c808101760a540b880eb0bce0a54833815f026604ec06a814310e2218c093807c82870fbc22784110d62191c38b887a82770a54460413382be08dc099816310e904ce1f780d5056e093c4388e5b0cc902ee14a8832810300640408295105102062f682a70fd200640408295117502062f3801920ce0a5444e82a70bda1fa414a80eb00ba035401c80a702be0a9400f8171089e3dba01cc019003e0a9c053805d03da00e414a88d0807317b43f48039052a21da01cc039052a20aa01cc039052a22f201cc127084a0fbc06a92190cbe199435d91cf0c8a1abc6d58467168e36ec20983990072020424886c50c35029e00f82a5173a0064152805d006a0a9c2f685e7014e2e5449d8af50fd22dec05d8b910446113c58c40bb814e006415285e70bda0a9c01a8b950fd22dec57a893b00ba41345ae844f1aaa3972053c035054a2ecc2f682a5054e029c3f48b82814f007c152805d0bce029c22780bb0b7a176410681330a8a09aa099c127056e486425890750cbd02ee2048035003e006415382a515fe251c093813322b6127435f40a780ba00d400c82a7054a10242f680bb02760a0c0538afe827704ec35886671af6077c437413b9af6200205dc4090176))) (q (q (ReplayFast.packedGroup 6 0x3f626780fd220200ac1f9837f0a56113c0cc910681fb0c5426783f3005605bc88385c101fa2162227c5c101f90c561e280f907e606bc182c16f14c229342668a7482df03e429740fd84fa14a48408dd9060a0c5401480fd02dd0a8e621844718c109ce5308451148906de2d685af157d00d60db803500560f5c13983110a520ddc036833a84e700ac5e285310546066429583f2806b00d401584cf062e203201ac273006a06dc01580f90b9214a426785a103421fe42c88e73089e0eec88b91ae84e706dc2b5802b01f2133c0d0880d05f61e8c1b582bd04e6123c278427381f21f941398b210e8e0ac48b144f1a14a3b2485c9043215a00c42848d80891f050422383a797fe156463741b7874e00ac27881b706770c44241917902aa38ac1fc83fb146a3ada0dbc3d102aa45e41fc827d067606dc2b7848e874f033401583a70a930f5c26743a78056172429485fd09e20f442a480350b8240f42c885830bde0e9c840837f019a14c22a4c0cd220214c607c85c90da2351c297c4f30aae286c57044f1819a133a26fc41d17aa0cea06ccc5301b10a8e151852b14ba1144520444f99fa2ebc10743ff92aa20121cdcf55089d0a8e52f8a428483166c1208d3680570a8c1cd802b054614bc14488e8854700ac29482a307fe0efc26f81a109e2141226fc59307ff00ac297853119420a8c29485490342141418e81fc854700ac294861b0c760efc3028bc703421fe428282fb12a600ac26f8237077e18e422388a507fe0a8c5e9863d81fa485231dc61b005603e429485310a5e32845368add1892068411b84530a0a0bec4cb863981aa1f5230dc5930a9314bc015854889bf03e455441999892066464a402b89be033401583be826304c470146138c2626d42ac89b68c27156c2b08bbc805700ac298861b09be184c22680cd01f2328c56b8c6111ca0b541448607195203445338ba3229a197c88186358ad239fa309c4df019a14c407c86131945137e7bc85290056278426f91fe8c37186c06685290c3600ac26f91ff1ef118b622a88de8c3714c407c8ad7191e186c5d189910c53115487f86f70d06188615991528c3714c43034617869a3b12180c5a3060114de1fa848301de0cec6f4402b8056033451f853708a6164a29bc537032200ac07c90fb14363fdc57045378a6e00aa309cca915ae181c5d1860b8ad202ea303c28f11c915467a4899087b314c4654402b8056181c472402b80560f64654402b8056181c2a883be8057181c147860b22be1bdc3418ba3005602ea305c0f915ad0fce1f98c8e8c0f14c41df455188a6310a134c26903b513c618e83ff87fe07f67ba8cac82fb100427f40f983fa03e427883170aa205f418b860a8807282c53a840314391816516852f14d915460d1855087ff14bc1ff45ff901a3de21ffc60717d505f6302824901f207f413e852902fa13c418b85ff11de23ac47488cb0aca0ffc46f908d0a0a0fe42dac3fb0b6917fe18b908089e3181413f85fe82fb03e40fe85c507ea184c18b8df302fa13c421e461381f23af42ffc8e90a5e229207cc27503fa03e42ff8a6d0a5e28b4538860b062609ba305ca71101a065a304c561146d10ce53881978ab6269209bc561184503e6302813703fa14a40cb80f9189214bc5e38609028103e607c8c751982268207cc43301f214a40fe86090a5e3de40d0827f0c0518265e2831307ae0dd403685f681f314bc5e980f917d5181e2ac8bbe81f307f4294855b01f226e2219cc6903fa14a42a480f9834203e428241978c0a04dc2198c3d189e312c72a8196886718140fe85290c0e10cc13f852f0bee06843014607996232dc2978bf11ff615645e28c2282d305a42384433826e440489d81fd0a5232b46348c95091615242ac81a11832141438d82fb17d237541a484328c0b07f42ffc52923f9065e1ff8c2a826f07f409b81a10bfd04de0fe8197026e14a4474852f0c0723ac45285590e3622ca2ffc1970bef23ac2ad883e89ef13dc51b453991661564475437f9f9e23020d2ca3714e20dfc52b41999e96265a0cbc10103fa168413e8539034a06640cb459397d6156c4dc4539820207f429492150a0104de2d0852909be06e429c8cc5026e2d7c2c945b5834a0664014459384fa14a43b38f99034a00a22bac401240503b606380ec8aa314a428240df89c2138c06f4549995a156c4ef453789be358228dc0df065d1436770896a89ff171490144f78ab229c2278c0c101ce013c278417d8a5247dc13e84ff0b2e138c0be44f184fa14a4282850106460baa276c31d1c6234e2151c27d0a52141418682a289cb122c7e64173812602740b9447988f217ba266c48b07d1036606c8c7889771e443e544b997a22f72098c3f708f604c40618476893b024482f44998b4616742ef841c8923168c2ed83f70b39123e294852088d71044014446985f644e2233c4710bd21672227cc29186d0a8620882a081bf039406f444389060fe40ff833b063e108a21fc4a902a611da208c9e30839101e229884a87b314c41ec42f9919e111c46241fd880e07f4295827f11d107f6203853103fa09fc45241fd882207f2146c557189507f613c840703fa14ac474840703fa14ac5d485c9000e0a346248289220e2d242958c692276172417c8c8307e211ac381843f19610be67158466851b07f4203852b18d2) (ReplayFast.packedGroup 6 0x3d244b041a783c2006c0d3823f04dd069e0f085af005617343768661019245340c880d108de0c140d384dd0ece07f2182c5af016a00ac2e686ed0cc2453406881e101920644237802b0b5e1734166c6f70d0615644b08621181509061f88dca83c300ac0f08241059a155c525844714810b362d785cd0dda19842ab872b03e20c12120c1e10aae12520f0c1e10aae1b442d7802b0b9a1bb4330914d01a2133c6308155089a0efa0f0c557048202d436885af005617343768661034e153c0f08b4484831b442d780b5005617343768661229a03442678155077e1cb43148732834f45341cc8f92816b0c9c3bd80b5003600ac0d3833b048203341f642418b5e173437586b30de61b1c3768661059a090450e433b835e0fca19cc69b07ca110c69c41a7834e0fb211fc69b063a34e47088442834f1dec0d08b8f07e503d60d3860d035203d419c91b5064608fa05ac0b5064f0a2400d40b5816a00ac3bd8293143a16bc5c485cb0dda19848a68f5f01a2064423783f2859b24cc49c893704be250205ac02b016a0a4e50e85af0b9a1bb43308945048307c45c140b5816a0fcc2a184ec816b02d41208a1c816b16bc01585cd0dda19841f980b502a909062ab8b9916fe3d2c49f401b91d6006c43541458aae2ab200dc01b0bed02d60688557229a286200dc5af0056006c15380b5035222442e686ed0dee19c4341856680af13c4452401b80ae00ac12082930036213c2ac8557080e21345e28856803716bc2e686ed0cc208dc064914d0322155c45f801b03e2230200dc5c9098220940a2840b003620ba149c2cd0ab2213419d884b089a21440e18292859b16bc015847f046e459c06882d50846155c1668687063a1564456844d112d0b36464844d0ab2228419d88b0848317242d780570056173437686610482285c46081f10599090612084831ed50b3622888548483090442a903908aa0fd4425841b062e0a4e2ab8856848316bc2e686ed0cc2453406884231bd240542ab8317089d068e0cd850280af015c43540df951a2b7457482b11ddd015e02b88ea811f275425f89be80af015c047860b1ff5023e1f6805780ae0dec21a8293005616bc2e586ed0b02023c16682410346140c06f80ba859b023c02b837b005616bc21a85cb0dda16040d18b8301be140c120c5970b32162c463833881bf0bec20a80d104820ce2047c37b086a0c9c02b8019005616bc2e586f70d061bac88186ed0ce2068c2e480df01ea146c191830f059a10640eb81d91682062404785fd194a02f426a848507e611b432a8b52886b17dc01585af0b961bb433084350136453442c409b8136230221ac02b0b5e0dec2e5889100ae033437591030dda198418a8559229a03446fb88b28177313c05d8c48862b0c5473f8a7487db156c4d9437b8f720a4c1bd877a8483163c120405791d6015c14983ed08d22aa4560886909ba162444c405787da015c5608ab9123e330442243ed886a17da12fc3ed0b5e097a21ac7b90a2a10d487f86f70d060a9c0d186ed0ce2159e236887a8a2b14543dc44698f7211a47cf83870a86068c38d446988d215642ab855b115a23245e2883c88d343fc376858100ae1ee446083850a8611a228ac43505260dee2ab837a88d311a488844359546172421a8293052d10d65c68057202200ac2e585670dd61acc37986c7110a223444083ed04bf137400d83310a2a097c21a45678f721dec2a181a30e360fca248c55916d10cbe1eb908d0bce368c17b8b7880af015c190c3850363150c18b837703a214120aec4dd0ace06c2072c3eb0839015e02b87b881bf379434d80de80af015c07281a302b90c6e83b89ac82bb1d547bc8de501bf037c23740e593c2015e2e48297070a068427581ed0c06172428d805702e22e3c1ef8d6901c903d6153831b0642140c2cc80f481cb402481881c903b2403c74c81510696409a02bc1a10a3618342d1847f0b8e015c187832309f20cbc11f849102ba16740ec8b4080af0a9c18d832101ca015a28dc60d23ee3efc28283230a3506be2a181ae8a7f14f47b240ed882e03b2179c53f021d0576179815c8c7302c462b461b8bc20852302c0330cb50cbe306832e834f18340d343218c1a0c82301c2930f71166e41885570aa320b4760888a8a1b1434228844b12cd0a4e1448292810b02143a045498026021c0288eb68a63021c10ac1eb04290a4e149870d13c114be22988c489e3114c46044cd899a2f5c2238bca899b11342298c2e892b310c2a88a66889f424c46c403583423de2015c02b00690fce2ac8b72835f0f5c0d7402b851200aa1c5cca90a5632c21bdcca3194232a405dc56501750c563948a70805700ac01a83850a52068c19e86028263388c71583f7092a04c4183838a806b00d40158315070a2f142fb4315806a14e2182c44712f100d601a802b0a52452a0b5c5fb02d61cba08ac115119506be189837a81fb050422881ae81d30fb44bd403581d203f429484ed01d200ac07e85290e360f5c01a80f921f605bc6258fdf192d05be0b7855b11e505be51f8fe30ab603542288cb3135503f601a8f7881d3278401ac02b01d203f401a40e98056152401a802b01d203f640680bd0fe103a601580fd01d205bc01a828f087106be6058559192d05be01580fd01d203f41e2802b01f206bc1828a6715ae32cc26780d102a9)) (q (ReplayFast.packedGroup 6 0xa1400d828911d913c64d9855f174513b62ae88b68993045447644c383f22792260c35121490fb61f68834892b1dc420e4479888a25c2234c04700dd10d664784158abe275a205c1490f49058e0b1816d09ad05ce0b98e62880f3b641da43f3989e3954625435f8a16142482b4353812615c2112c7370c020ae45408af28447088c1af835321920d1c862422384460894863834921810d4e1a9834121ad0296052820e87df0eb410a438b871632e21f6c8e102be224a1e3d0ad20f6155485c43bf916615744724399955e308c15c8b16870f176c23c437b8aba2aba055c0ab042d0c6e18d883e86772ec4640432f810243c2132cc210aba329a01cc03904c90c9e5cf851719a6121c63b431b8abe239218ac5c104ae149a189d089044e4152184c4631dd107ee8c484c31cda07ea182c83910810bd6012832a85df3afc84b834b2121063e0c780030a4d07860f08bea859b120c1da42c385863a9c2848eae8587142c28942ad855a3aa41a38ea6855b0d3c1b0906284df09bc75542939d5641941a5906a84df41841a2906484bf036c16140d387de2f340698be083f7130c75141f3877613420f8c31d07bd078672b8bf0833b0f1c61040a78b8a0404053419985d60adc3484141a132135209ccb571ab62dba07ec44d119103d603683d706e50396188832e81bf45dc12b82ee811f2d1c6ab81de8037023c570801b0512023c07280f50056037c48f8ab913ee03f455440df9f3e39ac82085cd0dd62a8c88180de81fb114c7a440dd8d3611bc6f280dd01c20baa072c08f01ea3fdc00d833901c903d6047838681cb023c7cf40b595962ad2047c08f01fa039405a85af003600ac0cc80f50b9a1bb437b86710d06050409c8b4d196e43e40f98ba0827307842d7802b0b9a1bdc34186ed0b0219c447889c7135a0ab418482cb024a049c09c8c850d4247544e6419981fa039405a85af005629c411b8141019217348b381910dda03442378661147e07c44cd414181ca3de2047c0e5016a023c07e85af003600ac0cc80f50b9a1bb437b86710d0607840ce8b3b028227520ceca3f08a2266c0af8ea51699066607280b50b5e00ac07a85cd0dda1bdc3388683063626f415690f905960b240af81f311e1023e05a80e501fa29c42d7802b0b9a08dc8b380d10dda19847af8191033a1bd4364808f0ac207ec0cc846f133607c46bc8c3a833300ac4de8d7912bd023e4ea88f11e96057c4e3846f0332184c22a808e833b26c45cd89431e962e042378f3682830ab487c81f3059103f64f080e58b5e02d407282a701ea00ac2e686f70d061bb43388b4d033a11b2072c0fd016a16bc00d802b14e208dc07283390282459a072c0b514e208dc07e85af0056459c07281419336035462540e594e2328c01580c9090608dc2d7916701a2173437684ef01ca18ba07ec0b50b5e03d401585cd0dda03f42678671054e1bdc34181a904dd03f62d7802b0b9a1bb433080b514e2050407e85af01ea00ac2e686ed0cc202d4538914d01a20b542678687133600ac2d785cd0dda19848a6867118de2fac2268b65169903f601580b514e216bc2e686ed0cc203f40a0c25f03e2050207ec4cf016a03d40158a71019206442d785cd0dda19848a680d1033203f400c85af01ea00ac2e686ed0ce202d453880c903221bdc341826f88da2d3212fc0b5133503f660e899b192e16bc01585cd0dea1b240af8bd1097e2faa07acbad016b03f405a85af0056173437591030c6a3fea05ac01b051200ac05a80fd04be03d40e185af0b9a1bac881826f0526033418a42938b5e173437591030dda19840f88635134109be2d785cd0dd6440c31a8c4e84bf16bc07e802b0b9a1bac88186ed0ce2155c46e8b4521f2153473f40fd80360a2405a80f500561dec0e1829281eb3de405a85af005600641f985cd0dda1bdc3388683099e03d40d4846d05e903d62d7802b0b9a1bb433080b501ea03f42d7802b0b9a1bb4330830505a903f62ac825f04dd03d67bc82cd00360c4c07e80f509910c4e16680fd0ab2302c01585af0b9a1bb433082cd016a156422a84cf177e37cc182c0d1229a09ba166c3f3059a43fa151c55705450786071816f863a1fea07ac0e301e903a62ac8b10816b0c9c00d81e1016a03a40b7823f148a111c526416f84de03a605a81e10b5e00ac2e686ed0cc2006c064819102de2e3c07481af017607c4229895285672c0c2268b1c81d303240c880e882df16bc01585cd0dda19840b7855904bf05040f8896082df00ac0f080b502de16bc2e686ed0cc2453406886870ab2069e1d3844d177d05be2d785cd0dda19848a680d1019206440b7850d0ab207c45fa844b17e505be2ac816f03330c5c738841e82df05bc22a844d17f905be5dc844b177503a65c785c917861e4a05dcc2b089a2f1a05ac0b5032e07840748305016a006c0d380cd005629140d7816e816b078418280e9034e02d4015801b0192064405d825f147e1d9c7a4819884bf0c4c1eb82d3237a0dca05dc0bb1e9206bc06681998b5e173437586b30de61b1c4bd895304be265a05dc0cd017505be2d785cd0dd61acc37986c7149a28b412f8a6c81d302d401580e9121229840af82b31fa903a618281a703c202d4015816f0b5e173437580cd178a066426e8dcb06763d24074433b92de30f43148bc6860b069c13785590282) (ReplayFast.packedGroup 6 0x138c0d089ed034203d40668037178a18ec1f981e109f214a413a86350722168404382eb016e07640e783ab074617bc1528207003617fc2e886ed039209fc466858104de026c400817f1ee63e547c78f8b007e002201bcbc50342033431a81ed0b4213ac5f38de50a060c340eb80f5075a00641528037040e0e941d4817b00360adc8f78029016e0acc31d81c904ea076413f88cd02a10ace294856b0946173437591030c1a13345ac8d7305651836876904f21ba439c0ec81c905da3bd4838834b1a9905ee0d08503006e168431a81d7075a081c6f28bc5019a0bec2a0817b037f00645f78c73088a31320bdc99f195e006413a8bef02f60cc4848821920fd05ee0df8c2c806f075c2a0803703b205ea0dfcb2d037e293a0bdc1a10b4218d428183ad054a03341c881ed003615ac15e894f01023d1c3058ece806f06840eb85a10c6a140c1d680191bca15045e2803704fe20ea01bc1a11bca09d41c881ed09d607640e4827f119a05ec04d8001006e3dca0bdc60d1e5e05ec799412d933e04b45a84037806e3e020a8c09b1ee63e5c7c78e6f02a23dda31fcb3914e50eb62f783ad042d18d62c880cd0ff215ac00a862d83ae468a314c1a1042912ce1cf84a50966335419287751fba380a133c8bf076223b200bc01704cd188600887e28c3b03e41d842ad855a187474b83471d3118761a5834f20610ab68128e9306c2409a149c2ad0525180e573860187622b5a2c9c45f0941107e20f89a68ac300ac884419582b20a7202bc9530c02180c5f7805709ba2efc2ae856117ca06844dc40578c062fbc0ca8bc701aa164c3098057243e09fc55445938c0600ac5f74195832a2f943df81ff0b250f9673d81de83ff0f940ff8d388c070a54452426184c21f7a300c275145912fe2c08661097d10be213842f1fa1171e29d872086771a0c3338677011d0c9e832842b1f550136029804c81b30c9c1d8833b01b231921a1c5c706860d74749433b81b20cea1d0c3a10bdd01f64718867056a222200bc07d002d17fe75a907f068a41f22e3d01d06a23a422dcd01f204e0d1474c42f5801e0bd22dac48300710ef61de857082732f0c09c457d863a1412237c46f027114c68e482528653128419444fb834607fc84644f785d613ec2984329864e0ca2207c48909ed068e27181a283ff165c20781fe880b01e4108430f88fe10140ff830f083514360778b8f0b6a34e2263c99514d60354623441f9396035447a4407880e0f7a197c22f23310ca62b5832e859b338c194841e833b326c0ce8bee8317062c052406989061434166405580d20152010c00d00420cac90442d389d61eea02ac08701c20c7c02a40f580ea131a00fc275062245e40aa82d301ea007a2b2d1571991146e2e388c489bf42a4287905a8887120c22184de8763146c00d42f787ae12041888b79211a32f426b82f723d60ec22acc4eb11b914e62af89a48a37155c14788ea89ef122c4ba42e185fa0b82272c6ed0dee19843388683011d0aa600c82a889bb0b3c26744bf81aa094c27a8f1e897309d425bc07714cd0bce20e841108361dd4073415d8b720572077c3f901dd098e179826288cf176c23340998092026223ac4530c250e262ae8c2280ef157451b407380e601dc23a42cf827203347bc42b38566111c58241fd8c0627120b4c2cf02d107ce088815709a1069e0f984d682730e2409c81fd0a36069a0fec38903fa04e428d83890a723af431686010ab2228a0fec139071214e413a839d09ba069e0d38559074e11345f54139871204e418b85fe827312e413a862900560e2425b81fd1846306c2e886f70d061bd436486eb22061bcc36386ed0ce2198409c41fd8b9217f42e886eb22063de40fe80191756308c60e856518161a2c60144b7897214e4314802b0ba21bd43648389097e3af42ac8621074e2fac25b8c96897f174437a86c90ab22fac64b8831097d12e61c484b909bb0c5c738908c897312e461184b904ea14e41c4839d03fa307426e8565074e22645df44b98c4209d4314802b0ba21bb437b86830ce2198427b8559175a266c0478b4c8923316c25c41398afa04e424884e50c3a1f7c047895a8c3b2c3c30e84588afb2dc44af8c0901f62c52248c57d12b2023c51841398ab204e4248439d9d7a0e72272ca3309ca23fa2becb0d0ab22ca2248c49117150fc61f8857c871309d40158635071118ee1f9845303c118d613f8538871313dc04d83891cf223ba317c323061e06620a8c34b02a113fe1fa8de9082213fc073462984f214e2310c559196d182630489a48c2703543fb87010b9514e600d828f0a71050e0a188a48c1b182c74f817b1d55182e3f691d8819f0894067833107fd180e2b089e68c032efc22a8c0a8bef300c2b089d28b8f1144471452f8a5e22a21c3c5fb070d0b8622982e08b3b41dc4d745898122412221ac6e1070110568cc8435082a114462142af855e0de22b3c48302aa1d240ff4381830a3522004c2ed00120e022aac9ab0ac22aba2a7c25b09ad149e648899302be2e9228ac51513c901360268214827704ec5f7451b862e1f42289c47f0a262de203dc8110e9e1e743ab87cd00f61fca28bccd50dc213a228ac561184102ee05d844708a62f4a289d09902c514368df83ae882b10542af845113910a265a2855f135d09d613a828885170c4439c42898516)))) (q (q (q (ReplayFast.packedGroup 6 0x6402640e580320fd404382e3009e0852055c041015601ba065c275016f03ac20c84fe815f1704008818f22620c52053c42504a2122c1f740438846010c1d2402587ea34dc012843c811721641f2887a804b032c2008025001e37bc24c84f90599012e0fd8056808b022c2f382a502e217b402284bd07f20fec0258163011a01e2025c2a502e2179c2f684c500c6025403c4045808a022c2f385e1054a03cc0b885ed03120064088804f074a012c262862b00c6052c05785e70bc217b40c48333071e04d42f385ed0bc2062402780e7074a06843ba8391054a018c07682550666080c00c85a323ba02dc0d28281070206040e980a6816f074c1c8804f01ce02dc09781c10a4102be072816e8097179c2f685e10312022c02783a5054a03cc0228333071e012c0b8912302de179c2f685e103120ccc1c7912303423e82022c08b0bce0a940b881310d4601142f3813103a6028e0c180568117179c2f082a501e605c42f68189022a022c3a181e5092e0a7c14d82111c0607ac0118a248117065c051808b0bce178415281710bda06240b183a5015e00444f641978146179c2f082a502e217b40c484c5074a32f4031854902de1e9a051c2a502e2028c26282a30bce17b415280630f4e0c741c240a78b1a163c25e80e7016e0a5c14081a523ba0a640448197014d0a6643d8299067e0b0c19c805712da130219fc3ff002e0f1c63343398a5a015a14bc2971b9e04be00388ed01760a6409742a3862e039426740a3854a179c0b880190a25022e15281710546028c04542a38bce0a94079829b029a05c404382a3017a2de2151c5e70bc217b40c483a48117022c6c58cbc822b093431380af0f2902ee05d811505461e6c11f83a6854711340a180bb00ae007c0b7c4cf0daa0cfc7bc401f8622007a05dc16f088e312c2ab816f088e02ec1518c4082df02ec1518c6e817702ec0a18115035e123a0a1d10104ea00ac0a180d102de29c4637844b0b5a459c11c8b3c82df155c0b78c6108961cb20b7c1150286034413a802b0686064419c855b02dd0ce622585ad0a6229820b7c3a70672273a0a1c16f082632340aa814282df104c1a1816f034226f2209c45508962f4c0aa83a682df05540b781438922155c2094115887223bc08a83850686064401585c90dde1bb433081430d0e0344129814184ea0ca200fccbd003e0502209cfb100ad100e0ef8b3c87e709d453043ef890e26121e1c3f5118d0eb65718b3c825f400c87290ef21b604bc34e9200852f09d414b43ab81f217321d2c0c708450d0e5c782ce818b014419980e71f4213e40624273868609ca0dfc00f037d0cfe18b84fa82731d9c09c43318d361432194c03714e5063e273818e83e7159c6714169818207ca039c07302d10c1619e8304861b132c6f442ff832203443b3846e8013068400482ce85ef11d461e41418622347c1eb908d05ee0f0c1fb918323d60502175ccb905622eca159ccf31c5a0d1470e427b81f204b46574273a05640841a28e9c84df0e4426e42479ab217f211dc2471f4107fe06385971fad06962dd85c6810742bc7dc8ecd1e8a42a404190b6832f065c1b2834f2151065e30b8ecc814f005c5e9407781de11aa01bc433006e29d401586ef0dd6440c03b8a570d163fa45308a4d0032029c0cb403794e2152c01b419794ea01dc2b082ab002a065c0d28036832f1b442d08197221a17ec20140a786fa00de53a85a9141601dc52b8037148a24240938dab0d7e1b0c35586770b9a47b413740778da2029c03b82ce832f1b4401b8a4508a609cc4478056814f00dc522819708a609cc223805710b229340b580a70035065e505819713ee08ec0158a7114ea3d4c15c86ed0fd645fa0cbca75032e2984505802b0ba2242437b868301f6287413d8858832f29c40cb847d0da2176c2d08f5d14ea15a420140778342182201bc1ff0c1201dc53381ff006d01de03b81ff8da229c40cb876303fd09be07c89f6841b0bfc539420b824e47b2103c2b51fd507861388e46837f0074011841282ff10fc250417b88be12920a8c06d04e104ee1ad8056825b239429588ec81070d3c21680831991031e07580e7018e106a06ec27501cd034e6968d2b0bdd02fe01580c8806f0684167400984ea06845e280090ff2162c05f80370bb215f40758505003220ec06e809b1f3500de0d080090a0a02fc2d08635006e0a5400c81a10afa2f14066850501a602ec0df40d384ea034c06ec2fb005604b2069c01921b609fc00d813a817f168431a81a1001214147df83ef0bdd00de152822f075900265e281a1019a18d42d08541006e002406982a50fe217bc5be80bf0e7a021c23e82eb02a218f447640d381a600242a080cd195e00dc26c8529178a18d42d0808101ba11f42f7801917de32e4635817b0be61c143428511066231ca0bdc27f129d03762a080cd006e15ac0048caf09f213845e280dd0bda006475b820b040e2fbc6398331041903760d080d301ba002401b84e30a822f14066863516fa1cf427b863d02a31e4c19440d3801215044764009806e138c0d0800900321cf427b80d302fa006a069c4e303d62d2a004c1a1171e03345e2803709f2150431a85a1001215ac0a882a50fe217bc5be847d07561e4c25090ed219e4374878833f01a505462b5801b04ea09fc466883b01363e72004c1d7006e) (ReplayFast.packedGroup 6 0x33320d9c27f076106b62d0859f034a0da42a341a59c1e01d410e8df080bf074c0e0859f0afe160c291805f195e15ac0cfc809104d017e0e0857f03a6160c2918075005615ac02f8dbe82a70d740cf40918176020203ac1c502a614a403a85a10b0615fc2cf809082a7054c0eb807500ae0694716834f1c8d069603a805706ca0d44713419f86b233aa0ccc033006236320b3cd151a1a0d4465d415383ae075467940918a46001a03ac09100ea09f40e281d71b7e08846e8409183ae024207fc5a30b4a026a048c09103aa07342cf833d01fe23b40b38cf302a6019c25686190d4e09bc26e83d7079e390a0b3c59f11da168407c86fd045e0c6a0a9c59f0b46078204ec5a10b3e330a048c0ff00da024404e859f055e483405d802b1c8d0246147809104fe006a048c09111720a3c2d085e30b3e08cc1c181670e5e0992048c0910706045e2d089e0812309fc147806d039a0af407f85a10b4602441d8839b1c0e16844b64091812203fc2d185a10b3e06640a681530942253c22f8cdb1c1e35b46a78d89022e13cc0da41998b3e253c7054091812203fc2f485a10b3e1614242819908e6093400d894f1c1e35b46c4819d89e6149a0ccc5a10b3e036207fc0ff0b0615fc0eb81c50a4503fe0eb80fe820b168c1bf40ff8b42167c0cf832f033e03fc2cf856b0102394207fc1a50b3e067c657819d045a16842bf8585000e0e2c08281c5039a075437e8f710ae206641c180ff0876127c27e8aa51b4a142c70941998b3e32bc2d0838b0b62169410689e50332142c6bf8193194d06666cd8193033104160d68231034a06742bf85870b0a06cc04f81050496110427e91f2836716842cf800703aa3dc20d6c5a10b3e067c8cc41a5833a16842cf8585034a001c0d686fd0ae606cc11882e6836716842cf80070bd2178c88d854e835b167c0cf8caf0b4206941c585b1045a09fc5448aa51fd62eca0d2c1c51b7e069413f8bc90582089c70741a5884a17a42f585e3034a034c01e8e46834b168c2d280ea833f00ac2b58e51038a08a46df419d8b421de20ccc5a10b3e2e9456c82071955065e06482ff243d063e1d88c8e8317298417b8986831307440ec85008257257409540cb84ea032c30441879392157c621407988a601e2057c191015d0616240802107ae0eca0c0c275006d05f687290ef08c6400a05cc4b715c602e20b7c4dd0322198425b8ae31689058e01584dd032203240a2c14515a902be0578608826f156c4cd40dd8586037209ac42704d504be00b8c69001704bc00540a7814e0944207897c82630eb4530412f86be137a080d0bb0962406a07bc4810c6a06b2057cae30b39016e07c86ef00b644641d5405b80b6002407c86ef13ce02bc07c86ef233902be02d81c300b6002407c86ef03fa03e4377813680f3115461e405b875616ac07c86ef196203e42e886ef00b609fc297405ba11e03e409a86ef026204bc03c805b015e03dc0b140af825e01e400c873d0756169c2ba82570a7d016e00c873d0756169c0808e8300b61cd424d816f005206ec057416f81ee13720b1c4ed11cd01e609a80f90dde04bc19681bf041201e209ac0cd025d04c607c85d10dde09fc28d412f81f21bbc7fd41158b0616841ca409781aa025a081c1a1027103b606a825306ae4722072c5e30bd60b9437e40df91da03e413340dd9d5a3b8c2878ef88197286c2aa40ab9a820b3a03bc19109b901c607585a30f95014e42c81df10f5013e2018a60809b149c2ae896316ea057c60640138026347c40684ce8027347c18b84ce80130fd42e2804d0012004c75e804f00a601c42c880e5093101c600e804d0012004c75e804f060e014c2e283f50b46061421a87130206061c2b783c0809f35146f785df009e1a4403883f501da1c4a00ec2791d7a168c1fa85c5009a0024009801d050201dc21a86310d22061479281d102e210940e980070b3640bc74e90210c0a40aa03bc275073a05c40e881d315f601dc07c83ec80ef07444d4401d8026067c02680ab00ee00740654077815601dc241804d1d7a0c043a480dd05a902ae00985910b8a07040e9852280273af40098d1f00ef0024267407184ea1e42009c27900ee004c140828709ba4832009c0710026141c026807705aa0a0412e83f50b4602ac2ef848322ee05c426e823507da011c0dc83df033a40c48198e97200e40341b281b281570fd403b841c80e3006403880ab002a0afc8ee862c815708bc1078217238e0104589821b164d01c600c807103ae083a038c01307ea168c5ec81ea80270024140854700260fd403b8ce2802700640268077001217141fa85a3015610842ef869100e2004c91380a4815701dc0048281009a037c00380aa81bf17142d185170d2102ae00c83f50bbe26a42108047015501de03b8ab681970fd42d1817d01bd01de06580090502388c076807709061522076c10301b9002631a828100320fd40d080ed06462a7c0048dc3084201241234009850217942418009241903b600c81a10e7a013431a869109c205f40cc40e584ea05f4073407189d20e04008818a809b1664026895100e101de26e826480e308f41218245009a133c241920901ca14dc0738286809b0134121824500ee01c4014830b0b2a18bc2674077847a0e74121824500ee133c12180190c5101de1fa8d1f09061d2403b404d8486)) (q (ReplayFast.packedGroup 6 0x1694016804700c237ac71e86e9187a298406a898d043a414a030c5a3081a0582023c04d000a01b4694857f0b3e168c2c2843704e100b6023802c809b00142d185a5023e03aa023c5a3000a15fc2cf8585086e0542016c0050b4238f470d86e906da391c07c818e804f00c42d180050bd216842bf85a50b0a015c03c802d1c8a38f402686e91c3630f4530804705ea0cac4078027086e34a403980d5014d01362d180790b42169471e86e906aa30f417e818a805b00b400240318bd2178c268402f80da0012016c0ad145d0086222803c800b00b4010809101020134002821b1b6a35940338db90c3212d41e6402d80ea0084048808100ae0134002809503b614f40168061043618646da821f0d4e0f2c6e085b7072636c2016c5a5005e00b40188d1b0132340204ac1d3004202041bc805681230134002821b19a1023621284c8810300840408ce919c20d1c675408180420204712834f1c7902061a583611c4d0136040802100ea335c0028da10b461694075827f01a201d46f3804d0c2a193c2f485a10bc6167c147811d1bd635ac26b82270d2a337425a82c9187a298433e84bf0cc2149c8a680b4810301d4690859f0b461694040863f04fe0ec42d0859f0b4616941948c4301aa2642040c07501fe3482026c06700ea0d846f54005838200140f681e303da07242d0859f007e00ac8cc403f80ea37c46cc81ef1ba100160e481c100ea00142d0859f007e2ebc134827f04f6069201fc1c900ea00142f581c1041e00fc2cf802b13c900fe03a8df1043e15ac7284005800a03d40e48075004200fc00285070bd6390c716830301020704026403f807e00140e481e304323742040c30306ea015a026c2171b320bc401880611c72056c269403f800a008403a8df11bce335c6ef834b0a7a015a002c03f0a0e00840dc804d067a070404685070db619e48cf861900c2352c0028081071a363a046c535076214ca040c1c11b25013602b835106c6389201fc02119d200fc02b834919c100fe294837900430084294808106ee017c01f808d009a38d2046c0751bd636542f582f1073e085c68984dd01290136040833d007e33ac02f8d9500620184307919f1c4e00841768d810a32141c1de8e48807f00fc0108529066e020201fc0910c660234026805f004200fc04e81051b1e3404016809e820b01d42f582170b42168c34686330b3e1694018809f1a1a07e440784dd083e349204fc5a10b3e360428381bd04fe04b204ec05f004200fc040833d00ea377c6c2803105b2360421685071a6a09b40de4091811a013402f802101020cf403a859f0b460e441eb83d1075202446ef8d8500620b642128132812302446c78d01005a360416c821f0a0e109c6cd8cf51b2d024601880610c2247040bc8d0d1b02141c284856d1a2d02360268081067a017c03a808d07220e7c1d48d911bc60244687408d8042020429483370b42168c346805f0b4a203c26e87a3011902562cf84c2811b01d42f582170b3e168c2d28d911bc6343c69381f9083d013602f804d19ca0bc41cf808c809b00840408529066e013402f808d999a01d466b8cbb03f217ac10b85a10b461a342cf85a5101e137420f8cbe809b020467082ed009a017c666807519ae0cf40108391075232ec0bc861f237644b419a8d9d19ed0206010852900be015c046839102a602541d481670102096204accdf06ca386a046c0210a52168402b85a3064a07ea040c07506a2182c6ef81f91b1d00fe010852900be0202010c03f004216841e884ce807f00fc03dce47022e01d410d8dea807f167c2d1803f026600fc04e8585020a33b4147801a807f017c01f802107ba01ec0ac829d0b4201d42f58fa680f7008401f805f0bd2178c268807b0296096a026cce119d6160c2bf85870b3e16141dc83bb07a20f546728cef086e119c0a184271801008601f805f00ae023467582d1199a33ac03a8cd700ae17a42d085eb0b3e168c19283a90042085c65d804d03f20f4c1ed83051d76027a046c05f02ca015c03a808d012a06120b2ccf31b32025472340f5839233ca01fc0f500ea00fc1b48164807f00fc39380f480cb0cf403240f580be01d402b808d01ea391c0c2cdeb0436045e0e48db881eb01d404a81bb19ad025602b80750b42168c1ad834f1c2e377c19283a907221ec4686408d999a363c1a78d94809b015c2d180790ff900fe01f85a1099d00fe02f80750b4217ac2cf8117042e083c1d480950afe01342c281a5086e02348e3803e812b015c2a382b2812315940bc408180ea076a01fc33d0ad6017c2bf859f0b0a0da401f843700c2183c8cf8091010202ec1148db8812338bc7248e1f1c9a0ba4373408d8ad6167c675809119ed01ee03a85a101ea2782026c05f00ea17a42d0859f0b4616141dd804d011a025490380f505ae061426e807a8133047404c404d809a06920b2cdf1043a383a026c05f035a00fc2d0859f0a8e0cf410281b5009a0f5c0dd80610c2247040b2839102f208741dd85e90b0a37e46fe8d0707463804302842502fd013602f803f036a071402681bb843a336a0b2c21d1b11013603a85eb0bc60b940df85a10b3e151c19e80610c2a193c0dd85a10b3e168c1638165170612b4228804c838b087470341bf839234fa0ddc1c9043636920dac0751bae07240ccc2271b4100fe0cc8cdf007e) (ReplayFast.packedGroup 6 0xec40c0855900b601fc2ab86eb22061bdc0178b4d06760b4c152804d192e1d6c115845880ff06041d8805b0dda19843758027125e2b8c04684ef00fd023604683b1005e0024218408d8762016c37680270b02023402b82e1051902360d9808d003e0ec402d86ed0302149433081df049e15e42bd857709ea22d4590408d803e0604124809a805f00bc13c83b0810b11c4013408183ca009a017c55f09d613c401783b080ff16b41f8402f80b613ac13a82890a7200bc4f3407b810a137203cc22300ad01d60ec903480e70354531406d839e0dcc02b406b8aba2322000c001097501a6000823a80cf0004062405f80020e82026c001070d012600085ee803f09d400f403794c62cf200fc01f052a012200fc27500d2013468f801f00ce0ec40db8e2b006e113c0138311090603642e786ed0d7a017a034c0370622120c20d81ff02a9019e4768037806e013400f806b07620c440aa80e100ce01a41be848308360fac0688e2b004e347c19880d908ca1afc8a08ed2806f01ac0aa80e3006d01ae198919900cf120c18892090886068c0aa80d101c6013468f8cc301761804659832880c309d4310405f889e23641f483c5075e0df487a88c8809b09fc13a80498622120c024800f0749012613a815509060c44073804905163b6c1da403f890609d413f83a4806b068401f4005806a0cc40024035807e00d4002404787be073c02b403f800a0d0c01f801b051e230201fc0050ece00ac02b845304ea41042e586f30d8e172419486131336247c0ae8996807b11f40134005876200140018ad6800b0014147831a80630ec43034005850a00c401e800500ae08bc03c85c907620a943018a1b1966270c8af81910dda083c330867103ba202c0954005876200f46478057000a011c01f8026808f00142e483b10c06015c22a915f0dd60f245a2403f88aa457c37591030b521224345822b0be900f62fd82a500620ec4142802b007e2b6c11b85af0192459c0c880d1098e00f426e403f800200ac2fd82a500620ec4142803f008e443c1c38027009a1bbc90f86ed0cc219c410580d1097a04aa026c001006200fc1528047070e009c2408f5d0c4a0ec40158a87024e1ecc0ec8d5c808f0ec40b1403f80560ec448d898f046e1bbc37686eb2206000433885a9054a0e1c49680271ea233c415c880b0aa61182018c3b1050a299a017c239009900b615a865f0cc2440c33e865514220b2a013c027190e0a54469402791a6009c017805b005a260401886ed18fe12fc6184031805e26040168c3101f2009c01f8f4901da114c0c8805709ba02ac44785970b16138439280ba805f00fc0188027005a30c401789811e92114c0d78056805b2cd401380470762016c11c802d19122e4c026c6f70d061bb43388ba104324612023c27514ae2604023804d1782013401f84dd0356066c3f7830f11a501362fb823f11a5011e018805b0dee00b45c88b310676322201fcc7b04ea295c59a8239005a2e4c4c0815f191203ec15882610a3a19f43318c5501a203543388191055230c48c28def03ba07dc90289d3058a0c8c052402d84f200b201ed10f097900b6148802d190e00c61d88c7e805b0a440168c86805f13740c880bf158900b60138ac5130200ac11b8197012e30c2013c27514ad008632c8ab1182900161d88ca88007097400d40018042001403685a30b4a03ac002802100da167c2d18003011a00140018001007a34bc0e382291a3900860018001000a15fc2cf8585004e0084016862b02323e2421e81c70176067c657402d800200142d085830afe167c010802d00ae01fc00140278002015c00185a10b3e00847c480071c5a0d1c7214003800200142d085830afe167c01380031c8e00b600381c70a3d009e00180011c9200142d0859f1c8e389c7c48509195e01b47f34021800200142bf859f03960452001c1d9000900062cf800311da00bc00285e90bd6178c02b802d023e07640008d2901a60d34692400180064164016800500be01d42f58001042e0a3c0ec80a10426009c02b80030bd216842f1859f004235dc6f58d951c8e0874703828309a20672000c005237a0014016811f0232009c02b80030b3e168c0188001007e358c6808d95027e11e401e403f800a00b408f8027000629a408c803100ae167c2d185a5032609fc1478a471216287c09e911f00420132000c0751a3634840fc80008063015c2bf859f0b4616942c289cb083e34a4222843d13a100b60018f3e804f000c002859f024223b2001c005004e048401680030b4218744734003800a009c090802d03b2000c2d1857f0b0a391c21b82f8805b158c0169053000a071c03a821d033100b60018005004e04842bf859f0b46161421b84c88007158c24280030056229a001c0750bd6001401381d101520534001820f02421684473861d1086076401f40278b46158c2d28027090a00b402388a70f9200bc018404d80ea381c6f582c71aed011e0188027000a01d413e80f900d60a0c03680e4806300b401384850ac6168402b8031008e0b7c1ec4047805a015c03d8031889a00f2016c00500ea013469081c704363472013c031000a15fc2c28027009a00b41b78437008e01847258e471c5a109c01e4061809a168c00285a10b3e169406f81190fad011e002859f0b460544694402d804e00c42d1856300ea))) (q (q (ReplayFast.packedGroup 6 0x37a46a28ebd016d0176004805c814f003c11f800c813302946e9409185220216147800e80eb3bdc1848e8e80af015c8129033016a3a5a02bc075017a015c74e40759d2602e481540238a52001c03a85bb0e420314011801f099d008e01183bb0a5201d400385bb0e42176406d84b30bca12a404880f10619008e2948075000e16ec3908023052205ca011c02300ea021414a8074810b0a442948075000e16ec3908d68804701d472c802300ea0264040817b0109026614a862a810b029c04280b52046118c7ec40859d0e118c74a40238a5201d400385bb0e420f7c06d808501321f1401180c303e5029e74d80b5205102662948075000e16ec39080db208e12cc638800a810b14a403a80070b761c8418c831f07bd01d6002831d000e033403b400b81320212003c0a70016031403a8006814f0a4400580c907be120c06d80c50166097429480d50196029c63887a5002e034a06ac00b018a032406a80b3056a3a8206acba906722e8a069cc6906723182065d0e31d660f9a064c00b018a02cc00f80c9052a2392064c2910a5209742c482c1014e0a54638810d018e224415a8388818f005c46540b380160a0406280b315ad031618b81f081670a040598339003e0dea059c28115b9029e14a830d0b7a0f0a031c0d1005b00d404c841c8017002c18b8063005a007c25c402d8a5201d402c80d1052217e431b847f005a2e8c06b8ca8805b0a440168295112100b6294805901a20a442fc847f229a00b463a8cb109b60a54068914d0cbe440c23f8241014e1344242865511dd018e005831700c60a0403ac01f00e9018e00f837b0289002e062829511d20314148852900b21c842df85f908fe0ce405987a70016131403140b3863a2392005c33900162392053c4c50162048c040400b8f2e17e40d383e301660d4c87185291c1a070406e800b014e087418940c5800e003c191827d0a523e641874027824a009a038c33d00e101be19e806e80af0d2402b40c1868e015a05fc34500ad02f61a5805681770d3c02b40b986c6015a05ac35100ad02be1a0805681570d8402b40a786ca015a052c44900ad028622f84aa804f11cc013409f88ee009a04ec493004d026623d8026812f0ff401340958bb6009a048c4a92386129a046d0b7085a3ee2043c08d0122021c7e240918a1210ba046c1351f8a10ac86e4087864e10ac28590da80ff09cc02b407986e201e2035c06b115900de01b8a608007000c175407b800618fa03bc0030a2901d6001826480bb000c02e40718006115a037c00308b9017e001845a80b7000c639405580062eca026c003133d010e00189e4807f000c64d4031800632e2017c00316a100ae0018ae68043000c626401d8006003407b8cc28037000c65a401180063fe2007c00311d90036001920c800b330c001c0050036000c0078331000a016c006827500fe0134144400f80b61bb4330802b001b09d4017800d09ba0684010805b02de1bb2006c00d0342000c00f805700ee0074017809101fa03e40e081cd03a60aea006c0110006003c03b803104fe0032018c003003e015c0c181c903ae0a4c10d82ee801b000c241800f001a01c4018807701f2007c002802f00de02a426b855100e9003e0068003006201dc07c801f003a015c017800f017a024407e803f1e9e07240eb8f3304363d0201fc003003e015c03b80f9001a007400782fb078a016c3798697006200bc04880fd06ce0e440f6860a8023000c03b801f003a02ea007c003007e01da006c00301de01c40188077003e007402b8483000a09d40178011001a003c02a831f010e104407e8043076e0ed4211861b03f60ee402f80450b7207240eb8551080a0f6c0b484d1032a079a038c00300ee02540dc85c30ca2023418f830b056e179c2ee803101f2007c00e805704ea00bc04880fd00f61eac0388dcf0556025c002802f045a0b7444540979136083a03dc00300ee007c00e8651011a0c7c18582b7012a06e4048807b0bce00c402d86ed0ce2120c13a82cd072e12541fd86a503ae077410b80bd012e373c155885919ce21ea04bc057000a00bc0ab810902920ab426a855080f7000c03b808d063e179c03d801f012d0256001808d063e179c03d803100ee007c04a809784fe01ba04ac0910006007c03b801d01f2015c1c881ed005e172407e854700ae060c77980bd0c163d3a048c00304fe01da046c00300ee120c13a8e230846152413f80c6806b0fdc01340318662000a015c275015e1372002c27903ea000c00280310056000c2a18df3021e0b6c060818c805700c40158003000a02ec09c819100ee032a015c2790043000c01a807704ea13740c8802080070244046802b0206015c0018181118211d44194091800600bc4724003811a02541478003005e024204ac27f006902367fd802b0dde1bb43308a3f030202340c8825301aa0252046c02b147e02340c0813900ae11d404ac13711e502360c38097012a023204bc18101aa00bc4c840958072172420a831b08a6015c017816b0006024613f8ad6811b39a40c04035820600d203fc02f195101de00f8004809b00bc2e48991065213945d14021805600bc532802118da03a45a1402f876209d402d86ed0cc200bc2758077017100be03f855703020ec402d86ed005e013400484bf189501362ab8c6f009a01fe27587d2809b) (ReplayFast.packedGroup 6 0x121c01a808100160a8401080610059000e002800100ca000c00884ad0012102425790b5001a3b2c0038369084642843b28033002e010a003c4af0022001c042800f0b1a008c20d400d8022001c1b7836b21d20212002c001095a001c0048011000a02142c6806d083a1d9400680a3023e071c9108093093a15c4043400d800e0014042806d0022163420d8001095a0194004803f0046003c05980910019003e08090b6800b002400084ad00ca0014001800f0b2600840048019018d003e0088001095a01940048035005a0764012803f0102002c1f080f0800b004400084ad00ca002420d803503b2164c00d80b3014a121c77890cb017e4362000c00100070084044400180ca003c0098003004e102423f80ab003a02c42628001005a108c25e817b002a00a401b8004805342b485a84631fe500560a39046800b017c35a91a7000a02ec8538fb30be23e0a002cecb1cee17c47334001800200a2001c01300ca00bc013800300521e5c01180051d9a42dc05d90a880070054001402f8082009e004800f18b9004e004800f0362007c01780130082041a009c011000e009c20d858d00260212017c00f00ca00c4008800700121024042858d083a106c3b2802306d642dc7dc8ecd00e21ad402191a72459003e03280070012003c017803b0022005c3b28423083a0da40474017803e00243498016807700ec007403f877631c41f0817e807700240178065004200645f18016805f019401d8023007e0056010802f070900161b48275000a019400a80d1004200bc0eb81d3011601a40ee83a90d72084441f403f8012000c8548765011900ee0328007197a42342c68085006200a63cb801a801f01940078029003b00fc0018079003a0002014c00f00ca00240558029004e005c012849d006f048423440298022002420d80350b26005a007c04107e6010459e806508120924542803700520114024812702523274246800f216a406485987030cc204c4027803b23223372024cff31fea1f3c2468429085619cc8a28ad2808b00240a7801680530104040802d024a03440144041800e489201bc0090b2612141248c9d0b6617d4381866100c6013a003c00700420c82015c01f03620e642ae80a0805312bc01b40078bca01dc0108007008200ac0038021038e002401c801900f601dc03c8469012612742b780c1010d001e00380770042011403d80ad00ad001e0038021008a01ec03b80731bb200a4056807e805301dc2f283df0e9203bc00480db18e201ec18f8023073e00a41cb800b018601d2003c0090072008400c807b00ee028c1e2825f01b60f7c638804b000e0e7c1d4800b00ea020c092807d0132232a022c021017100fe01881d90049009e0108047003b0074008841d0b1a00c404b401d823a00741b580a900b200fc040814d00b90076000801f060e06c40188e8b023a007c013806f013a002413a801d0ad604740888621037a021a013c09701690006000831d023609d408e80af03d200fc0518095000a019a000c01d0236009c051800504ea014408e8045012a0002022c027023a00fe0048047007e029a013c0b70236105c08e801101620e7c011809d00b2009c03a86d700f60124022831a816f09d420b811d00220bca03ac17d00ea02ec05b401d803a02f2060c06d23ad02f6010806d010a02e603b8046816f434486f84631ffd02ae00880090815021e0328086804b009405b80ab01823b1205bcec9017a4292043c12f0c4602cc04390728123024406740b5812205d203ec09100f902ce0488224815f024407940598122048a001c059000502b60488d68814f316400140a1812225b2044c0910111027e048876a813b024431c40978e42000a047cfed000502162ec800280f7175c00140778bf2000a039c5d3000501be2df800280db16ec001406581220af202ec09102d9016e048888280ab0244445404d81222242023c09102e1010e032820100dd00fe04880f3029a028201ec02110b100e6140800280631514001402f8a82000a015c62b015a101a013c03d013d006e00d80271d8a04ec8524027815e02fc764401ba13e3b0c05d909c80330044085904b08390046241847f0032006c00880388037000c00d80190906009c05182630071009e00185e500361764241858b0312006401c401b8006150400d4021852a000a00ec53b0005006e2da80198006120c14a80190a820efa00cc003052a120c2f285d90b161b341df401383b201b2008c00304c60f7a002c5d5000700140538002801f16cc2fa8485091a0202006c0a521b5002e01a800a800700340028141010a0134010800f005e049c0018072801f003c00880190c6a021401e8dc3005e025c0268021000617f4039809d004d003e017800f007e016c0108275065201ec0bb400f8036156c02d8043003a01340178031000616cc00785f30a9a09d4194807b07c9003e02a87030e1219843388683001e004c047832880270a9c0d4846d04ee00aa004c00900260012012cec7216202ec85140138012004c6fb800c80270024009831d0019004e6a280250832120c23f801304ea044c023402580ba120c012405da42a10644a840138026007c012c07700130a5402e8de90bca419c18685bd0012009202ec2950b7a0f0c004c2810012070c02e4009801201da02ec275050202cc241805c8167)) (q (ReplayFast.packedGroup 2 0x1984881867d1cfe087c1644001807200840008003095a011a001c0050056001400f81b10042000c02a855d00b5000e0008003001212b42c9802d000e0084068887b04ea014c32f8661220619f43ef809f0595001e0028009003e06c4010806a800700140008065000600c400340038006004400080090166) (ReplayFast.packedGroup 0 0x9d40008039004200f4026886b11de026c15a914d0cbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26876 : (runProg 6 (evenMask 217) (s26876,get4 s26876 0) p26876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h23 h28 h30 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4684 u56 56) u120 120),(R Z7384 u108 108),(R u1 Z5 1)⟩,⟨Z1105,(R Z5329 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z6578,Z3318,Z3318⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4826 u12 12),(R Z7671 u99 99),(R (R Z270 u5 5) u8 8)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5422 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2388 126),(R Z5827 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,(R Z6760 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z529,(R Z4942 u78 78),Z529,Z529⟩,⟨Z1735,(R (R Z5520 u93 93) u127 127),Z1735,Z1735⟩,⟨(R Z2608 u118 118),Z6046,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3881,Z6887,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5613 u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2950 121),Z6352,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4362,(R Z7124 u108 108),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4738 u12 12) u78 78),Z7466,(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5351 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2187,(R (R Z5750 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3376,(R Z6630 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z361 71),(R Z4843 u12 12),Z7773,(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5439 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),(R (R Z5854 u56 56) u120 120),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3689,Z6806,Z3689,Z3689⟩⟩,⟨⟨(R u92 Z589 92),(R Z4964 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1757,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1757,Z1757⟩,⟨(R Z2662 u99 99),Z6126,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨(R Z4010 u12 12),(R Z6925 u99 99),(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1952,(R Z5639 u117 117),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6406,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4422,(R Z7181 u99 99),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4782 u12 12),(R Z7518 u108 108),(R u65 Z62 65)⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u99 99),(R Z5775 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3452,Z6680,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4865 u12 12) u56 56) u120 120),(R (R Z7799 u99 99) u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5478 u56 56) u120 120),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2482,Z5962,Z2482,Z2482⟩,⟨Z3739,Z6837,Z3739,Z3739⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4986 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1820,(R (R Z5571 u93 93) u127 127),Z1820,Z1820⟩,⟨(R u84 Z2707 84),Z6232,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4082 u78 78),(R Z6988 u108 108),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5265 u56 56) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2019 71),Z5663,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6446,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4506,(R (R Z7274 u99 99) u108 108),Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4800 u12 12),(R Z7608 u108 108),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1358,(R (R Z5400 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2308,(R (R Z5804 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3564,Z6731,Z3564,Z3564⟩⟩,⟨⟨Z481,(R Z4887 u12 12),(R Z7831 u99 99),Z481⟩,⟨(R u92 Z1650 92),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u121 Z2541 121),(R Z6002 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3830,(R Z6866 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5009 u56 56) u78 78) u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1836,(R (R Z5595 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6292,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R Z4302 u56 56) u120 120),Z7057,(R (R Z4302 u56 56) u120 120),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨Z1032,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1032,Z1032⟩,⟨Z2078,(R Z5692 u127 127),Z2078,Z2078⟩,⟨(R u126 Z3199 126),(R Z6508 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4594,Z7320,Z4594,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4700 u56 56) u120 120),(R Z7407 u108 108),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1114,(R Z5334 u93 93),Z1114,Z1114⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨Z3333,(R Z6588 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z294 u78 78),(R Z4831 u12 12),(R Z7701 u108 108),(R Z294 u78 78)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5426 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2404,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2404,Z2404⟩,⟨Z3633,(R Z6772 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z541,(R (R (R Z4949 u56 56) u78 78) u120 120),Z541,Z541⟩,⟨Z1741,(R (R Z5531 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2619,Z6068,Z2619,Z2619⟩,⟨Z3886,Z6892,Z3886,Z3886⟩⟩,⟨⟨(R u65 Z849 65),(R Z5037 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z5618,Z1919,Z1919⟩,⟨(R u121 Z2954 121),Z6366,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4372 u93 93),(R Z7145 u99 99),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4743 u12 12) u78 78),(R Z7471 u99 99),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5356,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2195,Z5755,Z2195,Z2195⟩,⟨Z3415,(R Z6642 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4848 u12 12) u127 127),(R Z7780 u99 99),(R u71 Z365 71)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5451 u56 56) u120 120),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2452 u127 127),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3707,Z6813,Z3707,Z3707⟩⟩,⟨⟨Z618,(R (R Z4968 u78 78) u93 93),Z618,Z618⟩,⟨Z1761,(R (R Z5555 u93 93) u117 117),Z1761,Z1761⟩,⟨Z2666,(R Z6154 u108 108),Z2666,Z2666⟩,⟨(R Z4022 u12 12),(R Z6939 u99 99),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩,⟨⟨Z908,(R Z5218 u117 117),Z908,Z908⟩,⟨Z1963,(R (R Z5644 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z6418,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4440,(R Z7211 u108 108),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4786 u12 12),(R Z7550 u99 99),(R u65 Z66 65)⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨Z2247,(R (R Z5780 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3469,(R Z6698 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z4870 u12 12),Z7810,(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5487 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z5970,Z2495,Z2495⟩,⟨Z3757,(R Z6852 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4990 u78 78) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1824,Z1824⟩,⟨(R u54 Z2720 54),Z6244,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R (R Z4108 u78 78) u117 117),(R Z7017 u99 99),(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5274 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5670,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3071,(R Z6468 u99 99),Z3071,Z3071⟩,⟨(R (R Z4544 u56 56) u120 120),(R Z7279 u108 108),(R (R Z4544 u56 56) u120 120),(R (R Z4544 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4808 u12 12),(R Z7616 u99 99),(R u84 Z181 84)⟩,⟨(R u92 Z1372 92),Z5406,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5808 u56 56) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,Z6740,Z3572,Z3572⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4895 u12 12) u56 56) u120 120),(R Z7843 u108 108),(R Z488 u78 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6010,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3854,Z6872,Z3854,Z3854⟩⟩,⟨⟨Z802,(R Z5013 u78 78),Z802,Z802⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨(R u23 Z2840 23),Z6304,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4314 u93 93),Z7070,(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5313 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2082 u120 120),(R (R Z5699 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3205 126),Z6516,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4614,Z7334,Z4614,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u117 117),(R Z7437 u99 99),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),Z5341,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5740 u56 56) u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,Z6596,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4835 u12 12) u56 56) u120 120),(R (R Z7714 u99 99) u108 108),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5430 u93 93) u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2426 u15 15) u39 39),Z5841,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3645,Z6785,Z3645,Z3645⟩⟩,⟨⟨Z573,(R Z4953 u78 78),Z573,Z573⟩,⟨Z1749,(R Z5536 u93 93),Z1749,Z1749⟩,⟨Z2634,Z6082,Z2634,Z2634⟩,⟨(R Z3986 u12 12),Z6896,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩,⟨⟨Z864,(R (R (R Z5044 u56 56) u78 78) u120 120),Z864,Z864⟩,⟨Z1924,Z5626,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6378,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4382 u93 93),(R Z7155 u99 99),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4747 u12 12) u78 78) u117 117),(R Z7479 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z1220 84),Z5364,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,(R (R Z5765 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3427,(R Z6652 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z369 71),(R Z4853 u12 12),(R Z7787 u108 108),(R u71 Z369 71)⟩,⟨Z1557,(R Z5463 u127 127),Z1557,Z1557⟩,⟨Z2461,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2461,Z2461⟩,⟨Z3715,Z6818,Z3715,Z3715⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4978 u78 78) u93 93) u127 127),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1773,(R Z5560 u93 93),Z1773,Z1773⟩,⟨Z2680,Z6184,Z2680,Z2680⟩,⟨(R (R (R Z4038 u12 12) u56 56) u120 120),(R Z6964 u99 99),(R (R (R Z4038 u12 12) u56 56) u120 120),(R (R (R Z4038 u12 12) u56 56) u120 120)⟩⟩,⟨⟨(R u23 Z935 23),(R Z5243 u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1973 u118 118),(R (R Z5649 u117 117) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3029 57),Z6426,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4458 u56 56) u120 120),(R Z7244 u108 108),(R (R Z4458 u56 56) u120 120),(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4790 u12 12),(R Z7574 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5390,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,(R Z5788 u127 127),Z2254,Z2254⟩,⟨Z3475,Z6710,Z3475,Z3475⟩⟩,⟨⟨Z440,(R Z4876 u12 12),(R Z7821 u99 99),Z440⟩,⟨(R u92 Z1633 92),Z5492,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2503 u108 108),Z5978,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3763,(R Z6856 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z745 71),(R Z4996 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1828,Z1828⟩,⟨(R u54 Z2729 54),Z6260,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R (R Z4118 u78 78) u127 127),Z7037,(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5283,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2057,(R Z5676 u117 117),Z2057,Z2057⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6486,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨Z4554,(R Z7288 u108 108),Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4814 u12 12) u93 93),(R Z7629 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1387,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1387,Z1387⟩,⟨Z2342,(R Z5812 u117 117),Z2342,Z2342⟩,⟨Z3591,Z6746,Z3591,Z3591⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4933 u78 78) u117 117),(R Z7850 u108 108),(R Z492 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5511 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2572 54),Z6020,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3861,(R Z6878 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z807 u78 78),(R Z5019 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5604 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6326,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4326,Z7083,Z4326,Z4326⟩⟩,⟨⟨Z1079,Z5319,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6526,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4642,Z7362,Z4642,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4730 u127 127),Z7458,(R u65 Z26 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5346,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2180,(R (R Z5744 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3359,Z6606,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z327 71),(R Z4839 u12 12),(R Z7727 u108 108),(R u71 Z327 71)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨Z2432,(R (R Z5849 u117 117) u127 127),Z2432,Z2432⟩,⟨Z3663,(R Z6789 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u92 Z580 92),(R Z4959 u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1753,(R Z5540 u93 93),Z1753,Z1753⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨(R (R Z3996 u12 12) u93 93),Z6900,(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5050 u78 78) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6394,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7167 u108 108),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4772 u12 12),(R Z7497 u108 108),(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5769,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3443,Z6666,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R Z4859 u12 12),(R Z7793 u108 108),(R u1 Z389 1)⟩,⟨Z1566,(R (R Z5470 u56 56) u120 120),Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3732,Z6831,Z3732,Z3732⟩⟩,⟨⟨Z653,(R Z4982 u78 78),Z653,Z653⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5565 u93 93) u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u84 Z2696 84),Z6200,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z4058 u78 78),Z6976,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5255 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2007 71),Z5654,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z6434 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4478,Z7263,Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4796 u12 12) u56 56) u120 120),(R Z7601 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 Z1328 92),Z5395,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2264 u12 12),Z5796,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3498,Z6716,Z3498,Z3498⟩⟩,⟨⟨(R Z461 u12 12),(R Z4883 u12 12),(R (R Z7827 u99 99) u108 108),(R Z461 u12 12)⟩,⟨(R u92 Z1643 92),Z5497,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2507,Z5988,Z2507,Z2507⟩,⟨Z3789,Z6861,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z751 71),(R Z5003 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,Z5588,Z1832,Z1832⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6280 u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4254,(R Z7049 u108 108),Z4254,Z4254⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5296,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2069,Z5680,Z2069,Z2069⟩,⟨(R Z3118 u108 108),Z6500,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R (R Z4578 u56 56) u120 120),(R Z7300 u99 99),(R (R Z4578 u56 56) u120 120),(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4820 u12 12) u93 93),(R Z7636 u99 99),Z247⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5418 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2377 126),Z5817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,Z6756,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4938 u78 78) u93 93),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1704 65),(R Z5516 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6030,Z2589,Z2589⟩,⟨Z3866,Z6883,Z3866,Z3866⟩⟩,⟨⟨Z811,(R Z5023 u78 78),Z811,Z811⟩,⟨(R (R Z1869 u99 99) u108 108),Z5608,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2946 57),Z6338,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4340,Z7107,Z4340,Z4340⟩⟩,⟨⟨Z1088,Z5325,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),Z6570,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4654,(R Z7377 u99 99),Z4654,Z4654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4686,(R Z7393 u108 108),(R u1 Z6 1)⟩,⟨Z1107,(R Z5330 u93 93),Z1107,Z1107⟩,⟨(R u121 Z2126 121),(R (R Z5729 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨(R Z272 u5 5),(R Z4827 u12 12),(R Z7672 u99 99),(R Z272 u5 5)⟩,⟨(R u92 Z1430 92),(R Z5423 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u126 Z2391 126),(R (R Z5829 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,Z6761,Z3619,Z3619⟩⟩,⟨⟨Z535,(R Z4944 u78 78),Z535,Z535⟩,⟨Z1736,(R Z5522 u93 93),Z1736,Z1736⟩,⟨(R Z2611 u118 118),Z6052,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3882,Z6888,Z3882,Z3882⟩⟩,⟨⟨(R u65 Z843 65),(R Z5034 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5614 u56 56) u120 120),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2951 121),Z6356,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4366 u127 127),(R Z7138 u99 99),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4739 u12 12) u78 78),(R Z7468 u99 99),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5353,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2188 u108 108),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3380,(R Z6632 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4845 u12 12) u117 117),(R Z7777 u99 99),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5440 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2449,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2449,Z2449⟩,⟨Z3690,Z6807,Z3690,Z3690⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4965 u78 78) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1758,(R Z5549 u93 93),Z1758,Z1758⟩,⟨(R Z2663 u99 99),Z6136,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R Z4012 u12 12),(R Z6928 u108 108),(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5056 u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,(R (R Z5640 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6408,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4426,(R Z7184 u108 108),Z4426,Z4426⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4783 u12 12) u127 127),(R Z7535 u108 108),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z5377,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R (R Z5776 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3454,Z6682,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z418 65),(R Z4866 u12 12),(R Z7800 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5480 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2488,Z5964,Z2488,Z2488⟩,⟨Z3741,Z6848,Z3741,Z3741⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4987 u78 78) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1821,(R (R Z5573 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u84 Z2708 84),Z6234,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R Z4084 u78 78),(R Z7005 u108 108),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩,⟨⟨(R u84 Z1000 84),Z5266,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6448,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4510 u127 127),(R Z7275 u99 99),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4801 u12 12),(R Z7613 u99 99),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R Z1363 u28 28),Z5401,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5805,Z2310,Z2310⟩,⟨Z3566,Z6735,Z3566,Z3566⟩⟩,⟨⟨Z482,(R (R Z4888 u12 12) u127 127),(R Z7837 u108 108),Z482⟩,⟨(R u92 Z1651 92),(R Z5504 u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u121 Z2542 121),(R Z6004 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3833,(R Z6867 u99 99),Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5010 u78 78),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1837,Z5596,Z1837,Z1837⟩,⟨Z2825,Z6294,Z2825,Z2825⟩,⟨(R (R Z4304 u56 56) u120 120),Z7059,(R (R Z4304 u56 56) u120 120),(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z5309 u117 117) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2079 u120 120),Z5693,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3200 126),Z6510,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨Z4598,(R Z7325 u99 99),Z4598,Z4598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4702,(R Z7416 u99 99),(R u65 Z19 65)⟩,⟨Z1116,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1116,Z1116⟩,⟨Z2140,(R (R Z5735 u56 56) u120 120),Z2140,Z2140⟩,⟨Z3337,Z6590,Z3337,Z3337⟩⟩,⟨⟨(R Z295 u78 78),(R Z4832 u12 12),(R Z7705 u99 99),(R Z295 u78 78)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5427 u93 93) u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2407,(R Z5837 u127 127),Z2407,Z2407⟩,⟨Z3635,Z6774,Z3635,Z3635⟩⟩,⟨⟨Z543,(R Z4950 u78 78),Z543,Z543⟩,⟨Z1743,(R Z5532 u93 93),Z1743,Z1743⟩,⟨Z2620,Z6070,Z2620,Z2620⟩,⟨(R (R Z3974 u12 12) u78 78),Z6893,(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z5621 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4374 u93 93),(R Z7148 u108 108),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4744 u12 12) u78 78),(R Z7472 u99 99),Z35⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5357,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2196,(R (R Z5758 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3422,(R Z6644 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),(R Z4849 u12 12),(R Z7781 u99 99),(R u71 Z366 71)⟩,⟨Z1553,(R Z5453 u127 127),Z1553,Z1553⟩,⟨(R Z2453 u127 127),(R Z5862 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3708,(R Z6814 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4969 u78 78) u93 93),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1762,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨Z2668,Z6162,Z2668,Z2668⟩,⟨(R Z4026 u12 12),(R Z6942 u108 108),(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩,⟨⟨Z909,(R (R Z5219 u56 56) u120 120),Z909,Z909⟩,⟨Z1965,(R Z5646 u127 127),Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z6420,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4446,(R Z7220 u99 99),Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4787 u12 12),(R Z7561 u108 108),(R u65 Z67 65)⟩,⟨Z1296,Z5384,Z1296,Z1296⟩,⟨Z2248,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2248,Z2248⟩,⟨Z3470,Z6702,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4873 u12 12) u56 56) u120 120),(R Z7812 u108 108),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z5972,Z2500,Z2500⟩,⟨Z3759,Z6853,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z739 71),(R Z4992 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R (R Z5580 u93 93) u127 127),Z1825,Z1825⟩,⟨(R u54 Z2722 54),Z6248,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R (R (R Z4110 u56 56) u78 78) u120 120),(R (R Z7018 u99 99) u108 108),(R (R (R Z4110 u56 56) u78 78) u120 120),(R (R (R Z4110 u56 56) u78 78) u120 120)⟩⟩,⟨⟨(R u84 Z1006 84),Z5275,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5671 u127 127),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6472,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4546,(R Z7283 u108 108),Z4546,Z4546⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4810 u12 12) u56 56) u120 120),(R Z7623 u108 108),(R u84 Z186 84)⟩,⟨(R u92 Z1373 92),(R Z5407 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z6741 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),(R Z7844 u108 108),(R Z489 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5508 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6014 u108 108),Z2560,Z2560⟩,⟨Z3858,(R Z6874 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z803,(R Z5014 u78 78),Z803,Z803⟩,⟨Z1857,Z5601,Z1857,Z1857⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6306,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4318,Z7073,Z4318,Z4318⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5314,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2083,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z6518 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4618 u127 127),(R Z7336 u99 99),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4720 u117 117) u127 127),(R Z7440 u108 108),(R u65 Z23 65)⟩,⟨(R Z1126 u118 118),Z5342,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5741,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,Z6598,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R Z4836 u12 12),(R Z7715 u99 99),(R u71 Z322 71)⟩,⟨(R u92 Z1439 92),Z5431,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2428,(R Z5842 u127 127),Z2428,Z2428⟩,⟨Z3647,(R Z6786 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z574,(R Z4954 u78 78),Z574,Z574⟩,⟨Z1750,(R Z5537 u93 93),Z1750,Z1750⟩,⟨Z2635,(R Z6086 u108 108),Z2635,Z2635⟩,⟨(R Z3988 u12 12),(R Z6897 u108 108),(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩,⟨⟨Z882,(R Z5045 u78 78),Z882,Z882⟩,⟨(R u54 Z1927 54),(R (R Z5629 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2959 121),Z6382,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4386 u93 93),(R Z7156 u99 99),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),Z7481,(R u1 Z39 1)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5366,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2210,Z5766,Z2210,Z2210⟩,⟨Z3428,Z6654,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4856 u12 12) u56 56) u120 120),Z7788,(R u71 Z370 71)⟩,⟨(R u23 Z1558 23),Z5465,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2463,(R Z5868 u127 127),Z2463,Z2463⟩,⟨Z3716,(R Z6822 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4979 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5562 u93 93) u117 117),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6188,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨(R Z4042 u12 12),(R Z6967 u108 108),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5244 u56 56) u120 120),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1974 u118 118),(R (R Z5650 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3030 57),Z6428,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4462,(R Z7258 u99 99),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4791 u12 12),(R Z7581 u99 99),(R u65 Z71 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5391,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2256,Z5790,Z2256,Z2256⟩,⟨Z3489,Z6713,Z3489,Z3489⟩⟩,⟨⟨Z450,(R (R (R Z4880 u12 12) u56 56) u120 120),(R (R Z7823 u99 99) u108 108),Z450⟩,⟨(R u92 Z1637 92),(R Z5493 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2504,Z5980,Z2504,Z2504⟩,⟨Z3764,Z6857,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1829,Z1829⟩,⟨Z2732,Z6262,Z2732,Z2732⟩,⟨(R Z4240 u117 117),Z7038,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5289 u56 56) u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2058,(R (R Z5677 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u92 Z3104 92),Z6488,(R u92 Z3104 92),(R u92 Z3104 92)⟩,⟨Z4558,(R Z7289 u108 108),Z4558,Z4558⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4815 u12 12) u93 93),Z7630,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1393,(R (R Z5415 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2344,(R (R Z5814 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3593,Z6748,Z3593,Z3593⟩⟩,⟨⟨Z493,(R (R (R Z4934 u56 56) u78 78) u120 120),Z7852,Z493⟩,⟨(R u65 Z1694 65),(R Z5512 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2573 54),Z6022,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3862,(R Z6879 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5020 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5605 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6328,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4330,(R Z7091 u108 108),Z4330,Z4330⟩⟩,⟨⟨(R u54 Z1080 54),Z5320,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2100 57),Z5708,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6528,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4644,(R Z7366 u108 108),Z4644,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4735 u12 12) u78 78),Z7459,(R u65 Z27 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5348 u117 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R Z2183 u108 108),(R Z5746 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R Z6614 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),(R Z4840 u12 12),(R Z7728 u108 108),(R u71 Z329 71)⟩,⟨Z1464,Z5435,Z1464,Z1464⟩,⟨Z2434,(R (R Z5850 u56 56) u120 120),Z2434,Z2434⟩,⟨Z3665,Z6790,Z3665,Z3665⟩⟩,⟨⟨Z583,(R Z4960 u78 78),Z583,Z583⟩,⟨Z1754,(R (R Z5541 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2657,Z6114,Z2657,Z2657⟩,⟨(R Z3998 u12 12),(R Z6913 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩,⟨⟨Z897,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z897,Z897⟩,⟨(R u54 Z1934 54),(R Z5634 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4414 u93 93),(R Z7168 u108 108),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4774 u12 12),Z7503,(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),(R Z5372 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u108 108),(R Z5770 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,Z6672,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R Z4860 u12 12),Z7794,(R u1 Z392 1)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5471,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5954,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3733,(R Z6832 u99 99),Z3733,Z3733⟩⟩,⟨⟨Z654,(R Z4983 u78 78),Z654,Z654⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5568 u93 93) u117 117),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u84 Z2701 84),(R Z6206 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z4062 u78 78),(R Z6978 u108 108),(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩,⟨⟨Z958,Z5256,Z958,Z958⟩,⟨(R u71 Z2012 71),Z5656,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z6436 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4486,(R Z7265 u99 99),Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4797 u12 12),Z7603,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1339,(R Z5396 u127 127),Z1339,Z1339⟩,⟨(R Z2265 u12 12),(R Z5798 u117 117),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3503,Z6723,Z3503,Z3503⟩⟩,⟨⟨(R Z462 u12 12),(R Z4884 u12 12),(R (R Z7828 u99 99) u108 108),(R Z462 u12 12)⟩,⟨(R u92 Z1644 92),(R Z5498 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u57 Z2509 57),Z5994,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3793,Z6862,Z3793,Z3793⟩⟩,⟨⟨Z754,(R Z5005 u78 78),Z754,Z754⟩,⟨Z1833,Z5589,Z1833,Z1833⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6284,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4262,Z7053,Z4262,Z4262⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2071,(R Z5686 u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6502,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4582,(R Z7303 u108 108),Z4582,Z4582⟩⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R Z7656 u108 108),Z267⟩,⟨(R u92 Z1426 92),(R Z5419 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2380 126),(R (R Z5820 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,(R Z6757 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4939 u78 78),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2590,Z6032,Z2590,Z2590⟩,⟨Z3868,Z6884,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),Z5609,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2947 57),Z6340,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4342,Z7109,Z4342,Z4342⟩⟩,⟨⟨(R u54 Z1089 54),(R Z5326 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2119 121),(R Z5716 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3306 126),Z6572,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R (R Z4662 u56 56) u120 120),(R Z7378 u99 99),(R (R Z4662 u56 56) u120 120),(R (R Z4662 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4690 u127 127),Z7397,(R u1 Z7 1)⟩,⟨Z1108,(R Z5332 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z5731 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z6584,Z3323,Z3323⟩⟩,⟨⟨Z289,(R Z4828 u12 12),(R Z7683 u108 108),Z289⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5424 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2401,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3620,Z6762,Z3620,Z3620⟩⟩,⟨⟨Z538,(R Z4945 u78 78),Z538,Z538⟩,⟨Z1739,(R Z5523 u93 93),Z1739,Z1739⟩,⟨(R Z2612 u118 118),Z6060,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3883,Z6889,Z3883,Z3883⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5035 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5615,Z1899,Z1899⟩,⟨(R u121 Z2952 121),Z6358,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4368 u127 127),(R Z7141 u108 108),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4741 u12 12) u78 78),(R Z7469 u99 99),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5354,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2189,(R Z5752 u127 127),Z2189,Z2189⟩,⟨Z3412,(R Z6634 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4846 u12 12) u56 56) u120 120),(R (R Z7778 u99 99) u108 108),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),Z5441,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2450 u127 127),(R (R Z5859 u117 117) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3691,Z6810,Z3691,Z3691⟩⟩,⟨⟨Z599,(R (R Z4966 u78 78) u93 93),Z599,Z599⟩,⟨Z1759,(R (R Z5550 u93 93) u127 127),Z1759,Z1759⟩,⟨(R Z2664 u99 99),(R Z6142 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z4014 u12 12),Z6934,(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5205 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,Z5641,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6414,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4430,(R Z7198 u108 108),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4784 u12 12),(R Z7547 u99 99),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z5777,Z2244,Z2244⟩,⟨Z3456,(R Z6690 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4867 u12 12) u127 127),(R Z7801 u99 99),(R u65 Z421 65)⟩,⟨Z1606,(R (R Z5485 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2489,Z5966,Z2489,Z2489⟩,⟨Z3750,(R Z6849 u99 99),Z3750,Z3750⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4988 u56 56) u78 78) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1822,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1822,Z1822⟩,⟨(R u84 Z2712 84),Z6240,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z4086 u78 78),Z7007,(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5267 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z6452,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4518,(R Z7276 u99 99),Z4518,Z4518⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4805 u12 12),(R (R Z7614 u99 99) u108 108),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R Z1364 u28 28),(R Z5404 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5806 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,Z6737,Z3569,Z3569⟩⟩,⟨⟨Z486,(R (R (R Z4891 u12 12) u56 56) u120 120),(R Z7838 u108 108),Z486⟩,⟨Z1656,(R (R Z5505 u117 117) u127 127),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6006,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3835,(R Z6868 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5011 u78 78) u127 127),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1838,(R Z5597 u127 127),Z1838,Z1838⟩,⟨Z2836,Z6298,Z2836,Z2836⟩,⟨Z4306,(R Z7061 u99 99),Z4306,Z4306⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5310 u56 56) u120 120),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2080 u120 120),(R (R Z5695 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),Z6512,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4602,(R Z7328 u108 108),Z4602,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7418,(R u65 Z20 65)⟩,⟨Z1119,(R (R Z5339 u93 93) u127 127),Z1119,Z1119⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨Z3341,Z6592,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R Z4833 u12 12),(R Z7708 u108 108),(R u71 Z318 71)⟩,⟨(R u92 Z1436 92),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2413,(R Z5839 u117 117),Z2413,Z2413⟩,⟨Z3642,(R Z6775 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z544,(R (R Z4951 u78 78) u127 127),Z544,Z544⟩,⟨Z1744,(R Z5533 u93 93),Z1744,Z1744⟩,⟨Z2623,(R Z6074 u99 99),Z2623,Z2623⟩,⟨(R (R Z3976 u12 12) u78 78),(R Z6894 u99 99),(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5041 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R (R Z5622 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),Z6370,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4376 u93 93),(R Z7153 u99 99),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4745 u12 12) u78 78),(R Z7475 u108 108),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5360 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨Z3424,(R Z6646 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z367 71),(R Z4850 u12 12),(R Z7783 u108 108),(R u71 Z367 71)⟩,⟨Z1554,Z5458,Z1554,Z1554⟩,⟨Z2454,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2454,Z2454⟩,⟨Z3710,Z6816,Z3710,Z3710⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4973 u78 78) u93 93),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1763,(R Z5557 u93 93),Z1763,Z1763⟩,⟨Z2669,Z6164,Z2669,Z2669⟩,⟨(R Z4030 u12 12),Z6950,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩,⟨⟨Z915,(R (R Z5231 u93 93) u117 117),Z915,Z915⟩,⟨Z1968,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1968,Z1968⟩,⟨(R u57 Z3021 57),(R Z6422 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4452,(R Z7223 u108 108),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4788 u12 12),(R Z7562 u108 108),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5387 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2250,(R (R Z5786 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3471,Z6706,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R Z4874 u12 12),(R Z7813 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5489,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z5974,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3760,Z6854,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z740 71),(R Z4993 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1826,Z1826⟩,⟨(R u54 Z2723 54),Z6252,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4114 u78 78),(R Z7020 u99 99),(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5281 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5672,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6476,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4548,Z7284,Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4812 u12 12) u127 127),(R Z7627 u108 108),(R u84 Z187 84)⟩,⟨(R u92 Z1375 92),(R (R Z5409 u56 56) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2332,(R Z5810 u127 127),Z2332,Z2332⟩,⟨Z3575,Z6743,Z3575,Z3575⟩⟩,⟨⟨Z490,(R (R (R Z4901 u12 12) u56 56) u120 120),(R Z7845 u108 108),Z490⟩,⟨(R u1 Z1672 1),(R Z5509 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,(R Z6016 u108 108),Z2564,Z2564⟩,⟨Z3859,Z6875,Z3859,Z3859⟩⟩,⟨⟨(R Z805 u78 78),(R Z5015 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6314,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4320,(R Z7075 u99 99),Z4320,Z4320⟩⟩,⟨⟨Z1076,Z5316,Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z6520 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4624,(R Z7346 u99 99),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4722 u56 56) u120 120),Z7456,(R u65 Z24 65)⟩,⟨(R Z1127 u118 118),Z5344,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5742 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,Z6600,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4837 u12 12) u127 127),(R Z7717 u99 99),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5432,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2429,(R (R Z5844 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3651,Z6787,Z3651,Z3651⟩⟩,⟨⟨(R u92 Z575 92),(R Z4956 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1751,(R (R Z5538 u93 93) u117 117),Z1751,Z1751⟩,⟨Z2637,Z6094,Z2637,Z2637⟩,⟨(R Z3990 u12 12),Z6898,(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5046 u78 78) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨(R u121 Z2960 121),(R Z6386 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4400 u93 93),(R Z7159 u108 108),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4749 u12 12) u78 78),(R Z7484 u108 108),(R u1 Z40 1)⟩,⟨Z1235,Z5367,Z1235,Z1235⟩,⟨Z2213,(R Z5767 u127 127),Z2213,Z2213⟩,⟨Z3430,(R Z6658 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z386,(R Z4857 u12 12),(R Z7791 u108 108),Z386⟩,⟨Z1560,Z5467,Z1560,Z1560⟩,⟨Z2472,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2472,Z2472⟩,⟨Z3725,(R Z6825 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4980 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6190,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨(R (R Z4046 u12 12) u127 127),Z6971,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨(R u84 Z945 84),Z5247,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1975 u118 118),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3031 57),Z6430,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4466 u127 127),(R Z7261 u108 108),(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨Z87,(R Z4792 u12 12),(R Z7584 u108 108),Z87⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨Z2259,(R (R Z5793 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3491,Z6714,Z3491,Z3491⟩⟩,⟨⟨Z459,(R Z4881 u12 12),(R Z7824 u99 99),Z459⟩,⟨(R u92 Z1638 92),(R Z5495 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2505 u108 108),Z5984,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3776,Z6858,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z748 71),(R Z5000 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,(R (R Z5586 u93 93) u127 127),Z1830,Z1830⟩,⟨Z2735,(R Z6266 u99 99),Z2735,Z2735⟩,⟨(R (R Z4244 u56 56) u120 120),Z7041,(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5294 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2061,Z5678,Z2061,Z2061⟩,⟨(R u92 Z3106 92),Z6492,(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨Z4560,Z7295,Z4560,Z4560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4816 u12 12) u93 93),Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2345,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2345,Z2345⟩,⟨Z3595,Z6749,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4935 u78 78),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1695 65),(R Z5513 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2579 54),Z6024,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3863,(R Z6880 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z809,(R Z5021 u78 78),Z809,Z809⟩,⟨(R Z1867 u99 99),Z5606,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2940 57),Z6330,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4334,Z7095,Z4334,Z4334⟩⟩,⟨⟨Z1082,(R Z5323 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5710,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6530,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4646 u127 127),Z7367,(R Z4646 u127 127),(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4736 u12 12) u78 78),(R Z7461 u99 99),(R u65 Z28 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5349 u56 56) u120 120),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R Z2185 u108 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,Z6622,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R Z4841 u12 12),(R Z7769 u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2438,Z2438⟩,⟨Z3666,Z6791,Z3666,Z3666⟩⟩,⟨⟨(R u92 Z584 92),(R (R Z4962 u78 78) u117 117),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1755,(R Z5542 u93 93),Z1755,Z1755⟩,⟨(R Z2660 u99 99),Z6118,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z4000 u12 12),Z6920,(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5052 u78 78) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u54 Z1940 54),(R (R Z5635 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4416 u93 93),(R Z7169 u108 108),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4775 u12 12),(R Z7505 u99 99),(R u1 Z44 1)⟩,⟨(R u121 Z1265 121),Z5374,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5771 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3446,(R Z6674 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z396 1),(R Z4861 u12 12),Z7796,(R u1 Z396 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5472 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2479 u64 64),Z5956,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3735,Z6834,Z3735,Z3735⟩⟩,⟨⟨Z657,(R Z4984 u78 78),Z657,Z657⟩,⟨Z1818,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1818,Z1818⟩,⟨(R u84 Z2702 84),Z6212,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R Z4064 u78 78),Z6983,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩,⟨⟨(R Z969 u87 87),Z5261,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2013 71),(R Z5659 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z6440,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4502 u56 56) u120 120),(R Z7268 u108 108),(R (R Z4502 u56 56) u120 120),(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4798 u12 12) u127 127),Z7604,Z141⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨(R Z2266 u12 12),(R (R Z5799 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3505,(R Z6724 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z470,(R (R Z4885 u12 12) u117 117),(R (R Z7829 u99 99) u108 108),Z470⟩,⟨Z1646,(R (R Z5500 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z5996,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3800,(R Z6864 u99 99),Z3800,Z3800⟩⟩,⟨⟨Z758,(R Z5006 u78 78),Z758,Z758⟩,⟨Z1834,Z5590,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6288,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4266,Z7054,Z4266,Z4266⟩⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z2074,(R Z5689 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3195 126),Z6504,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4586 u127 127),Z7308,(R Z4586 u127 127),(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4824 u12 12) u93 93),(R Z7663 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨(R u92 Z1427 92),(R Z5420 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3615,Z6758,Z3615,Z3615⟩⟩,⟨⟨Z523,(R Z4940 u78 78),Z523,Z523⟩,⟨Z1726,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1726,Z1726⟩,⟨Z2602,Z6038,Z2602,Z2602⟩,⟨Z3875,Z6885,Z3875,Z3875⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5028 u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6348,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4346,(R Z7114 u108 108),Z4346,Z4346⟩⟩,⟨⟨Z1103,(R Z5327 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6574 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨Z4666,(R (R Z7379 u99 99) u108 108),Z4666,Z4666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4692 u127 127),Z7406,(R u1 Z16 1)⟩,⟨Z1110,(R Z5333 u93 93),Z1110,Z1110⟩,⟨Z2131,Z5732,Z2131,Z2131⟩,⟨Z3327,(R Z6586 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z292,(R Z4830 u12 12),(R Z7698 u99 99),Z292⟩,⟨(R u92 Z1432 92),(R Z5425 u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2402,(R (R Z5835 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3632,Z6764,Z3632,Z3632⟩⟩,⟨⟨Z540,(R Z4946 u78 78),Z540,Z540⟩,⟨Z1740,(R Z5526 u93 93),Z1740,Z1740⟩,⟨Z2613,Z6066,Z2613,Z2613⟩,⟨Z3885,Z6890,Z3885,Z3885⟩⟩,⟨⟨(R u65 Z847 65),(R Z5036 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z5616 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z6360,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4370 u93 93),Z7142,(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4742 u12 12) u78 78),(R (R Z7470 u99 99) u108 108),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5355,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2194,Z5754,Z2194,Z2194⟩,⟨Z3413,(R (R Z6638 u99 99) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z364 71),(R Z4847 u12 12),(R Z7779 u99 99),(R u71 Z364 71)⟩,⟨(R u126 Z1544 126),(R Z5442 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2451 u127 127),(R (R Z5860 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3696,(R Z6811 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z609,(R (R Z4967 u78 78) u93 93),Z609,Z609⟩,⟨Z1760,(R Z5552 u93 93),Z1760,Z1760⟩,⟨(R Z2665 u99 99),Z6146,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4020 u12 12),Z6937,(R Z4020 u12 12),(R Z4020 u12 12)⟩⟩,⟨⟨Z907,Z5206,Z907,Z907⟩,⟨Z1961,(R Z5642 u127 127),Z1961,Z1961⟩,⟨Z3018,Z6416,Z3018,Z3018⟩,⟨Z4434,Z7199,Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4785 u12 12) u93 93),(R (R Z7548 u99 99) u108 108),(R u65 Z65 65)⟩,⟨(R Z1282 u93 93),Z5380,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2245,(R Z5778 u127 127),Z2245,Z2245⟩,⟨Z3458,(R Z6694 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z422 65),(R Z4869 u12 12),(R Z7808 u108 108),(R u65 Z422 65)⟩,⟨Z1614,Z5486,Z1614,Z1614⟩,⟨Z2490,Z5968,Z2490,Z2490⟩,⟨Z3756,Z6851,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z733 71),(R Z4989 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R (R Z5576 u93 93) u127 127),Z1823,Z1823⟩,⟨(R Z2713 u120 120),Z6242,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4092 u78 78),Z7008,(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5273 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2041,(R (R Z5669 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z3069 u127 127),Z6460,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4542 u56 56) u120 120),(R Z7277 u99 99),(R (R Z4542 u56 56) u120 120),(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4806 u12 12),(R Z7615 u99 99),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1367,(R (R Z5405 u56 56) u120 120),Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5807 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,Z6739,Z3570,Z3570⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4893 u12 12) u127 127),(R Z7839 u108 108),(R Z487 u78 78)⟩,⟨Z1659,(R (R Z5506 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6008,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3837,(R Z6870 u108 108),Z3837,Z3837⟩⟩,⟨⟨Z791,(R Z5012 u78 78),Z791,Z791⟩,⟨Z1844,Z5598,Z1844,Z1844⟩,⟨(R u23 Z2838 23),Z6300,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4310 u127 127),(R Z7064 u108 108),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2081 u120 120),Z5696,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),Z6514,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4610 u56 56) u120 120),Z7332,(R (R Z4610 u56 56) u120 120),(R (R Z4610 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7419 u108 108),(R u65 Z21 65)⟩,⟨(R Z1124 u118 118),Z5340,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5737 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,Z6594,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4834 u12 12) u117 117),(R Z7713 u99 99),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5429 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z5840 u56 56) u120 120),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3644,Z6777,Z3644,Z3644⟩⟩,⟨⟨Z545,(R (R Z4952 u78 78) u93 93),Z545,Z545⟩,⟨Z1746,(R Z5535 u93 93),Z1746,Z1746⟩,⟨Z2632,Z6078,Z2632,Z2632⟩,⟨(R Z3984 u12 12),Z6895,(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩,⟨⟨Z859,(R (R Z5043 u78 78) u117 117),Z859,Z859⟩,⟨(R Z1923 u117 117),(R Z5624 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),(R Z6374 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4380 u93 93),(R (R Z7154 u99 99) u108 108),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4746 u12 12) u78 78),Z7477,(R u1 Z37 1)⟩,⟨(R u84 Z1219 84),Z5361,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,(R Z5760 u127 127),Z2207,Z2207⟩,⟨Z3425,(R Z6650 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z368 71),(R Z4852 u12 12),Z7785,(R u71 Z368 71)⟩,⟨(R u23 Z1555 23),(R (R Z5461 u56 56) u120 120),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2459,(R (R Z5866 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3713,Z6817,Z3713,Z3713⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1764,(R (R Z5558 u93 93) u127 127),Z1764,Z1764⟩,⟨Z2674,Z6166,Z2674,Z2674⟩,⟨(R (R Z4036 u12 12) u117 117),(R Z6955 u108 108),(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩,⟨⟨Z917,(R (R (R Z5232 u56 56) u93 93) u120 120),Z917,Z917⟩,⟨(R Z1971 u118 118),(R Z5648 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3022 57),(R Z6424 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4456 u117 117),(R Z7241 u99 99),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4789 u12 12),(R Z7563 u108 108),(R u65 Z69 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2253,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2253,Z2253⟩,⟨Z3472,Z6708,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u12 12) u127 127),(R Z7814 u108 108),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5491 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z5976,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3762,Z6855,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z742 71),(R Z4995 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1827,Z1827⟩,⟨(R u54 Z2726 54),Z6258,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R Z4116 u78 78),(R Z7032 u108 108),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩,⟨⟨(R u84 Z1009 84),(R (R Z5282 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5673,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6484,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4550 u127 127),(R Z7287 u108 108),(R Z4550 u127 127),(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4813 u12 12) u93 93),(R Z7628 u108 108),Z189⟩,⟨Z1384,(R Z5411 u127 127),Z1384,Z1384⟩,⟨Z2336,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2336,Z2336⟩,⟨Z3589,(R Z6744 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R Z7849 u108 108),(R Z491 u78 78)⟩,⟨(R u1 Z1678 1),(R Z5510 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u54 Z2567 54),Z6018,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3860,Z6876,Z3860,Z3860⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6322 u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4322,(R Z7078 u108 108),Z4322,Z4322⟩⟩,⟨⟨Z1077,Z5317,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6524,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,⟨(R (R Z4640 u56 56) u120 120),(R Z7349 u108 108),(R (R Z4640 u56 56) u120 120),(R (R Z4640 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4724 u56 56) u120 120),(R Z7457 u108 108),(R u65 Z25 65)⟩,⟨(R Z1128 u118 118),Z5345,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,(R Z5743 u117 117),Z2171,Z2171⟩,⟨Z3357,(R Z6602 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),(R Z4838 u12 12),(R Z7723 u108 108),(R u71 Z326 71)⟩,⟨(R u92 Z1443 92),Z5433,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2431,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2431,Z2431⟩,⟨Z3656,Z6788,Z3656,Z3656⟩⟩,⟨⟨(R u92 Z578 92),(R Z4958 u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1752,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1752,Z1752⟩,⟨Z2646,Z6098,Z2646,Z2646⟩,⟨(R Z3992 u12 12),Z6899,(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u54 Z1930 54),(R Z5631 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7163 u108 108),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z7494 u99 99),(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),(R (R Z5370 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5768,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3441,Z6664,Z3441,Z3441⟩⟩,⟨⟨Z387,(R (R Z4858 u12 12) u127 127),(R Z7792 u108 108),Z387⟩,⟨(R u23 Z1562 23),(R Z5469 u117 117),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3729,Z6830,Z3729,Z3729⟩⟩,⟨⟨(R Z651 u93 93),(R Z4981 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1789 u3 3),(R Z5564 u93 93),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2695,Z6192,Z2695,Z2695⟩,⟨(R (R Z4048 u12 12) u127 127),Z6973,(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5254 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1976 u118 118),(R Z5652 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3032 57),Z6432,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4468 u127 127),Z7262,(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4793 u12 12),(R Z7598 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 Z1326 92),(R (R Z5394 u56 56) u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2263,Z5794,Z2263,Z2263⟩,⟨Z3495,Z6715,Z3495,Z3495⟩⟩,⟨⟨Z460,(R (R Z4882 u12 12) u127 127),(R Z7825 u99 99),Z460⟩,⟨Z1640,(R (R Z5496 u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2506 u108 108),Z5986,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3787,(R Z6859 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z749 71),(R Z5002 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z5587,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6270,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4248,Z7044,Z4248,Z4248⟩⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5295 u56 56) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2067,(R Z5679 u127 127),Z2067,Z2067⟩,⟨(R u92 Z3115 92),Z6498,(R u92 Z3115 92),(R u92 Z3115 92)⟩,⟨Z4562,Z7298,Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4819 u12 12) u93 93),Z7634,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1423 92),(R Z5417 u127 127),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2346,(R Z5816 u127 127),Z2346,Z2346⟩,⟨Z3596,Z6755,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z4937 u78 78),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1703 65),(R Z5515 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6026,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3864,Z6881,Z3864,Z3864⟩⟩,⟨⟨(R Z810 u78 78),(R Z5022 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5607 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),(R Z6334 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4338,(R Z7103 u108 108),Z4338,Z4338⟩⟩,⟨⟨(R u54 Z1083 54),(R (R Z5324 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2115 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6532,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z4648 u127 127),(R Z7370 u99 99),(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4737 u12 12) u78 78) u93 93),(R Z7464 u108 108),(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5350,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R Z2186 u108 108),(R (R Z5749 u117 117) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,Z6626,Z3375,Z3375⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4842 u12 12),(R Z7772 u108 108),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2440,(R Z5852 u127 127),Z2440,Z2440⟩,⟨Z3670,(R Z6802 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u92 Z586 92),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1756,(R Z5545 u93 93),Z1756,Z1756⟩,⟨Z2661,Z6120,Z2661,Z2661⟩,⟨(R Z4002 u12 12),Z6923,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4418 u93 93) u127 127),Z7176,(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4781 u12 12) u56 56) u120 120),Z7513,(R u1 Z45 1)⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5772,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3451,Z6678,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z398 1),(R Z4862 u12 12),(R Z7798 u99 99),(R u1 Z398 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5475,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5958,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3737,(R Z6835 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z663,(R Z4985 u78 78),Z663,Z663⟩,⟨Z1819,(R Z5570 u93 93),Z1819,Z1819⟩,⟨Z2706,Z6224,Z2706,Z2706⟩,⟨(R Z4072 u78 78),(R Z6985 u99 99),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5264 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2018 71),(R (R Z5660 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z6442,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4504 u56 56) u120 120),(R Z7273 u99 99),(R (R Z4504 u56 56) u120 120),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z4799 u12 12) u93 93),(R Z7605 u99 99),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1355,Z5398,Z1355,Z1355⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨Z3563,(R Z6727 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z476,(R (R (R Z4886 u12 12) u56 56) u120 120),(R Z7830 u99 99),Z476⟩,⟨(R u92 Z1649 92),(R Z5502 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 Z2535 121),Z5998,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,(R (R Z6865 u99 99) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z774,(R (R Z5008 u78 78) u117 117),Z774,Z774⟩,⟨Z1835,Z5591,Z1835,Z1835⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6290,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4278,Z7056,Z4278,Z4278⟩⟩,⟨⟨(R u23 Z1025 23),(R (R Z5304 u56 56) u120 120),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R Z2077 u120 120),Z5691,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6506 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4590,(R Z7313 u99 99),Z4590,Z4590⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z4825 u12 12) u93 93) u127 127),(R (R Z7669 u99 99) u108 108),(R (R Z269 u5 5) u8 8)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5421 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u126 Z2386 126),(R (R Z5825 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,Z6759,Z3616,Z3616⟩⟩,⟨⟨Z526,(R Z4941 u78 78),Z526,Z526⟩,⟨Z1734,(R Z5519 u93 93),Z1734,Z1734⟩,⟨(R Z2607 u118 118),Z6042,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3880,Z6886,Z3880,Z3880⟩⟩,⟨⟨(R u1 Z823 1),(R Z5029 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z6350,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4358 u56 56) u120 120),Z7119,(R (R Z4358 u56 56) u120 120),(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨Z1104,(R Z5328 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2123 121),(R (R Z5722 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z6576 u99 99),Z3317,Z3317⟩,⟨(R (R Z4682 u56 56) u120 120),(R Z7381 u99 99),(R (R Z4682 u56 56) u120 120),(R (R Z4682 u56 56) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26876 ok26876)
