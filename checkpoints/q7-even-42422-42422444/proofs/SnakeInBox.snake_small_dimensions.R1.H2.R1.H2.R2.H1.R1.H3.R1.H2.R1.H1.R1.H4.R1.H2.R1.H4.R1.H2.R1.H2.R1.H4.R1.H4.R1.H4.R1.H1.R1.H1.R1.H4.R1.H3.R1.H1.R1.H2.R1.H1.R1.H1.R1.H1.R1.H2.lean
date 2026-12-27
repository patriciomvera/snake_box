import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23045 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (node (lf 11678343330) (lf 1117018059967381604) (lf 11678343330) (lf 11678343330)) (node (lf 69825364451415) (lf 101164465651724) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 14161191059) (lf 9150548930943806783542) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 134700107169812) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805726941351) (lf 8560145024297365651492) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 88520954912905) (lf 131955086458956) (lf 88520954912905) (lf 88520954912905)) (node (lf 179226167271490) (lf 1130496976098770982) (lf 179226167271490) (lf 179226167271490)) (node (lf 1657386792662138960) (lf 8560199081786545356862) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8486313005409049673752)) (node (node (lf 55528894341157) (lf 8412679184486756958292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257522515988) (lf 16442327110) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1153058410315284712) (lf 8855247897879028072492))) (node (node (node (lf 2483134469) (lf 9150539922645040398388) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 1103469878763061256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332690018385) (lf 999880487445512212) (lf 53332690018385) (lf 53332690018385)) (lf 3391821)) (node (node (lf 10268876933) (lf 14630469690) (lf 10268876933) (lf 10268876933)) (node (lf 1116994424628740248) (lf 137998776336406) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15638257893) (lf 8560145025396877279270) (lf 15638257893) (lf 15638257893)) (lf 83571943882776)) (node (node (lf 119857371898002) (lf 131955757547606) (lf 119857371898002) (lf 119857371898002)) (node (lf 120410416455883) (lf 1103478677137915946) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1071967769371279434) (lf 679987) (lf 679987)) (lf 126454038577176)) (node (node (lf 125906229436549) (lf 8855473099850629562452) (lf 125906229436549) (lf 125906229436549)) (node (lf 52232641470487) (lf 134705744511056) (lf 52232641470487) (lf 52232641470487)) (lf 69826438225983) (lf 123156845821996))) (node (node (node (lf 1122313) (lf 1035926877456089140) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 137997836746760) (lf 16174686383) (lf 16174686383)) (node (lf 6913040483) (lf 855766397270605846) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 100615582834835) (lf 1117009263874179130) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819218590) (lf 1130493677161185312) (lf 12819218590) (lf 12819218590)) (node (lf 2040041) (lf 8781505956480817807402) (lf 2040041) (lf 2040041)) (lf 16107233392)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (node (lf 990904631520952460) (lf 138000521019440) (lf 990904631520952460) (lf 990904631520952460)) (lf 1728691) (lf 8265105198911463276568)) (node (node (lf 12416508069) (lf 8486529212276024311894) (lf 12416508069) (lf 12416508069)) (node (lf 66526963769431) (lf 828743704423596040) (lf 66526963769431) (lf 66526963769431)) (lf 3318163) (lf 963864886713696300))) (node (node (node (lf 106505) (lf 123157516910646) (lf 106505) (lf 106505)) (node (lf 3557072917) (lf 1130507969470382092) (lf 3557072917) (lf 3557072917)) (node (lf 9003074085041039229124) (lf 1071957877122252832) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391851)) (node (node (lf 48929945346069) (lf 1080990361923141690) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042086981) (lf 1130525562998865952) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574823) (lf 130854232637510) (lf 69826572574823) (lf 69826572574823)) (lf 123154363039840)) (node (node (lf 2617548835) (lf 8265105227498765598796) (lf 2617548835) (lf 2617548835)) (node (lf 6107619411) (lf 16443179088) (lf 6107619411) (lf 6107619411)) (lf 7986667575) (lf 8855464059666025971736)) (node (node (lf 15637880969) (lf 1035947769519194202) (lf 15637880969) (lf 15637880969)) (node (lf 9224371956933029675162) (lf 8781505937789120135176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395) (lf 94566456573996)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1080990361923174502) (lf 26941055131661) (lf 26941055131661)) (node (lf 123710025195679) (lf 1044912086343942156) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 8486529194683838267446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1103512760522489876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108013067185963174) (lf 855785095410728998) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539321)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15637979273) (lf 1130507971215212582) (lf 15637979273) (lf 15637979273)) (node (lf 132507192074417) (lf 999903577189843006) (lf 132507192074417) (lf 132507192074417)) (lf 7822239225953552613400)) (node (node (lf 15369281699) (lf 9150548947436481200212) (lf 15369281699) (lf 15369281699)) (node (lf 117112149942421) (lf 134705744511046) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410180968632) (lf 11543199788))) (node (node (node (lf 9463472261) (lf 8412679166894570913844) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 1103473177297993736) (lf 16040468655) (lf 16040468655)) (node (lf 1585320401457315920) (lf 720658409657204758) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 117108257235077) (lf 868410) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840811) (lf 1130494776270176282) (lf 3959840811) (lf 3959840811)) (node (lf 16712016103) (lf 8560199068592405823526) (lf 16712016103) (lf 16712016103)) (lf 83571944439832)) (node (node (lf 14832328853) (lf 125358956118106) (lf 14832328853) (lf 14832328853)) (node (lf 119860593524939) (lf 1130507971483648042) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007267) (lf 130849266401360) (lf 2007267) (lf 2007267)) (lf 10201579544)) (node (node (lf 161631833481250) (lf 1117009263874359380) (lf 161631833481250) (lf 161631833481250)) (node (lf 103367511432038939215151126) (lf 138003608223832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884026638398) (lf 131952938975276))) (node (node (node (lf 1155085) (lf 9150666023434607001652) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1130534357481406472) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 1044917583901933590) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 118209782161559) (lf 117656200593466) (lf 118209782161559) (lf 118209782161559)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 1071957878195994672) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963886877550231636)) (node (node (lf 14966579355) (lf 15301853284) (lf 14966579355) (lf 14966579355)) (node (lf 14966972619) (lf 134701986283568) (lf 14966972619) (lf 14966972619)) (lf 2007253) (lf 8855401009271242670104)) (node (node (lf 15637815463) (lf 1035945569153761366) (lf 15637815463) (lf 15637815463)) (node (lf 53332287332377) (lf 7010438362724686807048) (lf 53332287332377) (lf 53332287332377)) (lf 3514795) (lf 8412724198492798189612))) (node (node (node (lf 270345) (lf 131953610063926) (lf 270345) (lf 270345)) (node (lf 101716973625493) (lf 1130525561656688652) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003074085041038983332) (lf 1044923081460154400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3285391)) (node (node (lf 18143619751945) (lf 136347495776314) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369543875) (lf 1130494776941264932) (lf 15369543875) (lf 15369543875)) (node (lf 132507192058031) (lf 130854232637520) (lf 132507192058031) (lf 132507192058031)) (lf 7822194189957278826520)) (node (node (lf 6644097059) (lf 8855464088253328293964) (lf 6644097059) (lf 6644097059)) (node (lf 14698586323) (lf 134705745166440) (lf 14698586323) (lf 14698586323)) (lf 16577781975) (lf 8855473066865280729112)) (node (node (lf 1044936279761125512) (lf 1117012562812010586) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14832853197) (lf 74772696924168) (lf 14832853197) (lf 14832853197)) (lf 3195173) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 12080627764) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 1080990362862747750) (lf 3288703013) (lf 3288703013)) (node (lf 122610245099679) (lf 8191029990041315360788) (lf 122610245099679) (lf 122610245099679)) (lf 3195205)) (node (node (lf 46732801155093) (lf 8855473083357955145782) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 1130500273559961622) (lf 12416639157) (lf 12416639157)) (node (lf 62129454243941) (lf 101166210482214) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 828750302635278472) (lf 131955623329876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15570862216) (lf 134701315129382) (lf 15570862216) (lf 15570862216)) (node (lf 1153054011731837104) (lf 1044942872669519940) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026904284635545624)) (node (node (lf 11611185285) (lf 8855446078252865290324) (lf 11611185285) (lf 11611185285)) (node (lf 9003002017000365523092) (lf 134703731048522) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056413) (lf 94565114003500))) (node (node (node (lf 13221601413) (lf 9150566944242804670516) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 1130500272620437512) (lf 12819226791) (lf 12819226791)) (node (lf 141302345490593) (lf 747680007421476886) (lf 141302345490593) (lf 141302345490593)) (lf 3408215)) (node (node (lf 14295670933) (lf 1008918473160097850) (lf 14295670933) (lf 14295670933)) (node (lf 483381) (lf 1130507970409906202) (lf 483381) (lf 483381)) (node (lf 16175145189) (lf 1071947978161979430) (lf 16175145189) (lf 16175145189)) (lf 12214919222)) (node (node (lf 14832279693) (lf 136354072559706) (lf 14832279693) (lf 14832279693)) (node (lf 44535388921925) (lf 138000118448170) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 8781695136252470034526) (lf 2023651) (lf 2023651)) (lf 8265096191712208519192)) (node (node (lf 12282290339) (lf 1117009264277127252) (lf 12282290339) (lf 12282290339)) (node (lf 122060220809366) (lf 1103509466953613406) (lf 122060220809366) (lf 122060220809366)) (lf 17248952545) (lf 7896161321232462676012))) (node (node (node (lf 112161729912964) (lf 963870381587251254) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 1103472078054785036) (lf 12148170915) (lf 12148170915)) (node (lf 15504007331) (lf 1071939182068957206) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 6715326495144419672198) (lf 119855223881786) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6644359235) (lf 137999447277600) (lf 6644359235) (lf 6644359235)) (node (lf 16175177901) (lf 1044931877553242160) (lf 16175177901) (lf 16175177901)) (lf 981902375571374166)) (node (node (lf 8191210140627843104918) (lf 15436071014) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 62128917192781) (lf 1130531061630828592) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495) (lf 981868290106933272)) (node (node (lf 11879620745) (lf 1117010363385987158) (lf 11879620745) (lf 11879620745)) (node (lf 12691900407449987498008) (lf 7010483398720960593928) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244301) (lf 8855464070661142249516))) (node (node (node (lf 663585) (lf 8486421108292781178934) (lf 663585) (lf 663585)) (node (lf 1098979476296204436) (lf 1103472078591655956) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 61029942616103) (lf 828753601907441700) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 136347898544186) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15369609413) (lf 1130500274499485732) (lf 15369609413) (lf 15369609413)) (node (lf 131957436039342) (lf 1071978769453793374) (lf 131957436039342) (lf 131957436039342)) (lf 774702705905336344)) (node (node (lf 15235063971) (lf 9150621000632472748108) (lf 15235063971) (lf 15235063971)) (node (lf 14430134467) (lf 1130514569895690302) (lf 14430134467) (lf 14430134467)) (lf 2039929) (lf 1116976278525526040)) (node (node (lf 58827831877675) (lf 9150621011627589025888) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843421) (lf 666609716033650700) (lf 1843421) (lf 1843421)) (lf 3211559) (lf 8855256909476329340980)))) (node (node (node (node (lf 1597603) (lf 7896161325630509187124) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 1117024657439916144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008928926708908190) (lf 855785094202769428) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743)) (node (node (lf 117108257235091) (lf 1116992771602710582) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 137998776188950) (lf 12416622745) (lf 12416622745)) (node (lf 1621357445551800420) (lf 1071957877524906022) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473791)) (node (node (lf 155037179535378) (lf 123159664394326) (lf 155037179535378) (lf 155037179535378)) (node (lf 58829979623499) (lf 1103509463195516966) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 127550328864838) (lf 974931) (lf 974931)) (lf 117657945423896)) (node (node (lf 15369281669) (lf 8855464092651374805076) (lf 15369281669) (lf 15369281669)) (node (lf 48934106587159) (lf 16442392656) (lf 48934106587159) (lf 48934106587159)) (lf 2007277) (lf 112161729380396))) (node (node (node (lf 7231862348606289805445) (lf 8486529193584326639668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 134699301781512) (lf 7583703085) (lf 7583703085)) (node (lf 1153045214564941984) (lf 101165136740374) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391835)) (node (node (lf 47832447000599) (lf 1008922871206674490) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 137999044771866) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908965) (lf 855785095679164458) (lf 1908965) (lf 1908965)) (lf 14362402902)) (node (node (lf 120956615032972) (lf 15033253984) (lf 120956615032972) (lf 120956615032972)) (node (lf 112713566560397) (lf 1130534359763107882) (lf 112713566560397) (lf 112713566560397)) (lf 2056403) (lf 8855392002071987912728)) (node (node (lf 15503646887) (lf 8486511197877514797142) (lf 15503646887) (lf 15503646887)) (node (lf 1108007568553951382) (lf 5460866824533992112136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3252619) (lf 8043744281021662281772))) (node (node (node (lf 1433759) (lf 112162400469046) (lf 1433759) (lf 1433759)) (node (lf 819754100241744018) (lf 1103478675124649996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1603338648727339044) (lf 101165807747104) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359079)) (node (node (lf 7896026205551422750854) (lf 125351439925306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 137999447359520) (lf 14161633475) (lf 14161633475)) (node (lf 1080994217999302828) (lf 1044939579503476798) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035947770123173978)) (node (node (lf 15100813471) (lf 136355548954736) (lf 15100813471) (lf 15100813471)) (node (lf 5839167571) (lf 16443179078) (lf 5839167571) (lf 5839167571)) (lf 8523800663) (lf 9150593950447406153752)) (node (node (lf 15637717129) (lf 1117010363788755030) (lf 15637717129) (lf 15637717129)) (node (lf 1558297154224275530) (lf 855785093397463048) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079) (lf 9150620983040286703660))) (node (node (node (lf 1812111379) (lf 954863183674900534) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 134702523645972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029808136231) (lf 855785095276511268) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 101715094462613) (lf 123158993305676) (lf 101715094462613) (lf 101715094462613)) (node (lf 15369543813) (lf 1103509463061299236) (lf 15369543813) (lf 15369543813)) (node (lf 62129856913489) (lf 999903577189695550) (lf 62129856913489) (lf 62129856913489)) (lf 7822230218754297856024)) (node (node (lf 15235113123) (lf 9150666036628746534988) (lf 15235113123) (lf 15235113123)) (node (lf 48933972369477) (lf 1130531062570352702) (lf 48933972369477) (lf 48933972369477)) (lf 206716307046488) (lf 98967589650476)) (node (node (lf 1342130966965346338) (lf 8855473108646722584676) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (lf 3326247) (lf 1080962874132086836))))) (node (node (node (node (node (lf 286739) (lf 119858847760436) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 125352782151780) (lf 1417261) (lf 1417261)) (node (lf 1576312652513886294) (lf 101164465717260) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3391797)) (node (node (lf 10403111059) (lf 963870384271835190) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 134700107235348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108016365787996386) (lf 8781505953182282924068) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3449251)) (node (node (lf 101715631349909) (lf 13691240524) (lf 101715631349909) (lf 101715631349909)) (node (lf 179227241013314) (lf 1130500274633703462) (lf 179227241013314) (lf 179227241013314)) (node (lf 1657386792662138928) (lf 104459510874174) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8855247886883911794712)) (node (node (lf 10773132750418740527108) (lf 8486466160781729382484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12544182333624451366932) (lf 16844980294) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 9445854497302812360888) (lf 9150395803058917769260))) (node (node (node (lf 2483200005) (lf 954862085505450036) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 1130491476527284232) (lf 11879702699) (lf 11879702699)) (node (lf 53332690018337) (lf 999880487445659668) (lf 53332690018337) (lf 53332690018337)) (lf 3211601)) (node (node (lf 12147957909) (lf 15033172026) (lf 12147957909) (lf 12147957909)) (node (lf 4228341811) (lf 1130525562327777302) (lf 4228341811) (lf 4228341811)) (node (lf 136905372803303) (lf 8781505954281794551846) (lf 136905372803303) (lf 136905372803303)) (lf 10201653272)) (node (node (lf 10805797013) (lf 136353804124246) (lf 10805797013) (lf 10805797013)) (node (lf 120410282221763) (lf 1130500274902138922) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 8781695125257353756746) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 10201415704)) (node (node (lf 8412526040113556504708) (lf 9150621005030519259220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834326425623) (lf 138004279394384) (lf 47834326425623) (lf 47834326425623)) (lf 1720444884563640414) (lf 125355869110316))) (node (node (node (lf 145137145552900) (lf 8855473082258443518004) (lf 145137145552900) (lf 145137145552900)) (node (lf 16174686381) (lf 137997836812296) (lf 16174686381) (lf 16174686381)) (node (lf 7181475939) (lf 855766398478565398) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 118207768879251) (lf 116556688949306) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015575691422) (lf 1130494776672829472) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076801067) (lf 855785096081817648) (lf 61030076801067) (lf 61030076801067)) (lf 16644104312)) (node (node (lf 14966595743) (lf 15301689444) (lf 14966595743) (lf 14966595743)) (node (lf 1062970472097464460) (lf 1130514568956166192) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9224480056518695862450) (lf 8412679151501408124952)) (node (node (lf 11208532105) (lf 1026938369899003990) (lf 11208532105) (lf 11208532105)) (node (lf 53332287348761) (lf 666607517547266056) (lf 53332287348761) (lf 53332287348761)) (lf 3416479) (lf 8486484153190006341676))) (node (node (node (lf 270349) (lf 125356540198966) (lf 270349) (lf 270349)) (node (lf 1387137825643986964) (lf 137998105100300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003074085041039229092) (lf 855771895499833376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3441003)) (node (node (lf 18143619768329) (lf 1117019159478976570) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953940565910645915652) (lf 1103509462792863776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324327) (lf 111063023157322) (lf 69826438324327) (lf 69826438324327)) (lf 1117024658043895920)) (node (node (lf 2885984291) (lf 963882477557563468) (lf 2885984291) (lf 2885984291)) (node (lf 5839151171) (lf 16845832272) (lf 5839151171) (lf 5839151171)) (lf 16712130791) (lf 9150611964845915668504)) (node (node (lf 828759099600830600) (lf 1080983764853407834) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 9224362949183415074970) (lf 74772696842248) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163) (lf 9150666019036560490540)))) (node (node (node (node (lf 1335429) (lf 12080463924) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 1117019159479009382) (lf 3020251173) (lf 3020251173)) (node (lf 123710025162959) (lf 5903633724897170210836) (lf 123710025162959) (lf 123710025162959)) (lf 3522871)) (node (node (lf 1220629) (lf 1026920777712959542) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1130488178931875862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108016365787996326) (lf 882806693175001126) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3187075)) (node (node (lf 720660063086346376) (lf 125358553464916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1900740) (lf 134701315047462) (lf 1900740) (lf 1900740)) (node (lf 1153054011731837160) (lf 1044939574134636606) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 7896026202248525037592)) (node (node (lf 99517413499043) (lf 963886876946251860) (lf 99517413499043) (lf 99517413499043)) (node (lf 1098999269653364932) (lf 138004279394374) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056411) (lf 918828887084318764))) (node (node (node (lf 10000343173) (lf 9150548929844295155764) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 1130494775062216712) (lf 11745452199) (lf 11745452199)) (node (lf 1585320401457315872) (lf 828752501456273430) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473749)) (node (node (lf 117110136316053) (lf 16107044922) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959775259) (lf 1130496975293464602) (lf 3959775259) (lf 3959775259)) (node (lf 16712016103) (lf 8781559997477323096102) (lf 16712016103) (lf 16712016103)) (lf 963869285364187188)) (node (node (lf 14832328845) (lf 126458467762266) (lf 14832328845) (lf 14832328845)) (node (lf 119860459299010) (lf 1130511270018580522) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 1044957166320730192) (lf 2007251) (lf 2007251)) (lf 918817893981454360)) (node (node (lf 161635054706722) (lf 116556689129556) (lf 161635054706722) (lf 161635054706722)) (node (lf 103367511432038389123694614) (lf 134705744511064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884494345342271550) (lf 136350985551916))) (node (node (node (lf 1207006484530044932) (lf 1080962875072053300) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3959857203) (lf 1130485979237498892) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 999881586957221910) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 100615985488019) (lf 1008926169741606970) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033730115) (lf 138001058627616) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 855780692129726512) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008922873824018516)) (node (node (lf 12819095703) (lf 15435907174) (lf 12819095703) (lf 12819095703)) (node (lf 16040714443) (lf 138000521166896) (lf 16040714443) (lf 16040714443)) (lf 2007221) (lf 9150548914451132366872)) (node (node (lf 12416508041) (lf 8855473100950141190230) (lf 12416508041) (lf 12416508041)) (node (lf 66526426865689) (lf 675614716802023432) (lf 66526426865689) (lf 66526426865689)) (lf 3547567) (lf 8486511174787770613804))) (node (node (node (lf 401417) (lf 136351656640566) (lf 401417) (lf 401417)) (node (lf 1098979476296319140) (lf 1103509461450686476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892455) (lf 999887084515426336) (lf 1892455) (lf 1892455)) (lf 3375473)) (node (node (lf 48930482233365) (lf 8456585274) (lf 48930482233365) (lf 48930482233365)) (node (lf 117111747289283) (lf 1103475378200330276) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235982) (lf 122058139484248) (lf 131957436235982) (lf 131957436235982)) (lf 7895981166252251250712)) (node (node (lf 3422904355) (lf 9150611993433217990732) (lf 3422904355) (lf 3422904355)) (node (lf 14295916739) (lf 134706147819630) (lf 14295916739) (lf 14295916739)) (lf 16577781943) (lf 9150620972045170425880)) (node (node (lf 1044936280432230536) (lf 1026943867457142880) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1810651) (lf 999873890375893000) (lf 1810651) (lf 1810651)) (lf 3227941) (lf 7822239241346715402292)))) (node (node (node (node (lf 1597575) (lf 8486421107193269551156) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1117019159881777254) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008928926708973774) (lf 828750302298767380) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439)) (node (node (lf 10182981044251920580612) (lf 1035927978309894198) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 134702523662358) (lf 101717107974297) (lf 101717107974297)) (node (lf 66527500755045) (lf 101166210547750) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 828750302635262088) (lf 136353669906516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1900680) (lf 137999850012710) (lf 1900680) (lf 1900680)) (node (lf 1153054011731804336) (lf 1044946171204288582) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1116976278525132824)) (node (node (lf 15369347237) (lf 9150593983432754987092) (lf 15369347237) (lf 15369347237)) (node (lf 1098999269653250196) (lf 138002265931850) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2105589) (lf 1080958476085575724))) (node (node (node (lf 11074183301) (lf 981883683269722164) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 134702523547656) (lf 16040452263) (lf 16040452263)) (node (lf 140752589668572) (lf 828759098526138390) (lf 140752589668572) (lf 140752589668572)) (lf 3424599)) (node (node (lf 117110136283269) (lf 1035940071326974010) (lf 117110136283269) (lf 117110136283269)) (node (lf 483373) (lf 137999044624410) (lf 483373) (lf 483373)) (node (lf 16175145189) (lf 8560289140584953397286) (lf 16175145189) (lf 16175145189)) (lf 117656804573242)) (node (node (lf 87971266199692) (lf 14630764634) (lf 87971266199692) (lf 87971266199692)) (node (lf 44535388921869) (lf 1130525563669954602) (lf 44535388921869) (lf 44535388921869)) (lf 2023635) (lf 8412670144302153367576)) (node (node (lf 15503515811) (lf 8265123247394833252438) (lf 15503515811) (lf 15503515811)) (node (lf 1108007568553951382) (lf 1130534363252768862) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303889133792) (lf 8265096202707324796972))) (node (node (node (lf 1302663) (lf 981884780365168694) (lf 1302663) (lf 1302663)) (node (lf 12148170899) (lf 1130494775330652172) (lf 12148170899) (lf 12148170899)) (node (lf 1035953273856082082) (lf 828753601236353050) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424613)) (node (node (lf 7895918115861830975622) (lf 1026943867054456890) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 1103492970118201376) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 1071953475720118320) (lf 15906676941) (lf 15906676941)) (lf 1008923973335646294)) (node (node (lf 1318945) (lf 16107044970) (lf 1318945) (lf 1318945)) (node (lf 7583965261) (lf 1130534360165761072) (lf 7583965261) (lf 7583965261)) (lf 8121147479) (lf 8412724187497681911832)) (node (node (lf 15637815461) (lf 117656200757334) (lf 15637815461) (lf 15637815461)) (node (lf 1794139) (lf 720650712538939400) (lf 1794139) (lf 1794139)) (lf 3178773) (lf 9150611975841031946284))) (node (node (node (lf 663601) (lf 918834386655871030) (lf 663601) (lf 663601)) (node (lf 1499191) (lf 1103473178103300116) (lf 1499191) (lf 1499191)) (node (lf 57731273252903) (lf 7010510435711887654948) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 10330573011789929414664) (lf 116561923440716) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13758931077) (lf 134702523777060) (lf 13758931077) (lf 13758931077)) (node (lf 1080995317645164718) (lf 882809985267433534) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9150359763266782461976)) (node (node (lf 11476983971) (lf 1035940072937799756) (lf 11476983971) (lf 11476983971)) (node (lf 14430134419) (lf 138001460625470) (lf 14430134419) (lf 14430134419)) (lf 1693419988264484952) (lf 83571340296216)) (node (node (lf 58827831861283) (lf 9150666047623862812768) (lf 58827831861283) (lf 58827831861283)) (node (lf 14832804045) (lf 738667310608580620) (lf 14832804045) (lf 14832804045)) (lf 3227943) (lf 12080070708)))) (node (node (node (node (lf 873787397950718084) (lf 8265096207105371308084) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1062946280693907620) (lf 1130480481410842632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008928926440472734) (lf 101165002522644) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511)) (node (node (lf 12147925139) (lf 13690830906) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 1130514567211335702) (lf 16711622837) (lf 16711622837)) (node (lf 1621361844068098150) (lf 7231979452087373643814) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3506559)) (node (node (lf 155037179789339) (lf 125358687682646) (lf 155037179789339) (lf 155037179789339)) (node (lf 58829979607107) (lf 1130531060959739942) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 130849266401350) (lf 974899) (lf 974899)) (lf 119856968712216)) (node (node (lf 99517413499013) (lf 9150611997831264501844) (lf 99517413499013) (lf 99517413499013)) (node (lf 52232775721031) (lf 16845045840) (lf 52232775721031) (lf 52232775721031)) (lf 2007261) (lf 116559775957036))) (node (node (node (lf 1122439) (lf 8855464075059188760628) (lf 1122439) (lf 1122439)) (node (lf 167133284016172) (lf 137997836664840) (lf 167133284016172) (lf 167133284016172)) (node (lf 140752589668512) (lf 101165136805910) (lf 140752589668512) (lf 140752589668512)) (lf 3473755)) (node (node (lf 1252030384833749010) (lf 1035944469373550650) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 174826577150006) (lf 1130525562596212762) (lf 174826577150006) (lf 174826577150006)) (node (lf 16712081641) (lf 101166478983210) (lf 16712081641) (lf 16712081641)) (lf 15033491552)) (node (node (lf 120957017686156) (lf 131956428636256) (lf 120957017686156) (lf 120957017686156)) (node (lf 130305886871693) (lf 134702523875376) (lf 130305886871693) (lf 130305886871693)) (lf 2056371) (lf 9150539907251877609496)) (node (node (lf 127005875298467) (lf 8855446079352376918102) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287348821) (lf 630578720528236552) (lf 53332287348821) (lf 53332287348821)) (lf 3260675) (lf 8265105209906579554348))) (node (node (node (lf 1695903) (lf 116560447045686) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 1130500272888872972) (lf 1482805) (lf 1482805)) (node (lf 13134550210374361710628) (lf 101165807829024) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457383)) (node (node (lf 1253401) (lf 1080989262411497530) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 134700912541728) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1071961177267748926) (lf 1957999) (lf 1957999)) (lf 1117012563415990362)) (node (node (lf 15100813465) (lf 16107159664) (lf 15100813465) (lf 15100813465)) (node (lf 6107603027) (lf 16845832262) (lf 6107603027) (lf 6107603027)) (lf 8523800631) (lf 1008889887871205400)) (node (node (lf 12416589961) (lf 9150593986731289870426) (lf 12416589961) (lf 12416589961)) (node (lf 1558297154224275482) (lf 101164197216264) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463) (lf 1035922480751755308))) (node (node (node (lf 1812127763) (lf 9150539923744552026166) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 138001058529300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 108203214782563847118798918) (lf 101166076330020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3252619)) (node (node (lf 88520954929289) (lf 125358016593996) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 1130531060825522212) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913457) (lf 1044939574134489150) (lf 62129856913457) (lf 62129856913457)) (lf 7896017195049270280216)) (node (node (lf 8338730055520019054755) (lf 1080976069211586636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933972369429) (lf 1130534361105285182) (lf 48933972369429) (lf 48933972369429)) (lf 141303956300009) (lf 7822230229749414133804)) (node (node (lf 95669055742114) (lf 9150621013826612281444) (lf 95669055742114) (lf 95669055742114)) (node (lf 53332690034775) (lf 792710505600253964) (lf 53332690034775) (lf 53332690034775)) (lf 3195179) (lf 1116991671687921716))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123157382692916) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055131685) (lf 1080989263351119972) (lf 26941055131685) (lf 26941055131685)) (node (lf 123710025195735) (lf 855760900920426508) (lf 123710025195735) (lf 123710025195735)) (lf 3359031)) (node (node (lf 12013723795) (lf 8486484158687564480566) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1103509461987557396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076870068535266394278) (lf 1044925280483475492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785)) (node (node (lf 101715094446217) (lf 117661971955796) (lf 101715094446217) (lf 101715094446217)) (node (lf 179227241136199) (lf 134702523793446) (lf 179227241136199) (lf 179227241136199)) (node (lf 1657386792661942320) (lf 999903577189777470) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9150395792063801491480)) (node (node (lf 11611185315) (lf 963886875604074580) (lf 11611185315) (lf 11611185315)) (node (lf 1531270608053633044) (lf 16442392646) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153058410315284664) (lf 810742499382820908))) (node (node (node (lf 4630683653) (lf 8043744285419708792884) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 1103472077786349576) (lf 11879702695) (lf 11879702695)) (node (lf 53332689952801) (lf 828750302432985110) (lf 53332689952801) (lf 53332689952801)) (lf 3375445)) (node (node (lf 14295441557) (lf 15301640250) (lf 14295441557) (lf 14295441557)) (node (lf 4228341803) (lf 1130534358420930582) (lf 4228341803) (lf 4228341803)) (node (lf 16175145191) (lf 909818389160575014) (lf 16175145191) (lf 16175145191)) (lf 963853892201398296)) (node (node (lf 10805797005) (lf 14362329174) (lf 10805797005) (lf 10805797005)) (node (lf 981897982156300482) (lf 134702523826218) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023669) (lf 122052099637328) (lf 2023669) (lf 2023669)) (lf 131951596797976)) (node (node (lf 1368103) (lf 1035944470984310868) (lf 1368103) (lf 1368103)) (node (lf 52232641372183) (lf 138004682096720) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563640382) (lf 126455380754476))) (node (node (node (lf 1122437) (lf 9150620987438333214772) (lf 1122437) (lf 1122437)) (node (lf 131953275027628) (lf 1130525561388253192) (lf 131953275027628) (lf 131953275027628)) (node (lf 7181492323) (lf 8191210135125922136086) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 100615985504407) (lf 981902372551442490) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015575691422) (lf 1130496975696117792) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076604459) (lf 101166881570864) (lf 61030076604459) (lf 61030076604459)) (lf 1106046)) (node (node (lf 10671579287) (lf 131956697071716) (lf 10671579287) (lf 10671579287)) (node (lf 8707854107422429315212) (lf 134701986218032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053) (lf 8486466127796380549144)) (node (node (lf 12416589991) (lf 8855464093750886432854) (lf 12416589991) (lf 12416589991)) (node (lf 66526426882073) (lf 5903633718300100444168) (lf 66526426882073) (lf 66526426882073)) (lf 3449251) (lf 9150566939844758159404))) (node (node (node (lf 401421) (lf 126456051843126) (lf 401421) (lf 401421)) (node (lf 101716973740197) (lf 1130514566540247052) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003056068993060733092) (lf 855771896036704288) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457387)) (node (node (lf 48930482233367) (lf 126452293746746) (lf 48930482233367) (lf 48930482233367)) (node (lf 13758931139) (lf 1130531060557086752) (lf 13758931139) (lf 13758931139)) (node (lf 1648379043718709350) (lf 12348751952) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 136348502573176)) (node (node (lf 2886000675) (lf 9150548943038434689100) (lf 2886000675) (lf 2886000675)) (node (lf 5839151123) (lf 16443179096) (lf 5839151123) (lf 5839151123)) (lf 16712130775) (lf 1026904286380720152)) (node (node (lf 1044936280432230564) (lf 119855224012890) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15101305051) (lf 999873890375745544) (lf 15101305051) (lf 15101305051)) (lf 3244315) (lf 1080958477025542188)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 126452293779558) (lf 24741897609229) (lf 24741897609229)) (node (lf 123710025162911) (lf 828744804740546580) (lf 123710025162911) (lf 123710025162911)) (lf 3277119)) (node (node (lf 46730922074131) (lf 8855464076158700388406) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 1130491477466808342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108016365720846502) (lf 101166210400294) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847)) (node (node (lf 828750302635278484) (lf 126458065109076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1605768) (lf 137999849930790) (lf 1605768) (lf 1605768)) (node (lf 9445818464107210014896) (lf 1071961172301512766) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 9150404799263056248856)) (node (node (lf 125905692565667) (lf 8412724220483030745172) (lf 125905692565667) (lf 125905692565667)) (node (lf 1098999269653364884) (lf 134706147213382) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105595) (lf 963864884029112364))) (node (node (node (lf 13221568645) (lf 8486484157588052852788) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1130496974085505032) (lf 12819226795) (lf 12819226795)) (node (lf 1585320401457250336) (lf 738672808166719510) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490133)) (node (node (lf 12147925125) (lf 16643981370) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 1130500273828397082) (lf 34638576115755) (lf 34638576115755)) (node (lf 1908967) (lf 999890383050309670) (lf 1908967) (lf 1908967)) (lf 1116991672695062580)) (node (node (lf 10805747853) (lf 14630600794) (lf 10805747853) (lf 10805747853)) (node (lf 119860593516738) (lf 138000118366250) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007219) (lf 1044957166320730200) (lf 2007219) (lf 2007219)) (lf 9150503878454858579992)) (node (node (lf 161635054829607) (lf 9150666041026793046100) (lf 161635054829607) (lf 161635054829607)) (node (lf 122609976631447) (lf 134706147213400) (lf 122609976631447) (lf 122609976631447)) (lf 17249018097) (lf 11543756844))) (node (node (node (lf 11610988677) (lf 1116991672091082804) (lf 11610988677) (lf 11610988677)) (node (lf 3959873587) (lf 1130488178260787212) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 999881586957287446) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 118209782145171) (lf 1035947767908483130) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033746499) (lf 1130507970812559392) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 8781505959779352690736) (lf 16175177957) (lf 16175177957)) (lf 1117009264881107028)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 1130525564072607792) (lf 16040845519) (lf 16040845519)) (lf 2023543) (lf 963853891597418520)) (node (node (lf 15637733513) (lf 9150621006130030886998) (lf 15637733513) (lf 15637733513)) (node (lf 66526963769369) (lf 8191029983444245594120) (lf 66526963769369) (lf 66526963769369)) (lf 3383707) (lf 9150593961442522431532))) (node (node (node (lf 663561) (lf 12214845494) (lf 663561) (lf 663561)) (node (lf 1098979476296319124) (lf 1130534357749841932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57731273482311) (lf 1044923081460219936) (lf 57731273482311) (lf 57731273482311)) (lf 3408241)) (node (node (lf 48929945329673) (lf 1117024657037197370) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 1130496975964553252) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235950) (lf 127555697705048) (lf 131957436235950) (lf 131957436235950)) (lf 8043555118842196099096)) (node (node (lf 11476967587) (lf 1035940071595622476) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (lf 16577650871) (lf 1035911485635477528)) (node (node (lf 1044936280432214152) (lf 9150612004428334268512) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15101305045) (lf 6493920523659648335884) (lf 15101305045) (lf 15101305045)) (lf 3309861) (lf 7896026217641687826484)))) (node (node (node (node (lf 1335443) (lf 8855355988668131672116) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1117024657037197418) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265145767599913156766) (lf 720657310145576980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591)) (node (node (lf 10182981059645083369476) (lf 9150666024534118629430) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639129) (lf 138001058545686) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642343) (lf 999900283486847014) (lf 66528037642343) (lf 66528037642343)) (lf 3408255)) (node (node (lf 1269787) (lf 14228111444) (lf 1269787) (lf 1269787)) (node (lf 15570862216) (lf 134701315194918) (lf 15570862216) (lf 15570862216)) (node (lf 1153054011597586608) (lf 1071967769371164742) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 112160387203096)) (node (node (lf 12148056197) (lf 8486529211176512684116) (lf 12148056197) (lf 12148056197)) (node (lf 1761367) (lf 1130525565817438282) (lf 1761367) (lf 1761367)) (lf 2105581) (lf 1116987273641410604))) (node (node (node (lf 13221666949) (lf 8486511179185817124916) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 138001058430984) (lf 16040583343) (lf 16040583343)) (node (lf 123709958095008) (lf 792716003695263766) (lf 123709958095008) (lf 123709958095008)) (lf 3490135)) (node (node (lf 7822230218758660702340) (lf 112157300195386) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434221) (lf 1130514567479771162) (lf 434221) (lf 434221)) (node (lf 16712016101) (lf 8781650069469870669862) (lf 16712016101) (lf 16712016101)) (lf 9060728890)) (node (node (lf 120957017735316) (lf 125359358771296) (lf 120957017735316) (lf 120957017735316)) (node (lf 1495239061920104460) (lf 1103509463463952426) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603) (lf 8486457120597125791768)) (node (node (lf 12282355879) (lf 9150566962934502342742) (lf 12282355879) (lf 12282355879)) (node (lf 135254360342678) (lf 1103512766159634536) (lf 135254360342678) (lf 135254360342678)) (lf 3195139) (lf 9150539918246993887276))) (node (node (node (lf 1433735) (lf 1035927976698921014) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1103475376589717516) (lf 12282388643) (lf 12282388643)) (node (lf 57731139018789) (lf 828753601639006240) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 7896026202252887867526) (lf 123152416636986) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 1130514567882424352) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 104465953325118) (lf 15906676909) (lf 15906676909)) (lf 1117010364392734806)) (node (node (lf 6509830169) (lf 16643981418) (lf 6509830169) (lf 6509830169)) (node (lf 1513271053890756684) (lf 134702926594110) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 8121147447) (lf 8486511163792654336024)) (node (node (lf 12416491657) (lf 9150666042126304673878) (lf 12416491657) (lf 12416491657)) (node (lf 52232909905995) (lf 720650713075810312) (lf 52232909905995) (lf 52232909905995)) (lf 3195157) (lf 1035922479409578028))) (node (node (node (lf 1204243) (lf 918834387998048310) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1103478675661520916) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808365639) (lf 765702102512386084) (lf 61029808365639) (lf 61029808365639)) (lf 3391859)) (node (node (lf 88520954929301) (lf 117661435084876) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369674949) (lf 138001058660388) (lf 15369674949) (lf 15369674949)) (node (lf 131407076245678) (lf 8781532989073698357310) (lf 131407076245678) (lf 131407076245678)) (lf 774702707247513624)) (node (node (lf 15235080355) (lf 1080976068272013388) (lf 15235080355) (lf 15235080355)) (node (lf 14698569923) (lf 138001460691006) (lf 14698569923) (lf 14698569923)) (lf 206716307161192) (lf 9150666008041444212760)) (node (node (lf 1342104577746755618) (lf 1117015861346893920) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1810645) (lf 828753600296828940) (lf 1810645) (lf 1810645)) (lf 3260711) (lf 954862082686664756)))) (node (node (node (node (lf 1409359877) (lf 8486457135990288580660) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 1130485978969063432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1004422578034032798) (lf 101165002588180) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342663)) (node (node (lf 14295408787) (lf 14227767354) (lf 14295408787) (lf 14295408787)) (node (lf 136901614280857) (lf 137998776270870) (lf 136901614280857) (lf 136901614280857)) (node (lf 132506789404901) (lf 855775193363628070) (lf 132506789404901) (lf 132506789404901)) (lf 3539327)) (node (node (lf 14698143899) (lf 126458199326806) (lf 14698143899) (lf 14698143899)) (node (lf 1486237360156401730) (lf 1103512761730449446) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 811091) (lf 1044957166320730182) (lf 811091) (lf 811091)) (lf 123155503644696)) (node (node (lf 125906229502117) (lf 1026937271729553492) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232775720983) (lf 134705073340496) (lf 52232775720983) (lf 52232775720983)) (lf 1941725) (lf 117659287601196))) (node (node (node (lf 1237127) (lf 9150611980239078457396) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 1130514566271811592) (lf 11879702701) (lf 11879702701)) (node (lf 140752589652128) (lf 1044936278686892054) (lf 140752589652128) (lf 140752589652128)) (lf 3490139)) (node (node (lf 1252047977019793426) (lf 116555346772026) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819284142) (lf 1130531060154433562) (lf 12819284142) (lf 12819284142)) (node (lf 16712081641) (lf 855777393594843178) (lf 16712081641) (lf 16712081641)) (lf 15301927012)) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (node (lf 130305886822541) (lf 138001058758704) (lf 130305886822541) (lf 130305886822541)) (lf 1859795) (lf 954846692342661144)) (node (node (lf 8486322024707295297670) (lf 9150593984532266614870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526426882133) (lf 5534689829625983565832) (lf 66526426882133) (lf 66526426882133)) (lf 3285391) (lf 8486466138791496826924))) (node (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (node (lf 3557187621) (lf 134702523580428) (lf 3557187621) (lf 3557187621)) (node (lf 1603336999258325028) (lf 101165807894560) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342697)) (node (node (lf 18143619768341) (lf 1117018059967332410) (lf 18143619768341) (lf 18143619768341)) (node (lf 1017928978064244931) (lf 137999447425056) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129856929895) (lf 107764488273988) (lf 62129856929895) (lf 62129856929895)) (lf 119855828156506)) (node (node (lf 123156108132504) (lf 16644030584) (lf 123156108132504) (lf 123156108132504)) (node (lf 5704933443) (lf 134703731900490) (lf 5704933443) (lf 5704933443)) (lf 7986798679) (lf 8486529178191163850776)) (node (node (lf 15637881009) (lf 1035947768177016922) (lf 15637881009) (lf 15637881009)) (node (lf 122610245001371) (lf 101164197281800) (lf 122610245001371) (lf 122610245001371)) (lf 3326231) (lf 1080958476085968940))) (node (node (node (lf 10134659219) (lf 8043744286519220420662) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1103489670777962516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407277777063) (lf 855774093852000292) (lf 131407277777063) (lf 131407277777063)) (lf 3375481)) (node (node (lf 101715631349911) (lf 126457528238156) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377182341) (lf 1103512761596231716) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 1071961172301365310) (lf 62129856716849) (lf 62129856716849)) (lf 8264952076524132401176)) (node (node (lf 1351717) (lf 1117004866230616140) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 134703328460868) (lf 48933972254741) (lf 48933972254741)) (lf 141303956299961) (lf 8264952087519248678956)) (node (node (lf 11678351531) (lf 1035953267077333092) (lf 11678351531) (lf 11678351531)) (node (lf 69825498701915) (lf 792710506137124876) (lf 69825498701915) (lf 69825498701915)) (lf 3260715) (lf 112162266251316))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (node (lf 3288703019) (lf 1117018060370149476) (lf 3288703019) (lf 3288703019)) (node (lf 123710025195727) (lf 8781505939988143390732) (lf 123710025195727) (lf 123710025195727)) (lf 3408183)) (node (node (lf 14161207443) (lf 8412724203990356328502) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1130531059751780372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1071984270166999206) (lf 828759099599880230) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506553)) (node (node (lf 101715631349897) (lf 119860995244116) (lf 101715631349897) (lf 101715631349897)) (node (lf 1468229559387742274) (lf 138001058676774) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1657386792259289136) (lf 1071961172301447230) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 100065759117336)) (node (node (lf 12148056227) (lf 8855401042256591503444) (lf 12148056227) (lf 12148056227)) (node (lf 1531272257522401300) (lf 138003608223814) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1121531563521933496) (lf 100067101294636))) (node (node (node (lf 4630814725) (lf 8265105214304626065460) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 1130493675550572552) (lf 12819243183) (lf 12819243183)) (node (lf 53332287299617) (lf 7010483406417541988374) (lf 53332287299617) (lf 53332287299617)) (lf 3391829)) (node (node (lf 99516071190661) (lf 15435874362) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341787) (lf 1130491477735243802) (lf 4228341787) (lf 4228341787)) (node (lf 16175145191) (lf 999890383050162214) (lf 16175145191) (lf 16175145191)) (lf 1116976279532273688)) (node (node (lf 10403094669) (lf 123159932829786) (lf 10403094669) (lf 10403094669)) (node (lf 113263389532354) (lf 138001058709546) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056437) (lf 127550328864848) (lf 2056437) (lf 2056437)) (lf 136349643374616)) (node (node (lf 56628540137507) (lf 1080980466318524500) (lf 56628540137507) (lf 56628540137507)) (node (lf 103367511432038939215151174) (lf 134705073340504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884563509310) (lf 11543593004))) (node (node (node (lf 1253513) (lf 1035926878798266420) (lf 1253513) (lf 1253513)) (node (lf 1466419) (lf 1103509461182251016) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 82469278236694) (lf 7181459523) (lf 7181459523)) (lf 3408225)) (node (node (lf 118208171548823) (lf 1026938369496236090) (lf 118208171548823) (lf 118208171548823)) (node (lf 1597507) (lf 1130500274231050272) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 101166881636400) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1117004866834595916)) (node (node (lf 12819095707) (lf 136354743648356) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097415308) (lf 138000521101360) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007269) (lf 963853890255241240)) (node (node (lf 11879637129) (lf 9150611998930776129622) (lf 11879637129) (lf 11879637129)) (node (lf 66526963769429) (lf 828744803935240200) (lf 66526963769429) (lf 66526963769429)) (lf 3482023) (lf 981879285223211052))) (node (node (node (lf 663565) (lf 12214681654) (lf 663565) (lf 663565)) (node (lf 99517816152213) (lf 137998105182220) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003074083391570215076) (lf 8191210140623480274976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244399)) (node (node (lf 48929945346057) (lf 131948912394298) (lf 48929945346057) (lf 48929945346057)) (node (lf 14295802051) (lf 1130534359092019232) (lf 14295802051) (lf 14295802051)) (node (lf 132507192058063) (lf 122058139484240) (lf 132507192058063) (lf 132507192058063)) (lf 94568200896536)) (node (node (lf 3422871587) (lf 8486529206778466173004) (lf 3422871587) (lf 3422871587)) (node (lf 14430150867) (lf 138003608961118) (lf 14430150867) (lf 14430150867)) (lf 16712130743) (lf 1035911484293300248)) (node (node (lf 1044931881714614408) (lf 9150666044325327929434) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14832853205) (lf 909801897425715208) (lf 14832853205) (lf 14832853205)) (lf 3326235) (lf 1116987274044571692)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 9150666050922397696102) (lf 3020251149) (lf 3020251149)) (node (lf 122610245099727) (lf 675621313871790100) (lf 122610245099727) (lf 122610245099727)) (lf 3350935)) (node (node (lf 46730922074117) (lf 1035927976967716918) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 1130496975025029142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 909828290939273254) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 828746454143238280) (lf 14227947604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15570862216) (lf 1130514568285077542) (lf 15570862216) (lf 15570862216)) (node (lf 1085498367919587504) (lf 8781695118660283990078) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10201022488)) (node (node (lf 12148121765) (lf 8486511196778003169364) (lf 12148121765) (lf 12148121765)) (node (lf 1098995421161226388) (lf 138004682096710) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056429) (lf 981879282807029804))) (node (node (node (lf 10000375941) (lf 8855419039062914973748) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 1103478674856214536) (lf 16040452267) (lf 16040452267)) (node (lf 1585320401054597152) (lf 828753600967917590) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359063)) (node (node (lf 14295408773) (lf 1032250) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 138001058578458) (lf 34638576050203) (lf 34638576050203)) (node (lf 136905372803301) (lf 1044926379995103270) (lf 136905372803301) (lf 136905372803301)) (lf 98965107228724)) (node (node (lf 14832377997) (lf 131956025983066) (lf 14832377997) (lf 14832377997)) (node (lf 1679437) (lf 1130514568553513002) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1071984262045827160) (lf 2056439) (lf 2056439)) (lf 7896161310237346398232)) (node (node (lf 1324114369164140578) (lf 1080980467258097748) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 135254830145746) (lf 138004682096728) (lf 135254830145746) (lf 135254830145746)) (lf 17249018081) (lf 9150503889449974857772))) (node (node (node (lf 13758734477) (lf 12214288438) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 1130491476795719692) (lf 12282405043) (lf 12282405043)) (node (lf 15504007363) (lf 1044917583902081046) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 118209782210711) (lf 119853881704506) (lf 118209782210711) (lf 118209782210711)) (node (lf 5570617411) (lf 134700912394272) (lf 5570617411) (lf 5570617411)) (node (lf 16175177933) (lf 96762929479728) (lf 16175177933) (lf 16175177933)) (lf 116557293273172)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (node (lf 130856783569098) (lf 1103509463866605616) (lf 130856783569098) (lf 130856783569098)) (lf 8523817079) (lf 8265123213309972791320)) (node (node (lf 12416589989) (lf 1035945570495938646) (lf 12416589989) (lf 12416589989)) (node (lf 12691900407449987498068) (lf 828750301493461000) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3178761) (lf 8486529189186280128556))) (node (node (node (lf 401441) (lf 7896125297933001785398) (lf 401441) (lf 401441)) (node (lf 1098977826827436180) (lf 1130491477332590612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 61029942616135) (lf 8560289137286418513952) (lf 61029942616135) (lf 61029942616135)) (lf 3457393)) (node (node (lf 48930482233353) (lf 131949851967546) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295867589) (lf 1103478676735262756) (lf 14295867589) (lf 14295867589)) (node (lf 1080995317645164718) (lf 130854232637528) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 8264916047727113371672)) (node (node (lf 12013838499) (lf 8855473095452583051340) (lf 12013838499) (lf 12013838499)) (node (lf 14698602707) (lf 138001460543550) (lf 14698602707) (lf 14698602707)) (lf 1117028512710705334) (lf 1080947480969691160)) (node (node (lf 1400875) (lf 1026943868799320160) (lf 1400875) (lf 1400875)) (node (lf 15101305037) (lf 828743704692031500) (lf 15101305037) (lf 15101305037)) (lf 3162407) (lf 8486322028001467220020)))) (node (node (node (node (lf 1597587) (lf 918833288486420532) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 136347898544234) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008928926708973726) (lf 828753600833699860) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227975)) (node (node (lf 10268876947) (lf 1080963974583681078) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 1130507970141470742) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642341) (lf 1044936279760633894) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 155035032051730) (lf 119861129461846) (lf 155035032051730) (lf 155035032051730)) (node (lf 1663051) (lf 1130525563401519142) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 122052099637318) (lf 974947) (lf 974947)) (lf 116558433779736)) (node (node (lf 15369412773) (lf 1026937270387376212) (lf 15369412773) (lf 15369412773)) (node (lf 48934106587207) (lf 1130534361910591562) (lf 48934106587207) (lf 48934106587207)) (lf 2105565) (lf 94566456180780))) (node (node (node (lf 13221798021) (lf 9150593965840568942644) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1130507969201946632) (lf 1450033) (lf 1450033)) (node (lf 1153045214564941984) (lf 855785094336987158) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277145)) (node (node (lf 1237015) (lf 112158642372666) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 137999044706330) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 792726998811541546) (lf 16712016101) (lf 16712016101)) (lf 14228185172)) (node (node (lf 120957017735308) (lf 126458870415456) (lf 120957017735308) (lf 120957017735308)) (node (lf 1495239061920055308) (lf 1130531061228175402) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056419) (lf 954846691000483864)) (node (node (lf 15503581351) (lf 8412724221582542372950) (lf 15503581351) (lf 15503581351)) (node (lf 135254830145686) (lf 1130534363923857512) (lf 135254830145686) (lf 135254830145686)) (lf 3219847) (lf 954857687458938924))) (node (node (node (lf 1695879) (lf 100062672142390) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1130496974353940492) (lf 12282388627) (lf 12282388627)) (node (lf 1603338648727339076) (lf 855785095008075808) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533)) (node (node (lf 7896026205551489900678) (lf 1035953265466703930) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15235326147) (lf 134700912476192) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 104465953390654) (lf 15906480301) (lf 15906480301)) (lf 117656804900950)) (node (node (lf 10805829785) (lf 1032298) (lf 10805829785) (lf 10805829785)) (node (lf 1728595) (lf 138001461477438) (lf 1728595) (lf 1728595)) (lf 8523800679) (lf 8855446045267516456984)) (node (node (lf 15637880997) (lf 1080981566769725526) (lf 15637880997) (lf 15637880997)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (lf 3277077) (lf 8855473077860397006892))) (node (node (node (lf 1543675923) (lf 7896161326730020814902) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 1130500273425743892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 61029808365607) (lf 792723700276658212) (lf 61029808365607) (lf 61029808365607)) (lf 3424627)) (node (node (lf 84122774184073) (lf 119860458373196) (lf 84122774184073) (lf 84122774184073)) (node (lf 14295801989) (lf 1130514568150859812) (lf 14295801989) (lf 14295801989)) (node (lf 1974385) (lf 104459510792254) (lf 1974385) (lf 1974385)) (lf 98966247473176)) (node (node (lf 12013887651) (lf 112158642618444) (lf 12013887651) (lf 12013887651)) (node (lf 14698569875) (lf 1130525565012131902) (lf 14698569875) (lf 14698569875)) (lf 206716307161176) (lf 1116976278928293912)) (node (node (lf 1342130966025822242) (lf 1035953265735155812) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1810637) (lf 765688908372852748) (lf 1810637) (lf 1810637)) (lf 3309863) (lf 1035926877187293236)))) (node (node (node (node (lf 2483101701) (lf 8855392017465150701620) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 1130488177992351752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843297) (lf 855765298966937620) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 117110136283283) (lf 14362001466) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 134700241453078) (lf 16711622809) (lf 16711622809)) (node (lf 15638257893) (lf 855775194571587622) (lf 15638257893) (lf 15638257893)) (lf 810731504870522904)) (node (node (lf 14698111123) (lf 14362165334) (lf 14698111123) (lf 14698111123)) (node (lf 113813212455107) (lf 1130534359494672422) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 1071978764487606342) (lf 811059) (lf 811059)) (lf 125354526933016)) (node (node (lf 125905692565637) (lf 1035944469642133588) (lf 125905692565637) (lf 125905692565637)) (node (lf 48934106488855) (lf 138003608223824) (lf 48934106488855) (lf 48934106488855)) (lf 1153058959936815324) (lf 119858310889516))) (node (node (node (lf 1368199) (lf 1026919679543509044) (lf 1368199) (lf 1368199)) (node (lf 132503030849709) (lf 134699301863432) (lf 132503030849709) (lf 132503030849709)) (node (lf 1859683) (lf 1071957876451164182) (lf 1859683) (lf 1859683)) (lf 3211615)) (node (node (lf 1252047979033059346) (lf 1080980466318344250) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12819284126) (lf 1130534358689366042) (lf 12819284126) (lf 12819284126)) (node (lf 1974505) (lf 8560145027595900534826) (lf 1974505) (lf 1974505)) (lf 15436144742)) (node (node (lf 10805829783) (lf 15033417824) (lf 10805829783) (lf 10805829783)) (node (lf 1062970472097464516) (lf 1130507971886301232) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1859763) (lf 8043744270026546003992)) (node (node (lf 11879637157) (lf 1008923972731666518) (lf 11879637157) (lf 11879637157)) (node (lf 48934106603545) (lf 5903624711100845686792) (lf 48934106603545) (lf 48934106603545)) (lf 3293443) (lf 9150548925446248644652))) (node (node (node (lf 113261375897734) (lf 119858981978166) (lf 113261375897734) (lf 113261375897734)) (node (lf 29140480991253) (lf 138001058463756) (lf 29140480991253) (lf 29140480991253)) (node (lf 1603338648727093284) (lf 1044936279357980704) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 13745439023113) (lf 126450951569466) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1103503965234642976) (lf 1613893) (lf 1613893)) (node (lf 69826572574827) (lf 12348751942) (lf 69826572574827) (lf 69826572574827)) (lf 1117015861950873696)) (node (node (lf 1335331) (lf 8043744298613848326220) (lf 1335331) (lf 1335331)) (node (lf 5704933395) (lf 138002266783818) (lf 5704933395) (lf 5704933395)) (lf 7986798647) (lf 1026904285038542872)) (node (node (lf 15637815433) (lf 8855473103149164445786) (lf 15637815433) (lf 15637815433)) (node (lf 9224371956933029675210) (lf 855758701897170952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408153) (lf 1116987273641803820))) (node (node (node (lf 10403094675) (lf 8486466144289054965814) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 134700107087892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 131407143526567) (lf 855774095059959844) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 101715094462601) (lf 13691076684) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172895966150788) (lf 1130534359360454692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454063665) (lf 909831584239665214) (lf 62129454063665) (lf 62129454063665)) (lf 8412526029114077249560)) (node (node (lf 55528894275619) (lf 8265105231896812109908) (lf 55528894275619) (lf 55528894275619)) (node (lf 1531272257522516036) (lf 138002265882694) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 141303956185273) (lf 8486313016404165951532)) (node (node (lf 11544125602) (lf 1080989262411546724) (lf 11544125602) (lf 11544125602)) (node (lf 69825498701911) (lf 855785093665898508) (lf 69825498701911) (lf 69825498701911)) (lf 3178801) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p23045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0358a2303c214342428ae509f611c44ef8a090632013c4b74d9f846216f46c94ae984622c1c1408231057e367c58084c50b1e36840eb821b15d208143d34da18b1e163429b852f0a1a121458d84fb1a89367e11687b900de2b0a6cecb0f08f22dfa2dec2bf046216f46cc4d9b84620afc6ccc073162516f62de828108f20afc0398b829b2f34f43274d9588b236262918d890c9d36460fb85f11b1f1a342fd4d8b9b2e28226c2c03100a12e6e47284df11bd2d6e2c88029005604e25a5c7d50faf1f6c26f87d68fc334fc15f47af82960b022e0c5f70c82186a2dec23102960afc2c580730b7a1ebc5898b830fc217dc2e0861b06060c14166839517260d2420e47af829600f45988b13170608b4162805f04e60d240d68b930bee0b342e0861b060516f603987af173e16f45988b13045a06ac5a0c15f04011ebe5a087af16cd2d062de87e10f5e2c1a3f0c165035516f603985f70b82186c2de87af16b516f6182839b17350afe1188281160616f40a582bf164605943f08b4d1b1e06ac2fb85c10c362d04182839b16951f860a587e10c3617042fb8d908fc336141a48b41168611e416683028b7b362c1188b031522365415f8b2302ca36645188069158e04943f08aad035201ec2fa85bd0bb202ec06f812d14ed366611882811b2a0afc59e8b03164605942c7858d0a6e14bc0f081d50a1a12145a8821b08e206ac2f985b90cce2d1c27c87d709ca365e0f888e09b2b05045638071168d364e29d852f05160af2183c3a5060d36460d58d8f88f22d026c6c22d0401362e5a3806714b536162c5841d072a2d0423c83048fbb1f5c3ee84e30fc935164ad895309c6253269fc07300d62902118c2310582050469f8ac700d228c40e58b3c9a7f0504037807315b12bfe27e8b62855305cc100428185020aa215fc22d05810aa61548b530f8a2b9c0348a490f2e052c15e853b0a5e076c14542a9857e0aa42c78237043608b403787b915cd1f8613982bc85030a0415e42bf8fc20aa410b8b53057e07545b645ef8d1617ba3f0ca6d05521f1c3e2806315cd1f1e2c7821d044208b40b682008c271a2c30947c582821e5e11382c085532db415487b915ce1e5c5a981db00d229223dcc14105811e5e0378ae68cb3051c32c45c380fa0342154c7df16720aa41138b53040a170c57f4785835217562ec86690be9170e0ea82bf80d62922155c68d0ba90aa615e82bf0b160aa43e382ab058208c415e87df167214ec29782b7154a0a2c2e18297052a15643e286ed0b4a34fc69d42ab8b1614e4297814f02962ecc5528b8f07720e943dc42a9857a0afc3ef8b39055636141608231057a1f843cb82a90f4614ec2978aa50516170c14b8291052a0d843f387850dea154c69d824b1a8a19f46c4c6930ce5361629c852f029e052c5d98aa5171e0ee41d287c0855736146c4858b154a0aac5d982c100ba08b420e8b39072a170e6c5807500f6170a155caa51b12162c20082ab07ae2afc09087df00ea2ce46c5c2bd058209cc11880bf163e176c0b281a90b8217da155c40107f236242c585390a5e2e5c3ef83b916721e341558abf0242005c196805d058136262c8858d0a7214bc0a7814b02822ecc20083fd077210e43dd4d878d2a19863478660975f162c33747df845a07f23d7c28305791e560b281a885530aa415e466f810604822e3c5c70cdd173669f857285530adc2e682a88b87196455f42a98b162ebc3d784b5093e1ed43ef87e70f8a1e543ec835b0aae11142d286950b86198433a84c90552148a3d7c58f0b1a162c29b852f0a4e11842c082f105d21f7c3e287af06560c645cb45cd857e17325d7c5910a72149c17a838a8cb3162c09045cd85022c7c5d785390a6e14bc15b8aa50b9a2edc24283b50cb20e7c5c746598f7a11cc5c745cd954a2ebc29c852f091e350c3f0849f0fb611142a885750cfa173432c847b073e0ed43e04d438a9e350a140c28116d9361615e82bf85062db215ec2bf00b20af26c1c23509ea016c160460b8a920bbc1f9838a8b97172c3054d818a9216126bfc545095216026bec3811af718b42bb85c98b921a1a6bacd750d2135e6064828a9aef153c2d346038d1e180a6b9c54b1ae535d62e6867d0aed35ce127826c9ae3017420d4d6f8a8a16b425e8582894715142d684a29adb153c2bb416f82de006a6b5c55b0b4d18163498604897712ec2854d698a920d9c1fa80a50719359e02383129acb02e413d46778cee148a314c6830c51128e25185809ac7151425d85808b8b1714304827a9ac31894317c6930c5d357e2b083c301720ea20fdc22b03f519ae2d185010d221a4c33546498d021a0c324496b8a8e11842ce838a92d30d641bf496792ce25a4248849712e125a64bc849312dd259e4b58969092a259a2c4c5af0b1117fe2f7868b0bfd357630c8d5b8cd217626acc057003505be0b781710a85355e1a4832c9847142c28a822918430d3402f4c11984630441cf8c209aab158c2c34d538a8a16221dbc22909e50ec61db85330761354651e83d71489105e2a5819708d1104e20b805b0825353e1fb859e9a9b08bc0fe4d4b8aea11646a4c67f0ca31a3c3284d4787de167a6a2c4430a45350e2ba8d418b4a34fe33e8d3d8d261a4269dc553078a15da69cc5550aed34de1b5836d003534d60b9822b037934ce1fd836107b1) (q (ReplayFast.packedGroup 6 0x2b142978537091a2cb45808479054e23926d2cb970a6e14bc2468d9d11c9368e219815c958b2a84562822900da01ac5a34ac582a2162c521834b065a004c02f4aa38696017a521c3d714852a860368b9e948701b45c948c9845e08020a8caa100da2adc0a8806d170517d626288a8860f2ecc1d28aa482a30c1c29c8da3028614bc09f83b9028201b40a8822b16622a745b982af174a17d45cf43078a72368c0a1852f027e0ee40a0806d02a208ac1838b311192162c5b98b9f055e0e9446248c99b46016c0a88da5028601b403080410b162e7c53383d717260ca419c830e8fbf2a8c1eb8a9a83f30aa43ef8abe800713140fc8003022d17d61d285a11191176e02c815f02ca2b122eccb8308f22c4a0a8c151027e368a0a8c151060f01b454e41518a7614bc05b80691b5a0c1c15b828f00d609d42ed82b7016e2a842fa81510bb22d34521884e8beb17d42edcaa100da2ada2eccdaf10da0ff40ac8860860f2a842ec8ab100d236b405b80591b6e36d42ed830716f62ebc0358d9e975f016c02c84f109ea14dc2978da6860f2d5c5508ab1175e02dc02c858b00d6367c6dc81ab0bee190430d830700c22dc453083d703fa24b42628b289b7311c40ee8b788bb301640348aa10f7217645534ac584022b126dbc143029e2b32183c05b0b160cb45b782c7060d19d634786750a45176e5d781a90bee19042ed807b01ce2dd22eccdad00d201643dc82bd04e602dc02085d89b6b2ddc3dc8ae0948701641578b3303fa018453445f584ea02dc02081430bb3290c03d85d90cd217d45a04db39576050c5534dad80d22b0c0a18b1700b202dc3dc8b090a7614bc1478aa11552016c2c58dad1602080400c832d161e36c61eb8daf8b16217c49982b9114136b60348ac302862c5c02c80b70f722c245508aa90b1614bc29c82af115e228420083b9113d36ae21e8412975f01640af8165175d293e527812714dd368e034806d15b12a866d18aa1027a01046d5806908ee07145634dab80d22b2a6d2c05b00b211f427a4da3827a2b946d2813d0082368c0348477158d2d0602c879503522d045624da39b4604f402c806900c2293c09381fd14de2b1406f80770f2a175405d4da989ea13c46d3c50909111836334860c9b47368c09e8ae51b4b01a45464da3827a051c13a80691599367e59f82751521366e11484f49b332afc1578b388c3b183c30e41fd842a07f26c9c2290a152a860348061158604945294a439542290a03dc07b017536461b083fb07b5362e0a387969afb163c6a8c221043e088c1004af7856222a2115c1730456080256ec6410b7d2a865508a8d01de2872550c0e701ca288a521caa115ba038c52147c786b60f2c6be45c98b9218b2324c64908551dbe2a785748c731a3c31c46818d061a02378c7c50f8d18d631a864d0d35189e347862685532cac378876f15ee0aa459f8d511aef01bc5664d5185522cfc092806514c12ebe1008b2885532b9457d853b0a5e163c1478289036a0aa40e0821b0f4d2d2e27e88e6966f05946c8879495f735444544af78de22ab65568073156d2af66a888568edf1bc43f08afb155a0b040a0806f154d1bc65958b370fc22bdc5958b37057a2cac59b87c5154e1f84293853b0a6e14bc2c782c102962a2c5a5828b1b46073c0ed81dd052e287c55e846301c61d7c37887710486125c3b74b4b8f8a2a9c0e38069143d2cde4548b3715621e9c6a8823d048614ec2978baf03720a1c0ee8b4b15792ebe2768da5157d2cde454853b0a5e2b9459b81c5051e2ebc6a8c8670572255a5d7cb3703ba2de45a5c5370a4e073c2c781dd08c6071429787a71286090c4a984910912252a59bcae50a7614bc14488a910ce255c15c8b5696570acc4544afb8fc22bde0a382c095db15641ff85a695d3124c6a54ae5828a2eba3f0c235044e07da348c6930d2235da3efcaab098a2ad23eecd51143d1ebe2c6858f069a145427845f38f5e0a2a2dbc5370a5e16da2dec34d083116e603f86588b6f13d427884a709110afe0358065143507de11882bf1b3216f41188d93057e07dc0ea8d3e89cb13f427d8ba2847311c423c8b8a83ef07dc11c82bf04620a042c7858d0a6e14bc272850d090a16dc57b8afb0b7213ec238821b15da362c5a545b78a6e149c2c7846303ce16dc2dc821b0be613ec26e8b37040a2d2a2f9c7dd040a084c5968a57166e11e401489f900a2115419c8b2a8b73162c2dc45b78b1e36742db8b4b15ca086a2dbc203040a1f7c59744e583c21f820fbcd9b046214bc29b8281057e08e415e82730a7616f414584e5091a05943ca85f10b6e17ec0fb82050be607840eb806b144d17ce2c7858d0a1a3692272c5f309ca2cbc572c22d0f72199e0378ad489cb0a0429b852f091a13941168b01165a11e44a544e58b1614e429782c100b6053c19683b9003208042728b008be7162c54d8a8f0b7308b410082c10032016c19644e5965a2ccc23c83a5139111de037806b144508e65748ae502ca0a042628d9f057e163c2c682bd04e60a5c3ca85f10be616dc2dc85fb0cce07dc102823912aa255c4a984e50a9e1434259847708e2352c4a14da59296351427089569b470a5415e4ae5857e2b943ef8da180e62cc2572cd9f057e163c572821b03aa01ac5164ae58f8e367c5748281057e08c42c7858d0b1614dc297822d0f72) (ReplayFast.packedGroup 6 0x287c5548ab7149a178c199828f15160ee413a83a510dd17d608b8623069a163c2c881fd0686088c10081ef0006162c29785390bea28dc5b88b7314c22ddc5b785e306660f5c54b83b9074a257a311c2230402004402f45f5822e088c10081fd1b5217642f185f50c2f2e4c0338a648beb36a4297853b051e07f46d88b9f00ce29a22f1c015002214ec297853903b60a1c1d780d88bb3000c520806714350d566d783d70fbe09d458b41178006045c08dc5e3146d045e297811b0a6e12341aa81f90a76045c14782af0bb22c3c54d8b971b3a09d442a45d986aa046c0fc853b0a5e045c14782af0bca185c2978537091a08c42fa8b1e846309d454c8aa50462176230bc52f0a6e123442b8855098a2c7c5c7847303be2eda2f2c003145628745988a4886ab046c0fc853b0a5e045c1478b2916022a3c13a81f78a6e14bc596848d03ee0d3e1538854823714ec2978117051e046c5588aab15522a2c13a852f0a7236a455983b915760e9415288508237045c08d853b0a5e0a3c6d4834f06aa178e0ed8b5686ab14e42978da907720abc6d787df06aa2c3c5bf8b9504ea0e9442843558a7214bc1dc87df07ae2c5c5c3827510a20e7c5d4434f8a7614bc14780030b1628ac50e8a370fba214a08dc53b0a5e0a3c5948b2f16022a3c13a8a8f0b1614bc29c8da9165a0ee459983a507ae21f208bcb39023607e41a7863f007a1644293853b0a6e14bc2c6858f0a72123436c80fb11a20e540ae841f16b607440ed81df08c60c2c143850b01a2005c03a807d071a0bfc1978117055e2dc4584828114862dca08bc9dd022e17942f1867b0d1a185c3118db706aa2e2c27c8b8e8db318fc2c8858b0b1a232c5b88b6f0db20f5c4668b76919714bc29b848d007a0abc4658b0f16fe2e5c23c8b9b158b090402f48cb8b22162c2c688cb119b10f420c48cb855e232c26288eb0b422b12465c52f0a6e12345c78bb307ae077c465434f82362ce4466863f11a203ec1a7840b02b9290e5bc8239098a13e450448cd95aa046c59c8acd055e23344eeca4317052336157852f0a6e123446684c511be01c4561847915a123360388ae69197162c1578ba3119a2c7c2398bb68c7f000c29b852f145628dc51e8a49055e131424685d91475046e01e822900be2774001852f0a720d3408d863f143d046e1a689dd000614bc29c88cb023618fc52248cb800614bc29c8a3d0c7f0ebc468411b93ba2ce41eb811b0d1a185431f88cb01f623441ca8403083e0572570c48909d9234607d803d0a7614bc06b81db050d232e1eb834d000616442c5858d146e28ec15782cd11a22b8421988ca95c30ffc180411b869a16442c6811b01f6368a08dc5e307ae000c08d8a3693bb277455b8071154d27765508b39069a2b3456a8db915c201c44ee4ad5972601c456a4db9855e16342c884390a5e14e41eb83af11892b365b980711599288e0018a2300e2290259cc003145a076c5934ad9943e076c5574a6d87ae2d9a2ebc6690bad233e1a6847c846308c4552450996862c8c2628b528463131454741f7967211e45804003800601a4030806d15b2299c0928ab682a3184c2e7400380d201ac0018151158e07dc11a87b882a308c4001c151000601ac030806d0a12162c29b852f168e2dcc5d28a6d055e2e8c46788d1173e13142718b93119a0d246dc848c8a1301b4030806b00062d1c5b98a6d055e14240e28b628a132e0c114858b0a6e14bc5898509119a12240ee8b629b7b0a541434853855e09d44294dbb895a12224f0c5a108f227826dccdbb17252e8e2c582af0b4223424eec34d173d23162c588d111960ffc46246d985022c242c585370a5e11e424686d913ba23344f0805f09be088c4ef8b29047e07c43e1450988d611cc27685091745187e30a868d0c3d046e157811a94a72c040fe8a529b6f0c0418282c7059a369c6ce8b9694c329840fe8b2880070544001806b00da2dcc3cb8b4688fb16342c7847c9b4f162c1964b9b9736238245bc5910b1e01241998343116a22dc27188b2800701b40018b82966309d4020c4c510ad000e030806d14ce01ac5a38a6d055e0544020858b000608b4598832906720c32116c03f1b71000e116834900052cc65508a4397262e942628a4294db299c0fe8b308bf72ce40fe8a6c800701b4030806b045a0d346db8b93168e299c16681fd16620abc2628a4300061a3430a8da70605000e2f185fb0005290e29b852f14862c4a6ddc58b065a004c6dcc22500bd000e157800288fb08cc27884f508fa14526dbc34d174936b616683009b530d34550c5370a5e08a46d4422d845a2a82477c58d0b1e13f428888ef09c6239a5bdc46f11bd2b1658b8bb30a6e14bc5c38a43891a176623c88de83fb088c0fe423182a21e5a116cac5045a17645bd806900da2dcc521823096f70abc035806d174a16845a38b7b00da2e0c0358b471b4f11bc0e48ba296f714dc29788e50392120a2ecc5d900d201ac0368b73168e290e3e28ad88bb32b142978537091a08b41578a430b42239403685d8948701b45d2422d9486369c6d6822d044601ac59f428185022dea6d3c06d1661290e6d68a43045608940358b229487290c2c58dad00ba0cb400c8da703fe162c521832d05a60ca42c8858f1b6b013c1a34da7958a369c59c4dad80d601840368b31168e07f45334da78b42))) (q (ReplayFast.packedGroup 6 0xf8e2c583e287bf162c1ef40d1807a034206bc03d01ad036601e80d881ab00f406a40d3807a034a230c54708c111a62a3846888cb151c23244678a8e119a1c9c54907250e3e2a4838e871715241c543918a920e42136c54b04d909c62a5827084d7152c13543558a8a160a1a7c5450b0d0c6e2a2858480830c5c02042bf8ac6128a157c03f1a69000e0018a3c8553000c51842a7800628da11cc13f007a03d42e1423189ae086a0fec5650b0101ee13a807a822f050c20e404180220af400882270a7614bc02085f280c71a2c2f0404180221f140ed8a228023045c00881250082018c0328a5e80c7018c0208b3c822f01040318b3d00de2b2a020c063002201045a18117024a08c208bc01100c60d3c020cae50a4e14ec2978239039607840ea828f0082041c091826f0a4e14bc2c68581054101061538ae50a7614bc1478115055236bc18d82af057e01045638ac3158209d42ed8b410bee19042df8065149e01dc08b404195ca010409381fc857f0abc2c5812100ea01fc15f8ac3158229bc13a8161004606a40028add0bed0afe2c5812100fe2b940fec06f160629dc5788d9f02c21e140fe42af95ca2a340378a908473000c5188477024a000c15f8a3083fb01dc06e80ba80c7000c03181c5038e28d208dc01705fd045e011800480c7004457280030a7614bc14781fd0236049408a82a915ca08e403181168473076c11c4117822a0aa42c8858f0686185c08b8dae80c7018c54a42399b5e000c2c8858f145628f450e827506320d0c42c41fd8006046c008811515ca14ec297828f0552288c0ed82af03fa16442c7834304710abe51181db03a20044572853b0a5e0a3c5af85370a7605ec6d7803b15ca045415485910b1e0c6c18c8b27152a018c42c8343067e049c0148b0702ca1e542fb86410b7e0b9400d8075000a0abc537802315810abe0388b62847336bc5af8319152a018c42c411786322162031c275160d0046001801100c6287c0e58aae80c700440018063002208ac2c6858f06aa13941578117039a072c0e1821b16be08e428a85b70a1216342c785150a5e14dc2418b6d16c623bc5cd450996a214245a98b4709f2239a2dbc2330f5d08e6157858b167a2d9c1eb878f040a2bd208bc4e5055e0d54008822b000608e42db8117038228d208bc0031462162c2c78a270436045a2dbc003119e1f7211cc003146228f42c6858f1492144411c44e5802208ac0018a2d03962c9a1aac011038e000c0e28a3480c728dc0e58b56808301bc0318a5a802300440208aac802301040088b3f00e62dca183c22f09e90a9e6bb8b3e80230044020858d0b1e144429d852f060e0a9c1aa828715fe22ac4ad82b910d10d560208011060e0a9c2c6858f0a2214dc2978d3f03c212142728d44854f0a9c59e430796a601cc5d242a78b1a163c28880030a6e14bc5188b0303c212145a88471054e2e6a11cc003145a290415784c5169507e632181190c1e179a08bc2050f1d00460208003022e08bc0fc801106aa28f40f08b5e83f3045c11783068023010408b822f0402004402f834d06aa08e469f81e114da07e211cc003146208e45a643558a6e14bc2c6858f0a2a2b821a7c66716850c1e02d85b684730f5c0f081f8822f010408b8b4300e62e4a118c06514c9045e02081170b1e08c41a68239069e086c18381d500e62d8a1a7c0290b2214dc297858d0b1e014419f83090a2a122427543078b1e086c0ea8b3c8473162c2c8858f043a0d0c11c82af060e2d1c53382090f221e3c18c878a860f019c0398a5a84732c8c0328a56846308c4157830704722e7a183c5910a5e163429c83d7075e10cc462423980e62d32118cda1164507e629d852f050e36ba08bc003148201cc51840418a7614bc29c811700822ac45548baf03f22afc0fe8a4d00c636cc55383f90b4204fc1478a8b15720ecc13a839d110507de199896680830104001811a808314bc08b805b154214dc246853b00822c3c5cb8d9d0462016c5508b970b2204fc0a68b950b4236941578355165d010608b805b154214bc2c8853b069e0a3c11c81430bb20d542978537091a0c1c02081df03ee2c345808b1b055e13145bd45d98a5e14dc24680030b22292458f8aa5171e077c13a8bb708e621546cc835583fa04da11cc53b0a5e0d3c147811700b62a842fa81df04710d3e297811700b62a8429d814d0bea076c1438a6d1b5d08c61478a9b04ea21920fbc27504620abc547404183ee0abc0204307800628b415785e4822f045c0018ad8822f045c0f7830714c2019c5b943078bc6045c29d85370a5e1234311828f060e2c3c54d8b971b3a09d41a743078b1e16440fe83430bb214bc29b848d03de0c1c1aa85fb03b62c1a2fdc58f0b220d0c13a8a9d14962a6419988b708f20ae44b9435583fa07bc1aa863f14a617ec58943558b160d54442463f88f22e0c53185fb866621cc271887486ab223c18c8870860f2e9403385fa84730d542978537091a162c11c8b1f161a2c5c58d83d708de221211cc5390a5e0ee42c5863f110a21f411c8307171d18fe1eb8bb304720d3a311c52f022e088c1008015002207f42c8853b0bb2076c14380d101ee04e22fac52f0a6e1234001858b1456292451d87dd13c229122f1c117044608040fe80030b2214ec297858f0a720d0c311834d0bea2aec5598ab1156a) (q (ReplayFast.packedGroup 6 0xf401d80dd178d2b2e01e8ac700762f3a563cac701c603a46064ac79826037c6124ac3958632cc653846f19692b0e5618d1d08e2347a561c47308f234c2306c5a70c1a1a6a350c2b10d412b061d48d6106fd2afe1ac8a2b1ac2357a515c09114552aee0b081aa8a270ce4192c2d30649143e1b882db0a8503d607a80d2881f143c2ca851287d30fa4190840e957319fc3288456956f15442b94ab586ce2ace2b685428a3f147c1314ab18886115a557c2931ae50f661fe83d90a3a14642638d870b450f661fe847507b12ab62a785729557167409b8135005e0142548c44915212aa62b683ae954f137c331c4430cc6131a552c253013e09ba1ecc3fd07b11766221864f0bb2131a550c4dd088a131a54ec4d7009e087254dc2e905f2006a08dc00902352a660c78218952f063c1384a959866321c13a8cc29523127c2304a8f808e0442236c2b908d9148e2918a8d8bca0dfa545c4cd0b3d29de18c8d3294df0fdc1a14a6d808e29a6256831094cf15a41da4a6587da1e42531c2b91a852986221845894bf14fc1374a5b86320f6252bc5611ac9294e1ac83bf0701293e18c84ca949b167409b45c58b8a1a5a344c27b0b961a2218dc565063517ee2fd86969497164c2c6817782ee05e42a140a7814e09c2524c21500a129162ab85a49487050c02f46918d2219f2520c49708be28f66a48574947700f41d8466787e20d9c3334a3788861172518c6730991286e28185c70d09146e2208445111509fe2d7863a84ef09dc28d827e8c77159431d466b806602d231dc4c10945024e01280928bef050402f45e7889e15ac2a1457b828a020c06c44758bce1a6c31d85e309be131c28b85a288db07c426f8cc0874f0fdc027813a853b14d423a829d14620ac440883a7056214d414e85670aca158c2a68533101220043f4880507e20ae412685af02b610dc1c683f90ffe35ac1ac880b0d2a111433a43a78ace11d429a829d14620ac415988110aca158c2a685250a5e0af440488010fd21de41ff82b9049a2bb434a86970d36189c31c85f70bd2286c1d3859f09a2135c26a880d0ffa19ac40343a78aca20042b188090a9a14cc2bd838d0ffe0d641dd8675074e11b46854a1b87ea0fdc1f587ff0ffa286c40142c5844e0b1251ac34d076d28c629a8475053a22bc3f9829f14620ad43c48567109e09242b2889f0ac6229c2a685250a5e14cc1ff8a370b461a5434b869b0c4e18e42fb85e9146a28ec2cf857b071a22741ac83bb0cea0e9c2368cec9477134426b84d51156226c452866b892219aa51bc4e3115128d61fa83f707d6227444d88a114370d641dd837f1a660cc4214429d853a09b223ac5650a9a022c50d8a35115e11d444f88ab014a138444e89e1146328c445149e194560ffc3128d3d0b4511d64f08a350fe616b451a88af1436022c2b385650a9a149429782b50f12213c44f80a509a2092444e859f06b20fac1f888a111460fec51583bb0c4a34f431785870b4611d41d3466b89c219aa51ac9e1146919ae1a8866a946b0ac404585670aca1fa44088801057202943ff8629100a28c62d783f102b610f24f0c53513c128b6220845894570d641dd8380944f11042c3462986b218a250fc4411b29286e2b185351436278450f4a2387fe2bb421585e90d35287e15888088c530eec57683810c521a5a50ec3f1086d286e2b188a693c30a744eec0a304d925ae0c7826a92cf028c14c826c92bf0fd41c648ef87da0e2a473c54f0f8d23461b783e0919f137c2d248cd871614f423048cb86d2182a462c369071522de1a684f28cc7115c2f9c5f30cc52216027822090fb128c298846290eb0f9c1b4838c90e3189c32884570a3a0dfa437c3590c4e0dfa42bc19d04dd21562b683b890a70bd41c9485188661f7e0a18c228fbb16c42cf47af808e044a3cac5b108791e461b3838c8f1f0bec233478b85ea25aa3c2c3f507151b6602383148d2719fc2bb468f815e0e42346c44d0896006a345c3c706fe0b7c1a34683847e017a33dc15900bd19e6058826e8cef02941c646738d02198a19ac351066919c634085768cd3110c265466781620e32332c06d00c201ac5fd443b87e204ea207c40f06de0f7a1a2c4d7068910d621d85970869197e13a80ba8cbb0dbc1f2840507bd196e08980d08cab04fc0ae465386ce0e2a326c24f04d5192e0a680d08c870d9c305464185920c022eac07d01b106be2ea81ae8c7f356c002463d8136061c00d409386fa024a31bc14f0c2118ce2a58545054118b611a84f28c470b241814621829601f406841a38882352a042c015010a09b40d1461785ae0b542a14611846a0b0a307c5ad1aa518362f484288c13034c146c56d050d0a161428535051917f60d685c18b820c0a15dc5fd0c1a0aea0fec54503f917ee34186768bef1a0c31945f58d0618222f9c6830ca517b634786208bd719ec2f545e98c9a192a2f3c64d0c791796326862c8bc719c433245e18ce2196a2edc6710ca9161e34985868bb31a4c32f45c38c1e19722dfc60f0c8516ee32085ec8b6f19a431b45858d1a16122dac68d0c21162634685e88a4719e429145878ce6148a002c5bb000916162da80048b07158c6bf45818aca3602293c5ad1ac514262a2858889cb15146aa44638a8e118a137c54b04dd06f601f81bc894715142c0438d8a920e321f0c58b07c1) (ReplayFast.packedGroup 6 0xeec6d14e57811639560be826e8be7159429342118886140c10382110be6392a729c29b1595394614f8aca9c9f39244064e4d8ab2156c3f6473f87fa0ffc39f491787fa245a34cc6991c97110c2644e49856a1ea2723c0f901fa04d2722c2ef1bfd002e0058015016937166e288069c8714540e8830e805f04d409b802f016915762ae83590a4535066a085769c830c5c5504e3f810e035271ec4b91c6d38ee045826e9b831a546e04e3986920ca271bc19708c938d626f8e089c670aac30a41a1815a06841374dc18ab20ffc6e04e31806204e26afc36107f6357a717c297069d38b618c8aa09c57137c2ad85a29c530d241934e03822a380a713c1b30911389614a8d789c4715ac2444da9899a36a26bdc5551af60dfa710c0510271387e0cc8468946328c42ba4e1d8aa211145848ab69b6b36d43ff4d2d8ab61692636cd2718da10946964abf87fe2afa449c54f0aaa15444494e1b888a137426448278912120c0db84f087ab0f5459446fd9c361bf41e288269c370f341e086fa9a0b0fd41c94c678de60f0c3df4c6398c634142138c6698c7108c2108c629c33319468184251a11385e43488671542219270ac5550aa62172709c15d0269384626f8afe9c1f0d9c3c24e0d86320f625a6c4b5169937fe1fa8dfe922f0ffc48b4e0b86ae0e2a704ca1b0edd381e27084950a012f962698be49c0b12ac1aa44e589561392701c15302693806169832a877303441dc4dff814a0e4a653c3ed194d37f60e384869bf715ac22885429bf310041fe89bc9bef0ad43d24df589b6121c0e3840e8c9319242bb4df39a9215ca6f8c44d0312118a6f7c34b081d361e2718db71b0e29126f6c40f090e071c1894deb947a2ac2546cdb71b0e378232bca8d0cad37a61ad83591369379e1058b409b8337042d14de58b620fc42194de3891e359a6f0c4e30aae168a349c2490cea1a4a6efc2e110e1377615a87a09bb720446ecc2b50f59375e2928529090537561f784329b6336c432b4dd387fe168a574c4410aa22ba26e8c2490abe161a6c9cd930a29366e6cd85149b9f15ac1454dcd86de2aa26e5c4491b9315ac6d94dc78f560ad44074dc5856a1e8a6e1c5ad0ace12f414b83549b83136c2854da58aa2369224ec49d1b5236fe24381bf081d36e61de83c7136d36de22284e3098d17ae2f581829b6b0ad43cd4db3837212226cfc2431b3d36c62f283869b5f154c492445385b6114a6d4c449093a118a6d2c4930ae9368e17089689b4315a42414d9f8326086a6cecaf7101536662b4848c9b2b016c1614d818a9e19c26bbc017001a02d26bac35b009e35961e3868b0af1358e3ff82b11139358615888a29aab0ac44564d458562228269fc24904c534d62a787c69a63056c21a4d1f86e2006a3e3c0910f8d3476121822099870bc41964cb585be0cb2659c15700bd329e2d884328d170fdc33f86270d1530ce2b483ae965311142a88b289827179432b417982f205b42314c0d892a2fee5e086818d021a5a55bc495156d2fae29e8531075d2f961788a908a4314841c04bcf869613c25e6c67f0ae92f1e33f85789783155c27085a297672ecc4d34bb78ac6120a5d9c4e1133d2ebe26f84e313412ea626f84e310852e961b9854297470dcc0668854887316c421c4b9f9af60e1a2eac5d502212e6e02c815c972f13744d24b958bca1a1c5564b938942118a34cc5e30d321692340c6810edd2e3e1308d4a971713845224b87827a017a5c1c4b308c507ee23981fa96ff064c23445f38be611625bdc54f1a952de633f857296ef12b42434b73808e042a5b8c3c10e5d2b7e25f84ec95b72b6c210842715bd2dbe11784f095b72b6c2128ba696db0f1c1e487048cb7053432d463d832a18f2042c07d01091b4e24986d293c315644f043d989be0f6255ac54915692bd611385f68f7316c428a44ed899e145223bc14909d90cb61fb8af481eb04fc07a4013892228b2001c0550076004c2c58057065a000c00887b908ed2d9e2d7831a955f028c5574b6383b607842074b5f897e0c3a5adc34d045e017a5abc35108512d4e2a98d7b16a302445294b4d871614cc2514b4b8a7e12222eac0d70baa044a5a3c34d029e10625a1c2b10ded235e24b849511ad2d061708a36967f0fb41c64b3d8aba154c2ac8a12842f085c1224b3993460b844b84b3386d20f82598c5430c2e1736228801a83f7153c2e685a282e705cc0fd44ed86920f7420c404187e216c402044eb89d601742764b2f8b1217c255cc3bf07860f144c946d38aa2110455c85748d971b4c36583c10d911b4e1e383bd0da52cb6220849316532c242ba4b2788f206aa591c52b0a4a0ee21bfc35b06fd2c7e6ba85a2963717c40d5441587a610520b2c1650b092c5e2b6828e96270fd43c84b0f8a7a0e42586c03f0bbb15a424445bf880616fc2ee469182c206a2154c5530aed05a6348876e808313442cf400380760aa402b803f0076004c6d380410005059e0b481670b0d2c262c3867c960711242314b018a7a14c41da448b8a96353a243c48b0a62121a57fc54f0b452bd626b8db4863b0b3418e4af18bd210aa563c05301b605745634ae7899a1182572c44108ad2b1e01e803b158d2b8626a859e95bb02441c34ad980762b56260831295a30adc1474acd807a00ec5f58bcd073e2f92565c4c1069d2b1e5638acb1782)))) (q (q (ReplayFast.packedGroup 6 0x15c029841b007a00ec03d86d5053e1a947788bc280f71aec01f803d00760ffc2ac8ad9159a345c6568c4d182200741d180df00ee1a9c08581530cbe1b3443a86db0856191c32286391a7a059c6998d9115da0b3431f807a8cbf0e8c2ac83ff0856191c32286271a7a059c4b48aed059218fc32f4649800e00f401d86490216054c34f829f0dc91a7e36b86bb00760f04154867f0d0e189c2f4842b0da221d477e86ce8c931b5c35d8053007a00ec35483c302ba2f0a003c0070d5e0ac435a400780ae014c20d86bb001e001c32480b50d720ffc5668ad90d9633ac081806918d5192635c869f0da2015c029841b0c92015c029841b159a2b6435d803d014a1a9c1e18c4d01c605746354649959a01a435d83c10ab2192234fc6bb00ae014c20d836907ce0f843598ad90d562b3435086ad078200f4626867702463c0c34f46a1959a2b641b483e707c21aec01e86a11e0219dc0918c4d0d4e3c0e0718c6a8d432b341e0836907ce0f8433b803d189a048c63580e30d411ace35d83ff0d571aac15886b29e031aec36583c30cee1a9a77fcad90d853bf677a89688b8305842e046dd807e00f46568275189907ee23c81fa8da31aec36e83ff07fa1b4277dc6a907fe1a92371c03b06a20c4c25f86e29df30f1c3244ef78a7e14c41454ef585be0c32779c2470b0d3bc6029815c961f392c0be81ef04351b7e26a8b0f08cd1b2e1ca86cb0d9a0eec36f4293852609b276fc4a71dbd0d1602783448cef0fd433b4e6b895a39aa3c7c4d30f1d23461f288d0823f0fac08f4eab89aa3aaa462c3e7118903d603e80f48b8311e42e08b269ddf08245ff4eed88c237c454d4eeb84a609b2774c17d08bd3b9e1148a429b37366c2854ee5983a2f7406f8c3a9dc7016402d84f09dc303345804edf848213a42074289850a06fc231853f0a620a22240c4810a853afe0a782c085db0bf41764eab889a0634231417982f208026d3c4e904011bc63788010996f04f40904c77806a02d24edcdf91d7e276a63acd5900352cf61b882dc939f2cf44e74c67843e088411f820091a310144684c2998ce1f325fec0a510e92e962b48ba4970713345c14bf78b1630a25f9cbf3196e2ff41068c7697e72fcc102821317ed2fce5f9820918e930a67648ab2982b028c0ae411f823e3aaa559c36f1565303e0a280d282db05b40ff49b5828a020c06849658e260ac438245b9936a25944e84003800604dc09d865900fe16e401a801105a6006a5e1cc29182a2f0c0718c0e817b01dc05e4c2997aa2f2c0748c2897ab037406f8bd48cb3006400a858b0242196402d8da700213b7614582871db7052c0694ecf9d9e1f9a450c3fd1141182630482849ab30fac1bb811f1ab23b6671483e29ab30fac1ef83e1064e047c6ac4ed7823a0f82344c54f0d1235b2457c2b3115d3b562b58ec90a853b4e45781f112ad196e32d81089da30da41ef40878516021c2a14ecf942e07c44784ecd88c614fc225844d04de3b2e04d801a9d8f0944129801a85db0bb47634ec984aa3b22088c14d02213b2612b801a9b07360c0084d418a9e350258fc54f163d3b1e05888e89d8b0fd41b483e3024e21d2761c8ad057221aa760ccd5084e315a75fc3ff13693af645782b1102123a6552826f04a2006a471c8e909c6238a75dcce90b423352370c0b104e11b7637086dd07f61b5a750cea51d413ae62b6837304ae150a5a3c3f51a6e006c04e838c8fbb0fc43ee4b17968e1064209814d162d35e62b68d7894df013c5374eb7814609c23a7c541050d1cfe39f874f08021d023a8c75107f61d3275ac89d0572216a759c14d0509215606788549d07153c7414eb180b60572757c14308350d161fb83449d5b165c09a43df87d60f7a755c37707c13aa62ba876f0aa6273e2a889ce95ff1fa415c87f28d031a0457f4ea59d4a0ef475283cb0e313a7e2008e72951f056c0648295151d1d1e74f83bd07961d1a753c3c50e713a9648283c50e2d3a8e4d68775077e2752750c91312460efc39347b18f620ef41e586ea8f631ec41e286e89d3f26141e287368683232c1a047bf8f6a1efc1df86f29d3b0ed432583ae9d3712fc1854e9990ce1c8c05c891e9d2f12fc67649d78a9e154c4eb48978a9e155444b4e958af604d2305c493092e210a1a0c3f105de182c1c9836b068216541a3833f025a355c21a434187e210f4219812d1aae0d02265c1ef09953a4e2d88e9187e210f2265c31709953a3e22184c6875315641d4496586322592746c8930ae53a2e05c8c3a9d1339b41354aad89be286c5564e87895a0c2a742c5590c6a168a741c5590ab62202740c4c11a5d35fe2b185af1afd39fe2d7843c8417124426e820a9cfb1d4c1e289b69cf30f0473c4e7b879a1cca73cc3cd0e85389e0588b1295a315a42a185cd889e17322d3c4511c4d0ea63178d3d06c210041d485a7016e2b4273bc2df1c1539d61e2875a8c6b18d41d44e73892e1a047084e6789be399a738c6271b8136065768d810d2d39be16f8dfe9cdb061c0ca801a9cd715ac0dc8e69889e1222712c56d1c4936c61708db11681399e24b820a84230b845a08c1306fd082e108866d0ca21984530820b1c95398e73185788d2715543494e658ae6398e6a48a609cc30f2c1de87409caf19443138a611cae0e0272fc1d504dd397634a862714a5396e6ee88049cb3) (q (ReplayFast.packedGroup 6 0x90429485450a92152c07686130e0a260c2568b69148e072c71182a08e0b151c2a489810a8a262412086b584c21ad2309c3010482151c2a2854902a2184c4d7899d134a344c4d886b5056a05f43db85510a92166411e821b03de28c44d546138a92151448982410a920c040a8890d0ede11dc3b7867d1a7a1524292852b075e0fe46f089a688ef19f469e85250a56116e5e083f9075d0c0625f885084bf11042a88575165a19fc12f865108b5075e6c4845682a312b461040fd8b36164c6c0805e8047152c2a2870501fa12b401140fd8a9615143828c2100471b4c380401d8116011c07e81131ace075c0a8801d004628920a8c04701b603f4045811308ee359c0ee830d0a8e1524018861305fe1c4c3ad8427170228fc180815100851d6e02380fd1ace12b477a85450b36164c21e893d0a8e24d436989368ea32b6c3a88ad68c270ce43098b33145d184e00e80430b9e184c3ad8dad144301b45c0475b80da2e42389c0310a8e15245678a21003a010c2e786131b5a0c043898ad28ea3108c2138b9c8e270ce417f447781fa022c3a840fd808e036c292852b02b61c4c3ad83b501fa2d64519801d0086173c3098dad16ba0d2423b830c86030b1c18044778b9e184c6d6808b08ee2d742cd85470a920b4c19282ff07ba38c223bc59b1a2a0ce423b81389a2b184c6d68b5c8eb734cc389c549120a056c2a28919078e248a359c10b03c20432352c0470bf712fc18942418d4a26dc24785470a8a152c6f18c21161e09042fd8d150eb517ee2a385450a92345a120c6b3136e123c6108b0f0b2615142a4859910a2090428684db1a660fe42fd89130a8a152c1e48091106d17ee2a385450a92152c39d87050ed61d8c3bb871306f611042ab85a3049617ea699c5250a560eba359c9b7091e30845878da11a6632a44db85250a56016c3594db98a4a14ac0a1813f076532a64db8ca89b4326dc689c59b0b26344c33d8d81881610ca689c59b0b2610f2587c48f0a8e2c3c1e58d8110a2344c3ae8d91892a1d826c0c3cb078e355c2498752961f123c2a38549161e21446bd84931cf626326bdc98f079a1cd268acd15107a12444244d57878e0f2c3aa4d338a8e15142a48d170a8a152c68a8b6d106d344e58784970926344a691c3c707961d5a68bc99b135a12444d14d158a8e15143ad80910eea12443b14d1387961da2610c9b70a521494295848309120ed41d78233029a3082656c49712992c3e2a38549161e265624a849713292c3e2a385491333266424989a0936f1494295803d07691d462cd813a8d4b151435289228e8309040da81ea8d4b022c65683cb0b36151c3528741008e1d44089810b052a3a523a8c547195a0f2c3a083c70ea2125c0ad8db88ea3056c4dd47418e86125c3a446a5995a0f2c1e3848f161e1d443a086a510a11d460ad848f0a8e26dc35d84930ea226e2587c3c70116166c3ca8e61008e2c3c089810b052a15ea656c549120921462cd85930b3221443ca4cab87961d0a654c5250b2616642958c23075d1d6e2a2854b0ed6024442247518b2616646c9850b09ce32ca39fc73f0ea21d6a652c56b051d28c622284dd092a28c2631c87116f130462568da08b3b16741c54b0389aa06745814c0f83262f4e26a846287e70fcc17d838a972b0d347734b9383ca079c02382a097171e944a581f1114d07ee2a381fb067a13546c24b3380d62cca420c77f0fee07c44204b3380de01cc5e940c98ada03241da463586b2156457683ff077618d231fc3f50c7d00a6014805096370f1c6bd4a5b86c2296a264c4df0991134e26984688c9b0a443264b0f8b3604d24e6c9cd0ed60efc4d1474f8a661d3a566c5690b4e39a400d4acb92a2229c15c8864958f0fcc1c947cd8f9a32a468984791a451f363e68ca508de32aa3e6c47308e234523dfc14d01ad1ec63d8847318fa115467947b38ace0a5c56547b198e6115464d46e998c63862372ce130dc704fc09a46db8106303a36bc02b016912662388abb0bf2170c24c46d585a638a2368c449172505960b28b1a8d9f134410d40f981f21b3603e80d48d97052c06b46c78c4e2d4235ac55103451ace1d783b5029a017a357c5af03f91aae2b2834e86ab0a6c0cb826b0a6a14fc1aa859508c51aa61e08d808d430d641de8b9507011a7e0588d728cbf02c443a46478c8e1bbc1e386e88c931ed43e683c90de5191e1e683cb0f65100e3d887be83f307e4201464589c21254531463f9a6e0e2a15dc37307690ab65c58d97002505ae156816b057607d22f1c4430bb6178c58784588b8b355c1d7442d8b5e128a19bc6510c4e117c130838483f704bc2cf41af87ce2cca0b3cc9304ea335a05dc03f16ed01ee2ac85c515d9001e02b805308361aec01e803b000e01ec08780bb02ce06bc56c86a6835f0f0c7724167807a00ec0878ac70d4902ee01e803b021e02ec35283cd1dc902ee01e803b021e0f047728efb19d501ee003805700a6106c35d803f007a192403d854f066e35b433e8d3d0d720ffc5768acd1a2e32b46268c110dba0e8c0fd807701be02ec0b381ae866f01ec35d83c10d7101ee35d8649000e015c029841b007a00ec03d863f07fe0f0c1dd8ad9159a1a9c366810b02a619146ff842d0c8e17b416f82ef0d8e018419b464587761b3401d830d05de1b8c363463f95b21b5203dc649000e) (ReplayFast.packedGroup 6 0x118665d8460811314fc29e80cd011132ee346819f08d1319e0c281910035300e1b388ee917f02242e648bb917e125445d4bf193e60f244d6431b852e0c6a5eac90d09c6243a5b7c1cb051d2d3611e805e93f727ec4a448c78a7e14d429d854102ee08ac4648484905320a415888c68ac33a0c2b088988153276c4f44099813202a400d466b897a19aa593c5591ba50c0625683008b8700542e14b178ad22fc2512c2031449182e14c860a8cab03ec32a4ab38ad239a2524c34b16dd273e1cd8640897715c425d41f5899e07d2337c1450cdd0d5625b83548c4714bc29b8257891213aa043c257010d18762688c668bf30d3458b45c380123562042c009010916fe0708bd48b13162c55944bb8a9e273a181c3c71cc10b4617a8b4c859f13546cf424b84aa37ea0fac5ad097505be2df80bc806700cc0b7400182c22c9c2fc85c30c3a17c42c48d8f08f2188c66e8067180600c4181830500020b3416882cf00da338c5ee8339061238bc0148ced1492080c27c849b1976060c0fa85530552092c5844e2f80e6331a24ec4cd09ce127270fc3ed1c3316bc2194e13815e02742e64dd58b623752631c2e1078e318a429c3f5014a214a6fec3590d1518361ff860c9517151c54544298aa60f1c2bb8ef90d0e17a403884289be7136c3404de185ee0e3a442c4d7110936e61268a56981712e46054d8985ce0e2a50dca1b0ae936061a684f096ff12e45bf4ae18ad20d9c1d745d18bd6174250ac54715c1283e1e28e8a9417282c50784e31429282e26f84e1141535ee5098a1909ba285a37dc6fb17b1182630480d08bfb11e42fe498b93160f2c3a64d5d9d82335a6abc3b500fa3a726a7c4cd08c5351e0be8ae88f5f028c3d74d33849a19d268fc3cd1ad931e618b8ed0985731c463c8275185508d611a8ebe95cf165421e472f8a7e095c12a8a9b15cd19ae2d6872e89a70bc4269426984d219aa68ec0811a3d3456346819d1721144e1a5851295e3276c4fa49e185323ada34dc5591ba63a144f0869b01ba2bc2689c68d08c9147e32886030a3e1162610c4cf0b62351a60cc4d103223472605ceed1be21a3454d8e1e94bf297c2324bfb85c2115a5bbc1b916ed2fc6227848297df090c26887b8957314641c049bd831e19324bfcab9137a0f2c1e6897e954700fc1198aa296e3355c6bd49bd957226f455c83c913111cc639887590e760eec3a5414982920482398cb711cc21cc25b8c3c716e12fb61b383f29773094c04d88568fc31f841604b9d85de2b1a5c8c4d508cd1e2e29885330f152e3e1de8908971b09ec1ce8d6a8d130ae412680b9078a1a225b6c3bd1b452d7613782df1dd12d2e0a7841a968b066c059826e94df135c5374b438a7e14c414346d189aa064c36845f7846a17da59cc03b168d2cce19c8e00965b1c1c39482b90e1d2c762cb813a95b70f041e3890489030d2c56d41a984ea06a205fc0bf1aba36b223fc47f09012b6e1148ada9617077c6fe4ad397e22b4c0368bb895a72b4c5f84adb8076017a56bc14d01a52b4e0398bed03b62fba4c6c3cb079a2632567c4d1048611da553c935078e242a512c84d05661fca4fdc863057222924dbc7870f120ae43d6499d933a269e48a872907920f2c4fa49a59d8625724cecec31d6a0f1c4c9c8610572228a4c7c41110a1192607380ed01de302a323c6470c91031e063810e90a30fac76b484d856a0ac43c4433f87ee0cfa388cb430e1d1bfe38882b10dfd20ee59c89fa90732ed45c48479163120de41b847108e62e3241bcb1d08de2c2a40dcd6110091db60dc81ea885f0d44217476586b20ef41c0475b852235ca3a1c2f50ca51cbe121850c8e5b135c6a747138a6a14fc24146fb98ae038c61b46c981be306235ac5671c5d1ab60e584888d4f14d45a5466d8b8617e21f2c3e507c5184e0dc84890a7e0a1a12cc019002e0962305c18f1d6d140e6f98ab0868f0d1c1a182df062e2a9a23bc18f0435116e1708ab086f71d641a8872c860314a42928db284bf124c3b442418c1620e424a883a845b01b40358b4482a308b424240238ca2117a00ec2410a8e1494295801d08ee0df4011809102a2097c1d7874284bf054423b8241003a0df4011809104be34cc3a6425f88ee090400e837d06f6008c048830108b5054623b8241003a0df41bd80230122116c2a383f90a060544180874282a30f1c048837b06fa097c0a883018a9e0cdc5e641518a8e05443ae425f8a8e097c3a98547136e2fec18087608a0711dc120801d06fa0dec011809108b6151c3a6876502a21ad43b6445b8a8e15143b1874b08b605443b584410a061dd422b864f1a7a34cc1fc8bc10eed140e20f84bf0a062b8c2138ba08a0736e40ae445b8a8a1a9c3ac83010a8a151c3b180230eea0cdc33685450e961ddc0a8876b09c2140403985028047151c29285450a9614ac5b680230d5a20ac41e8837060205444248845109a110422b864f1a7a116a011c54b0a8e0f2c37d80230dfd11de00e82410a8a15242a586c90c261be440c8821079a206c18081511046207c23b881c8c27184c2a285490e260f344894713803a152438b46138d92184c2a4897f02a2263c12085490a8e26342208545132615445c74705897e090c27646c98a9226dc3644613803a09042a285490602184c397873b0e72054439a873d08ef11dc3b74613803a))) (q (ReplayFast.packedGroup 6 0x123c2428cb38a7a32cc1c64a2b8f9e125c40687cf092e26ec6b6867f0c4e24ec3928921145624424ddcd9913760f143ab4d99879a0f043a44d8b8f9e125c4ad4217852a15ac24782170c25356645582b110192fae2b6848f037239ac6e48b770b4e3b845f5801b1b0201141148037862200dc0f34d37880a373204fc09f0035318e1e283bd0e65092e12582e71189092e2a4858b06d2318c12580af168d18f614a815b0372123c02381130142025c69b400f8ad62abc127848f0eb6003c148864d037218f4143828b15663b6a631c5490b160da4125838f05ee0bbc1738c628f9f1f3c4a248d787ea123c6ac47cf9a5212543ad89bd0c9a18f473587cf0566235a6bdc877114934a669488a4842f06e42478e6b008e1db410b81e890ef0acc3d14217844e1f146c58245042e21dc6334d599b9232cc3c84d378b9a388a695c943119e2522694c2b1100d021e0438edc95a30dc4568465b84a6196a1f7c5b107de10f232dc3f102b610ec0208c210052196c21c4d1d816233f459f407b817201ea68dccfd0719106e0be841a821b0fc40ad81350cde043268ac4ff1a05038e6218bdf01c63192520c17703fd106e16f8a40872328ec1c6419b8722106c1b6836b0336062c00d4d13827e035a30ec61d02712d6e6808ab082af062c51d40d98226043c0ab80d88dcb26d437240bf81621d6a03bc077017d001e0038b5a970f001c5c34375800e0dd245fc007117d00ce003803299fb001c6ac4c67800e319a5a6c00716990266003809888c3001c2304cb3800e384a3efc0070fbd2b160038ac49963001c689472f800e1cba652c0071a29328e0038d1c8b9b001c2e64ad1800e2b422fbc0070bed03f600380fc98eb001c76a468d800e1a3231fc0070c7d2b360038acc961f001c5874b95800e2e52605c0071815318e0038c74988b001c6594c23800e3b325fbc00717ed2d1e0038b46981b001c76342ed800e0bb2474c00711d12cc60038ec8961b001c5984a9b800e2a6a521c00714852bd60038af48d07001c341467b800e19ea31ec0070c792b660038c2280bf001c02f401b800e006a51dc0071a6d286e0be8a608dbb07bc11b8a9c8caf028c1d3451d8a3a2fea28cc2e118c6145c28c865708ad1b166ef8b788d8705f44f046c189ae013c10f466b89a219aa331c3190cc51afe22081d68d7b001c744461d996e04ea190c007015a3b2a11fc007009e221411f83f7074e04e45c38a6f0642187400a8cb68d7716c428546b980fa034a35bc3591a65106e20d826e8d6302c433c8541071d1a8e1ff8cea8a03140413745c9877e25a2280c541167d059e24a8166883715041c843a580a204ca1bbc18f0cf10b466878ca308e633f213fc0b11a09059e2a884dd143502ee1bb8c4480ab059c61d40538b921d9201fc0b1071e1504136403d81161d9201dc39f1925001e01d80070d7e09fc26084b90d861af477a86d2800f34a4360805300aa00fc01e803b095a121c35380bb09b607ac11b82450da2063c35e80070d860b446e786b0800f35fc355800685a3125c2aa8a1a84ff00ec18940bb80a600fc01d81e880a7014c362405789ba1402029cd2b01761aec02b8053007e00f413f86b9000e106c1ff8ad90d861aa41e08b1f056e1b7427086b105a21afa13fc03d14762c041fc86a31dfd02ee69580bb04fe1ae2168c24f194902ee1688d2b161a1b0c2a785770cfe189c27b805700aa00f405d86b7181a11ac27084f31a360e9462846b78076123c24b83110d7a0b7c17a89690d6d303601e8c0d189e0e9468c4c0d895a1afa2d1c377188502ee1688d2b161a1b0c2a785770cfa34f45e080bb0b452c3627b805700aa00fc6bf86bf09e6138468d8cb108e63a0205dc4db01761afa168cd2b04fe0b4435c427f807a28ec58083f90d4609fc36146a38d46303435f46a3807e2c346cc848f1be50b4601e803b05a235ec36183bd078a1adc351815b014a042a6bdc3f11c310b461ca83f11a56015c02983f9083a35ec36185af1afe1afc5e086950ca20a7c35183bf0d6e231416882df0d7a363e220849108ad35ee1de83c50d6e2ff43514d2b8d8234a601d85fa9a130f146b648cd896a0bd425185950b2e2332680c4dd06630cc42804cbf9a1e34042628cbe8efb1df41e3877a801f005c007875b0c7a193267cc5990b26142a669c4f909fe334a600c22b04352fe62c9859b086501960328c0100e62fe2032c06500ce3312637cc6f084e34aa667c121026502fe1d280be87270fb41c9497f857222aa398c97f0e610dde1bb83a5073a33da1bbccf9073e3422171c37d004a0b8a1bac37706ea006a45fc53d117d31a621e814308652ae63138ab8956f154426e8da514361a142e38a3180e61402440c55114611b263648bd8898f0ef475343318662131a339cab70ce6386a211c42318d210846364423884631b243bc09702651c3601682fe8e171f4c3f187e7055a1f62384c70910ee1c341de870a90ef0efc1e588808e131c2443b83c510f5284e69484fb199d281e5098a190922281a4d8c9b1079227d263dc7d90fc612443e9400199de31ec6728cdf0002324a30fca0b1af50c7618e861f1b59118626a84b108c23aac54d4d598a820dac1b68e6d0cf131061cd839d1881337629a853f09091e3e25f87b8864b0d2c19243f387e614f43c74cbb881a21525dec0e51779) (q (ReplayFast.packedGroup 6 0x179637382b30e1d1676159889c8a430acc44d449d8ad22c0424444698f0e06044314465899a0dae0cb8c231a9e14fc0d043358aa6155443f432b89ce017a024c04906320cd216cc4e7081d0ade0cb89e0852b1ea415988aa85270fe469842898532152c4b380a30a76196a131c7d10566236a0ccc5cd0909032e5b884950899030617a83ed0181003e0cb80ca8013002400782f507ea0306247813301820e2a0c4c8ef026603061b5836d03110026007876d00121254060875310110026007876d00122034060c0c104c612540cc800f0ea60a2424a890c8513036c38c84bb0aee19fc31382b515ba2d4416f87bd021f13545bf40c184c6125400780c10e9a2432060c26303321254007848f0e9a12ec3908295123a0ef433886971bee13540c98c0b021e0304144894b056e233c4a841998012003c3a684eb1bc606642328293092a0cac23483cb0e7a1db469b880b108e204c41684df0632348471c82d888d3003c3a68465052612543b6881c86571db43804293801e002423281991bc61d34275876d1016210c40f884b0e062ea41e5873d1a6e0a4c5468d2107f20b6619582d9155111960cc800f1bc61d3413184950e4234dc49589510a9e1f1c48642639bc60024392826307962442131c009001e378c3a682b5129a1c94158848f117615442bb867f0c4e024456e826305be05f423484d50f25066600780090e9a06640cb819308ca127424a859c88cb003c0cc819300121d3472484951bed0666007874d08ca066424a85210c9a123c269844b101620d440988471c1a20b42ce84d50b86302a2cec77f05661fda290c00f0e9a123c0cc84951bc62dc46fb84d508d20b7c390890d15ba17943438d6d12a106660048de3089a1934007852109aa302c247846905be002426984650896378c3a685c3033215442bb867f0c4e24441bf892e8a430024727449d8f020acc3fc4465801e123c269874d0a8e303c23282f905d219345fb849d092a148415a88351016204c4168e0d108d14863cc87cb0fb61f0c70687d4893b003c2a3848f08c6163c23282f905d23ae454d81b109a62fdc195864d0012303c6f1874d09d606643e68e49052511366918991079a1ce2149c81510160c6441741999086268450889df1a6a1da20c4c1990312006a055c24f01560a4a131c5770cfe189c301852104c507b60408c7682671194234853d0b39032e247846514be112c226809e80ef16cc50a4009801e133424780090f721aec39785b11b2601dc2a385b11b360d2c6c187dc80ef1334605856b1b5212740dc81cf00be032c1454009801e13342478df11816002403b82f5147602741c74077801e13342478df100ee090c0c9821b1192103a087c047052a07b203bc00f099a302c39e848f021e1e9403b86db00fa0c4c0148655026501de247800f0e5e133460580170f4a15c408787311be21f1439e82730b860cac3bd808b00ee0c4c0ea81cb16c600a40ed84630a2a14c458e828f1d6217da03bc41319d630ec671807719bd1f16190875a8f4b003c2668c0b019b15b41b980cd07691dee512884d0e223af440188e70ef5043e00784cd1816011c14a80c1012e043a3b6c1970c991d4e007874d891e372a3a0cadb171e246239ec48f05e20c2a39acbdd183a03a462e473398c632ac4c047198e32260c1e287348e330f2c1de87448cf720242ffc2b1114d17e63d282b3114d11fe15888a488fb1d4c1e38732801f003c45282b1100e26f443b441198261172007c493001e229c1588809137a0acc3d2440d86de263a0abcb4502ad085e0e1830e816721bc34a40a188fa11fc2cc85930a29027e059809e806f0fd4659400f842e003c24781b916ee028435384e9006e017c1d4c40d082217e201bc48f1b9214f40dc80a1174621545668ac5008a00da007c48f042e06e4050800f1dbe02da125c98b018b0ef41e2873c816f0fc433d87948143139c243400f816e085c050800f018a092c40240c5837215ac127829105160314143424b8372123c40086fd0495003e05b800f102102de05080b706060ea448d87191232247c48283cd1a3e19fc3308d9909b62c7c74783f918f2245a1d4c303014202dc2ff89350e3a24e448483c51a1219fc33e86611cd606e42b58d991456136c1d48b1f1d1e249c1fc8c788bff123c0dc83c104950c0e12d8ebc849735b433e8d3d164e136c24341ad835a26fc1e6874c835b0f0473a40b7835a02dc1488801100a362c40841ad81420c0c3098b5305621c3a062c14b058213a45bb40a18142085a05bc00f042e02840dc848f016e0c0c0dc846b09ee09cc64987cf0406090c66381ad0bfe08ea050ce6b0372123c14a80470e821db4050824a816f200440280b7102102862b587c505820314145810901422cc23e7cddd1bb206e405b86138562227a125c2950ad6123c3094217842e092a31ec2e70035085e5f582168553124c4a64217842e092e65687ce842f1f3c24b8921042e1f3c24b800f101a1f3c24b824b078a1c92125ce6b037215ac24b863d049628ac4978497055219f41d4895a8c7b125c3928b531221085e31e87cf042e32b62498cac9b170ffc21440b78ad602da515c3f50a822cc4347c2f70d1d02de711853f16860a2c15b80b70c69085e6c58217001e1f3c24b89bb1ada19f469e8a2b1b32136c49d8b27124136661fa81b90ad6) (ReplayFast.packedGroup 6 0x65c273826f011606dc0d0809b1962244416f8897173e0f2c39241b78092065c24784e704de022c3a4800f092a068404d8cb105be06dc3d284950012224c2bb867f0c4e0e1c48641b7891e0124273819704de026c0d08cb115361a343e581b302f635342434049836e00b4154802d036e356402487af0012012468e802d036e0ee4004802d036e251444b88691156254c3928911124209342218d3b06b22c22282ce3b14a50ee6247835d031e0a521afc4c7141d06de24b8d29092a125c4a080490012123c0db860b031e34741ae84970012218c24b8733001214121aec569054b169c3be41b7892e35ea024c049001200b44348009092e218c024cde3005a01241548049092a125c4a04049805a01246ac8049036d07ce6898a0e836f125c6944165836e3b8c6c083b8809300b402482950f8a11342aa894502ca22ac4a98921122234e422183591a6619fa0b2c18f08d61554016848f0ad21c042d384db11921b04455872512a62404488824d1a72110c170867f0cfa34cc31386610c0a0d7c1ae83871c96023c0f982a502ca09e2024c009092e35ec0c7837708fa012428245ed92361d9448545058aaa15dc33e8605114a0c56126871f123627ec52b4049892e15540048d7b031e0ddc23e85770d0e17a434285c70cfe17b424785690e02169c2f884db1192063c360894311f60d445ab850507f208dc18a8a99009224a22f8c49712690dde1bb86b1154a094417b863c888f0fb43a643639cf239f213ec605017209f40b081ab0be2161422383630b0d1ebe14c815b0f5d1f2e7558bb9153632923dec3f918651d8602383f102b62dcc089857b1c8d1d260cb84e7053209aa31fca0509262842308c725141e2482273c53f04a2094c54d8e36801f0bd400742a985522512263c0d50d9a0db459f4499938a124c4e5425f84be1d8223fc4c7130e0f2c3a44307877a2722179c009111a124c448425989be27f208ec2f5021d026661b80e717b100b6016811d013207ae1fa80b103360bdc173818f11d1026601682430132047426880090ae2123c3ed82f30ff1051e0a386108143115424c4099805a04742a4848f01322b3c4638376813300b4121848f081e139c26885150b2e047400485710fa206440c28a3b01320a8412c80a103d618fc1738b3884b309645a3421184222d1a04cc09907190bce0c28a3b12be0274633821185ce18fa04ccd8901310476016848f023a08445378243153a103c6f7830684230474016848f009e090c3e7840e823b00b424782f3023a1344004824317de1f6c567840f0f9608440f784db112615dc33f86610f7a25242498e4b14190bce016848f023a2c0c3ed8acf1dbe080400c82f2823b00b40048571091e0474193c24309a21b440c987f8823b00b42478bef0486103c26d811d04221ef423f8847092620fa108c48f1ace142a08ec02d0486123c20784db09a214542cb87db17de00242b88edf09ce017c3e88185023a0844189804703861cc455982f385fe0c2a08ec11d06ea0f8c428832705a6050c00b8b5f008e00ba108c17d05e6202c1088b1f100a0ff440142f382fa3af46b682b1163e19fc32888a105e508464198823102e084441f447f88fe124c2ff47f997261fde157821a8fb7013460c47d198022e4a3dec7bd1a81079e60081e68f9f090c2688221043a06146d3479f86321e7a061c0c316e50cd62a883348f97123c3e5402d805a1334247836b0ce11f2e0cb8c228f8b02c467e895e805b35ec01684930bf1142e5b8849308f913b626784ed0916366c285805b06960b1400847c385ca0c3a3dec00913f61eb62498aca8f4b24341e5872088fb263423e479387ea35a43a6402d805a0fd433880b11a351e0615988a28eff02c401f826d0ef30bdc1738c0c8e9b15a41b3873d9aae1e4239cced30f5913a639e8195030e1cba18ac40d06de047c1dc402d805a123c76f80b709ce37b2016c739005a36a40cb874c805b1ce401680090ef21dfc3a0848f0ad21c042d384e709d21df462283148eff00242b887810efe1cc23c0c48f0ad2169c3be877f062b0c5400b83711d390c560ca83148eff0a643d7477d93c21dec13780ad1946355a3bdc54104a63a723bcc7390e9b2134512877c8e731ce46d481970ce11ce63548009091e00b438185550aee19fc33086510e9a136c6df8738862b123c17f872f03aa0c5239cc48f001200b438185550aee19fc313867d0c0a1944330874d09b619c4380873904d6121c3a9c1cb06251ce62aa824719ba069413c8d7b0b3a1ce44db473d84d609c40568c0c8e03123c2b485a70e02121c0e0873c8e9b1c0c6a089b713f60ae475a85211152379c725473d891e2c5c389832104dd1ce615c852116da227a397c321181a09b2380c48f162e1c4c190826c8d5322bc3d642f3916222e44698b4111a900b633885710e0200b400487030aaa15dc33f86610ca22f9439789b70f421e8c3d387ad0d520bcc3ce472f8ae21c0401680090e0615542bb867f0cc219445f288af056635ec2ce88a311520bcc6c5889e85e7123c2b485a70e5e0b7c17282f3146e30341908e548e5f133c19f830f062e37d4747402d891e1cc418583130ad200b417285a7181a0c8472f826c8e07213c15987868e03011c4b389e104a2094c0ca801b05ca2d7a338c84d0cb728943bc459d8b3a1e6a2fbceef1971))))) (q (q (q (ReplayFast.packedGroup 6 0x57c42d870710ba015c0468b510fd1015e0af8e15001e15cc34285c710ca068402b88688343003c0af885d011e216c1ac88651652091c70a8573097e069c1768863032e13340d08c2285db19f4187867e834f12fc176415f82be069a1d2c0d70af61b3409f83a488cb035c2bd86cd0dc5069e70a800f0ae61a142e381a708ca247402b892088cb11940d38e15001e15cc33f8627011e11a40cb84d3121a13bc39044d38972065c2698e150ae61a142e3867f0cc2189c22285050e2e1c9438a8d0112d1141670a85730d0a171c33f862700ae065c48884ef896a1412234c00f0ae619fc234890d12820d642218d33114d11a600785730d0a171c2228057001e15cc33f891106b234cc455405782ce01cc02b4465834e003c2b882a119da12e4232891d12362adc4904465801e15c41508ced011e11a4507846501ae07340ec805900b613bc00044698e2e1bdc3928359049238743904465941e035c366813f0e690d7e15a86e6834f12fc007857119da0a8423281a6854b105c17c8c2284772ee423041a7801e023c70a85730cfe189c3288e9b05be2ac438f891b0b92242a05fc25b09ee080c0c78243159e321466882af004e08ec6578601034e17aa047c08f001e02fa047c08f02be0cd400785730cfe1944432886710c6146c55882df04fe15cc33f865110c629840be8ab10d0a171c33085710fd211a416f886504fa2164680886903d7134412184bf0ff1023e007808f017f12e428c408f82be003c1af8523011e02fc291800f02be0d7c338808f87ea0cd42b9867f0ca219f42b882a503d60a842b0808f05be2ac4507871e811f34a41fa85730cfa1a142e3867f0cc219445308443156205f4013827d011e170c7058dd08b871bdc3fe80b91a0230f425f880c811f202404787208ac3247448d8801088a2ac473b8dd08a470d7c118891f0e460fd42b881eb054a0a8450744c785be09fa1afc15f066a003c2b986850b8e19fc33086510ae234741a084c7054233b461d84bf1d3218442b0835f0e421c7c29187148ac3247448d88f50a4711145ad451985ea0c4409981d519d9139e3ce82b51001132e44086dd02cd12d625c84e685132abc14444a1878e1462235c5530ac107b61c481ec871f12fc5f74365896a1e2a1aec0170b85000e2c88002868b15645c6432f8e32273218ac90f0e461b1c48f42ed8ae20a840078cec854b1b34372428b856a1e1a13ec6c109960d120d5c4ad19d9057e046800f095a15c41508cec811f09241b28692811b02342568d66811b15c4010808f02be023471386470b3a0acc1e388a2817f02fc0588cfd0e060e3c2aa82df0a0635ec0cb82ec82bf023c010808d0cce16741e585e4811b023c0078231011a05f40cb8e631af50236010864d0119023e0108569031e26f425682a4811b12b41ae4021801e0084118828b065e1f147524021835615c40c7802106ee1cc2010c9bd1c2a063c36881ab08d6003c2b9867f0cfa189c3178377004224d448d871f10c617b44a1890b114a02e46af808b011e0234126892904fa0fac3728c2c804311ac0c789bd06ee003c70a85730cfe194433e802102be2ac45308443061e009c44e885b0a461c5a0afc8a90e46219c34489568043003c4de8e150ae619fc328818f04b6247c4828a611bbe23d4256804b02be0082187c443062906ae00781ab04620a2c187832e851715ac12781b9052235cc143828b01363b6a197ce150ae619fc313832f1af6128422481971c6e0b7c17686b1056622744b4889e8d631e6c4b4879c865f38542b9867d0cfe1c0c2818e6508860b7c0be86b1065e0acc44e8315113d0cbe3cd879d0d6e1e2218ac3591de6395a118cb2b0f4d06ae11881aa861f15c468e8ea08463129c5f741ab937a063c368820304b611ac68e8ea5061e0cbc442804b0462077400a80d503550c3e70a800f0ae619f469e830f01820c541dcc9110d8a240218ac3150d8a1c0218ac9150772216a187c00f1c2a15cc33e86050e560c3c36288d9062a222a060c0c112890c3e4d5830f10f11cae4bb872b12c622d434488728e9b1c8c1e2891e8e03240c1dc88588ba315a429f848c865f063c4b5825100971b04442823d040100861978203009e302401085d1009506ae70a800f1d4a06ac16f87008e9308f40f247379192121a0d5ccaf190a34440b0802703062cbc0d54231831e08ac0e282308e030af40078c4f195e342c13a89fb0a062af2290c5210f311ab675a89148c7b1ac43bc86788be3286c4f0430f861e1cda2bbc195006a09c2291c24d1a660d961b2827c889710f439843b98aaa15cc34285c7063f137c5188aac861f22f44c281b7857236e2065c4ad0d5a0c3a061c91f077a243a060c9fb1a55027e18f882680930bdc173809f14762cfa016ccd31425003e016800f1ab2003c0248009091e12540608853036e0aa47558c0f1986043c21f844b05be2a6c04b85c30196056c06187608197032c49b8865121a24ac2aa8249078e0d6c29140cb903a20d43f78b1b1059030624a800f009200b4004848f0ae20a8406580c107e206dc15481931d56303c26a853d0a621fe411e84eb037a000438c8b011aae0ebc4da840b148604d2154cdf7101106de368867081970024007857105421254024802d0ce21b44661810f05ea032c672893706a223f2007c049005a0024247800f0e92) (q (ReplayFast.packedGroup 6 0x214c010418b81161d8208ac0a50ec1025e22184571cee161a024c3930092062c2804027804e00842aa800f0aea19fc3138115012e0fc40ad83350116028c3b282ca812f0a2c1f8815b066a028c04b82071b690a2e1f8815b0cee029409d81351a0a15ec17e82fb021628ec01486b31d55045601383f10042056c00785550aea19fc3288639022a0a2c19a85550aea19fc33086270ca2022c05185ed0eca110c5588a6105c223d420b84e68517003c01080270aaa15d433f86510c72045448585550aea19fc3288a6115620b7c1f8815b05160cd609a857b16e50a2e0be80a31b6a06ae02381aa822b0fc40ad8677014a21d41ab81351a0a045416f8ab112520a4c1ed40c18f021e82013c02701820a2c187c2b7004106760ce8bb910ae14fc1288a9b17210a2e00787410ce2358c14582cb8c262002145c4d50aaa15cc33f862712d20d6416f8a9105160d64404818316510a2e26a8a9104920ac459488a6840f135460540278182009c00785550e8215cc33f8909123224d41ac84431a66228a013c5550182009c00787410ae619f433f82070ce235ec2ce830f113e0acc3ce42078ae619fc3308469009e135c485891b06b23592013c00f01821d0401080270342242c48d842907fe25220d0c5550ae619fc32885f0804f003c69485550ae619fc313865114c2009c13082b1034222720d5ca6900ad06862b9867f0c4e1b143b288f481831554010800f01822f320b4c3691db206ba0b1cb79018337fc16f8bfd0ca218e45588e4510a623ec49a891b14ee24a2010c0c10e46030401083cb121e058c01083cd07ea0d9c1c582df018224e4223874312961b4c4a1416380420f1448f80c182c60304383416380420f2c1e280c1001e217442d87931c1e224c16f82f51bd6218a060c163018217920b1c0210796058c060859c82c703040b186e7056a1f1437b416382c600841e683c5018205a41f687430f3a0ad43e2880082d30fd40d5416380420f341e280c1001e05a43e285550aea19fc32884e702c6300a0b4c9191c4e396a060c0c1001e05a43e287170e5215543b7867f0cc20684152871e8343110c6f58d4b05c20b7c0be827d0e2905a62b8802101821f1475083cb02d20a9448541698aaa003c2ba867f122a110c44e8eb51a66298c0b483570f7a2f52060c71100420f2c6b1811d030615540078207051615d40d0867d1a7a03020c1c24903050a2e1a085490082329c15e858b047738e4008420780420f3440d41ab8e8624620d0c5750cfe110c6f5867505be06820d3c5730cfe194455882df14c205f42218661077209f43d441a186ae23ba01ec0af013a1a32013c8010ffa2db43ff40218042219c0d0803d011a00840078e8d0d0a171c0138868834300843818021007a0234007823b11260b2c431416385be2ac46e2415585161fa201ec021001e058c43485790d0a171c013c31f10d900860138231007a009c4a9855500420554152894282ab02344a5800f0ae619fc3288d8f05be09fc48786c5065a23fa010c027001e15c4150880b004206844a14021804e1c8c00785550ae619fc301802102aa243c04887c70d8a34fc49688ff02fa10341f48b4d1109055601e802712a61c8c00785550ae619fc328802106ce05545328c0305be363c4a585691aad055649c8953001e15542b986870bd2055432188fe82ab0554217403d804e08c4013803d011a367201ec0270ae200f44a18243001e15542b9867f0ca2252c22081a7031e221447f8ddf08ae131c48741a78ae2351c0f5416791e60c644834027834e009c0d5808d054a0a542fc867302ce1ce410386450f1106ae2b882a1001e068401341a7804e1334259836b0ae2009c338803d8966064c36881a703d5009e0d5803d004e1e8c4a28671011a2504339820702cd060e12687f2804f06ac01e8021072a003c338825b011a110c2aa85f9052a15cc732850304161a142f08026807b06ac6bd803d0356060c0468555001e15cc362867f0ca2198455882df0a42133c19f83171d1e19a439c84e31715060e0d5867082c715c41508e96804f009c26e888108f6058c0c18640835706ac694808d1282003c2aa85730cfa34f44a484e313f629120d5c1ab011a00f4007818f0aaa0c54165c5731cca0b2c2814315888615542b986c50cfe19443308ab105be09f44808ab711f906ae007803d0aaa15cc33f865114c205f455882df0cc21b14221827d017f1ff4158889a807b06ac2ce800f007a02340d580be859719fc330868504862b3c26884bf03de0abc2f18669059632bc2e08d18817f063c2aa890b121a110c2b9867f0d0a194433085c715620b7c13e88f3017e340448840bf897e02fa0d5c03d1c4e0082047c5350ef500f6338800f007a15c4150890b0aaa15cc33f865114c205f40d580578ae2243455b81eb122100f62b882a10042003c67684bf07ea190c2aa85730cfe194432982df156233944a2835311f5008602b886700ae247c18a84b5001e008419a80570ae619fc313808f007a243a25ac08f00ae0c54010800f066a15cc33f8335121e252c48f894308820d6469988a8862b003c02b85790cfe202c047831488d339942218503082f05f4176c2df04f90a960cb84b9034f13541524183830616ec30d41a1897233b201ec197096a00f4137415f899a105a02bce15001e15cc33f8627011e) (ReplayFast.packedGroup 6 0x134e42e82b9113d132e17283b8898f26bc5cb89aa898b2ffc0308bd8896b008418f44a5933226b2053c195014d027e227809e88c311843da4085810a035223ecccb00e6340a1eac3d5140d026604c8cd68347142c0d1847c89431cc466b448d935a27cc4ea8629143111ee248877488d727ec3d689a486f71dd43ac874b0eee0dec235860c88db225405c89d488d333fc65e84c51a19118615988c085fb04fc17e4457934a187c66d4447897a183a217c0590489105e4f68629138d0fbe256871287ab18fc24a849713f90f1e29f85351b750ee618581d90619096626e8258874f328c566856902ca2c5a1bcc76b13460f244f8436b93621dda1a9cbf10ee90cde23e8ae916e102a64ed8af101520fec4ec433585661f620c4c1890fc50c9e1e283cd12c10c7e3e982b311b90c763648c36861f221c46989eb0f9211b44f742fd84723bac06842fb97762fa45f38be306660c72165cba515a2006a149c17b000e1232145c53305b907c60f8847108e633820f8cc8d08de32620d5c5d914c100b60168d2f19a213f469341a78a7e0b720d0c989017221ea0cec559119e1a5431385c8831707c43da4189856623b20c1c767111e02e44e44169932e0eec4e14167898214220b1c5630536381208ac58b07d6285203bc4b905ea0622037c5b11baa133c1f784a50fbd014e1b4816905a60f8a013c5e70b9a31d2010c02710ce01bc013815500ee330c03b86d1004e069c0298021001e224c2ba867f0cc20c7c70b88590632217a037c30f00ed00860378053004e00840078e150aea19fc31387610116216c3b2885c80ef003c010802700ee218c08a84430d86352a03bc00f0042009c037807710c605541a981158a9e21b203bc15510c62164436854f034101be01080531ad20452029c053004e0084305870280a701bc17d805280df01dc013816300dd01de03b805280df014c013800f0af219fc330865110c619c422181ab1561015e0be827c80a7015c187805280af015c013806f02c721841e3885a80df009c430800f004e19c402985790d0e17a434285c70ae2216403782fd10d1015e1658053804e0084007885910c62184250885b1ad2217470a83c102c5009e0138231004e008402b805306d63672029c02700ae00844ab81a712a6155400780530aea19f469e86d112960a4c5e04053804e00840298d69121e23fc4a1860b05c2009c2aa800f101615d433f86510217147419b4057804e003c0d389530042014c6b4890f12720f1c2aa85730cfe1a142e386870bd201bc47f84d7009e1a2c085894306b624b42b88056821732d44384053804e1554010800f123e042c49c815b02ce0e9c04580a50aea014c4874167804e247c08589390042003c0b3828b121e255c0c586a082cf009c47f891f021624e42aa8021001e250c08a890f077a1b12085c027034e254c2aa800f078215cc34286870b8e17a403788ff09ae013c6fe890f00ef3914010406f885e0d440378506804f01dc01082b7004d01de03b8021004e155400785750cfe19442f88d7a80ef008430580278ce20084085800f004e15540c1857480af0fdc03b40278ae2042c02b83f702ce009c03bc58b00ed009e007802700ae042c0b3832717da1b440ce432797da244426586d11219060e6ac83351d79059e010802700ae003c2aa818302cd0bc62218deb0357105c530419d8aaa15d433e84d7033a132c4958d75126d060e2aa85750cfe19840c18d29088637ac23483790ce9059e6b481ab1215042e338810b00420bc402b410b804e015c010800f0aaa35a4193810b099e15d433f8167126a24a46ba890a82cf194465a8ab0821710341f48683110a05f42aa85750cfe19445308d2880af009c010805702ce0ee40ad83f1014610ec09a8029021619bc2028d308773008402b8167034e15540078ddb1c9e0cd42ba41a78d4a00820b3c0210c16015c0138021001e059c0d343358cfa34f41dc419d833a244218fc40506de30cc18f41678aaa1a9436885750cfe19f40b386611a7a1ff4481890111fa0c7c5508e2b04920f5447b41678d4a19fc33e86611a7a0c7c0b38335033a0ee61498e2a833b2034497819d12990cd6499895b1c5a254218fc65d1ab2390433d41a780420ee41018555001e0cd447d87fd11e6240c2ba8deb0886092433f86850cea171c1bc86a5063e069a19ac05700420ee400785550d4a06844a48945062b137c1498680834328f422d81aa80af068402b8027004235a40f5c59d078e03020d0c0210c16015c01080271ad215c42aa800f03d615d418a86d10cfa059c1e38805066a24da0b3c67f0cc235a40b381a083d715545538575088619fc32881ab078e2fec47c41ab8886352c0be8deb05be06aa0cec44506b6374202bc02100ae0adc3388057004207ac051819c866b11146e8835b124d0c5626a85470b160fac1ae83150b3d07ae2aa800f0ae619f402b8027004207ac0c1833508520d6c2c384450da219ea214cd4510050cd61ae8206862b11842d941eb9ad2358a0d0c90d1b6e245202bc02100ae068419a80578ce2008400783b91a5215542b885031cca0b7c0be8a6d00ae07ac18a43b9804235a4013436b82b6195a1a9c4431a9605f46f582df0aea19fc330827c8343003c0d08d7a866b182c010432782b60fba17ec4b1064d0bee661867085e312c417886d88597))) (q (ReplayFast.packedGroup 6 0x6f4060819c821b152c29d804101360fc476f810d0872031c08dc4070812017a086cedf02b20cac1f740c787e210e40a48aaa811f00a4006826b0512023a053cced18be039461e400d801a00a415e802109d6059c22b40998212100a006c029014e0084006826b12d612b413680b10132277406389a5057a3a8423e4109856622b2063c1bf01470dac243400d805202641f8800d0146056c09a857b008e0422006c4e9018e2a5c00684ad04a6150401483f10e261a9c1198ee31b022f3c1ef80d902420b9471040c7895a1c4c3538233179e03646c08029014e00844d28251119202c4129809901aa0fc406381c705ca10cc21a8595025a11dc7508172818f00844d282bd0e4e1bec09684c4814f16bc0b14099813209ac4ee826d030e065404d84ad074e13a204cc5690052150404f8099011d027e20283ae8133028c086403f80ba3652014c4e9007e062c014818f04862b3c11581e4805300fc0c58099088e00a204cc2e902bd00a615e8029031600640ff81a70132008404f82e51b0a029c15e8cc1180e083c3d5409f805200fc0c580210efe0c7c15e81a7003207fc04c82c7013e1f0c20781d1038e06740d187b1066a031a04fc2bd063e029c67a8cc1013e062204cc0210efe005c58b83ef0236121c13589dd03861cc406a8098834f00fc01084471349026604c84690ee1062e25f803e814f029c2fc40c791c623c2053c23109c622bc3f3403f805200fc00c804b014e031c15e805519b506264d4818b118105a62638baf1765031e01f8021134a0d5400c804b014e031a025c18f0095031e4fd8acb136e0a541058230814f00fc01484ad05ca046c12b409f85c2148202ac295046213742fc403f805207dc0d3809f018e00fc281896a807f07dc01481a7013e031c355801700322a6c16f877f007e0af40ff8e530a6a09ac4ee826d02fa035404580a703060c4c0e8805504c60c3c0b48cbf04b2341c27f8ccc80ab062402a8294831332fc11841839a163434621846919ee11bc0c140a78d5a134c59683bf014d031e00b801915361dfc01082bd134a187c68780c70312015418f409f802e00640d38a9b05ae1dfc014809f07de30444b5826b13ba09b43988506834f1dfc0fb803f00520364135819704ae069c10b8e52850311c42378c9c84af113c1458482842f14cc29882dc83ef008401482bd098212b422b41a78042187c4d28019057a036467a896b04d620ec0ff8189063e05f466082ad1d9d03662a081a6807f00fc26080d88183068c060845519e6170464d41a399ea1154641419d9a1e33ec64085c119410366169830a818331cc63e8c2b0bf900fe169803f05b60c5c010801900520af42a589a51c7a036408d861f018233d4687818f10760f546418d8708aa280208dc2d3090e0fbc13581c314d1036616982db005238f401089a5007e0c5c00c82bd0a9612b430f80c1018f25ac30585351a1a1dec39840c18042269430f82810b660af40ff818909b233042cf8ecf07d6030411883d91261027e2558bb680ab12442fc40298052015404f84cf018e0cfa04fc4e90052015404f84eb02c61654172833e813f0af402a802109d6269404f8029018f0b94274409f813e0de44ee409f807e13a42278b3d0941015601484e905a63a6c27480210646005c1a584f109d63b8c11980c700aa12ac2b1809e80ab0af44d285b300aa122a063c12107ee0cec5268c150c39015629d8623054e076413540298052111c02a40a793f61ab456584d306b21104208838280ab00a4282802906aa0af427380110efe130402a857705fe046c16a82d7014e13ac0c7854b0ac61224586823304ce13c47718d811d6236141ef8cce814f00a4260826b0a6a0d3a02ac4c106f209ac1368195013601541868533042e095a02ac5cd09d500a601486a50052029c2738d67056e27742a086770c1614d475b817d04a6028c0e981d901b20e5406383af0b7a01441e984ad00aa06740f5870b052a35ec2fc82ad115d06760f589a480ab199417d4029805225ac0c7825100aa090c5678da7055e12fc0f240558f8a00a44b5854104a614d474e8731152e022c02a830b05be00844aa89a506f61234491895d033a244a02ac4ad09d500a63e284e703ee00a402a818703a200840ff89a509de05ce15e8333199630141048cbc80ab07dc0d182bd09ce12fc01480450f8a09c413581730136150429a81c71d3a00841d2873100aa21aa1bcc5410a7e0c3616e84e883ef17ec0d1c7c509ce0c34189804500520c2c16f836b02e605f40cb81c302360bfc16a81f70e62267474e8ab3034507de15e837908d633fc6818d0b03ee3012235c46b0a350de615e8ab3074a015438141738f8a09c4135809b0a8214d474e8731066607940b98bf286d708a41224333857a26dc67f8d03180a0ccc3cc430d89ce0c34022830903b209ac2a0853f04a20b74397430d89721f14256848f061a0b7c08d857705fe0b5428c817d0a3a1cc44ce8e9d034715340d1835306d60de41568d7a8347068c5b8451d82fa0af428d8d0300da2f7a28dc9fb134a117c6a48e8c8a331f1415e826b048e14d43bd873119ae27ec4d286ad09a62b2c70a83590d7d141e0be808b0a0114164ee85038a6a394a280cd7b0b3a08c46d8852089a7134c49244ef8c8e167406082b307921c3a273c4e905a60c2c25684bf09d5) (q (ReplayFast.packedGroup 6 0xf6086806f05ea00f2037c10d004202240378207019a1d02044c10d021e04342b8806f01b216cc08a800f0af219fc31384d500420b7c17c84b917a63aac088868d1aa204ac09880890265036608684b109aa008412182cf03ce037c08b822f16c501be03780210ae2052408680d91d42048408740d981b205240108a8f001a003c69883f9097615d433e8d3d1ab23af43408bc11c220c1c0b44149821a043c08680d9001e15e433f862700420b7c17c812109722f4c346835d02670034275800f1a5e32140b4837f070e25a4130882482430be425c8bd31dc21a3208dc4670612118a08bc22b17a63aac6c68b428223151c23185370b3d0436006867081bf12e40bc403d87ea2e4401e86de81b313342a387dd0a6e2e0a008c56d0a860ed414180108197167c09d815b0b65028e2a1817b147501ee03d8c288137133425887b8810b14fc45f407b80f60f341e086ea80f71bbc1e287ba8027021430e400d80f6003400985671ca5004e03d800d137a004a037c2f5097204ca00cc99b079227b2009c06f002626f400c408d8036328c03e83b28027004c3b680208027023400c80cb0ada004c051824f00f6152c3ad809b04d61af426784bf05ca0cfc721858d0a1d032e00c807b0d3e004c06586a51d49032e00984bf0032002403d8cec8147006403d869f014502b63f0801081470064004824f0a96028c0be8187015a2abc3ad808b0a0235ec354859d03d617e411885210796032c27182e10cc61c6a065c58908a61972056c0a302fa00640048aaf1d4a12ec6bd85730cfe189c3288e65145a27244b68da3133d004e00c807b0d3e004a02ac3090715004e046801900f6004c0568ea5049e09ac0be8055099613a202ac009066e34dc14a8d7b0bf2015411885210356082c3cf40c1924a0ef448a40ad955e0062051c64d0031004e0468019049e01ec135817d00122f1c32882951af6004c2fc409992220ef4490408f911a125444440858062030203dc2910033003414d802100de0a9400c404b8042269200cc01900f60e3c006829b009501ee00c800d053600840378acf045607bc0c7895505321c9c4d2894710d62574456893d0ab6093434c807b09b6138c49187db129e1744253856904de026c0cc406b932624fa00cc019001a0a6c152804a8033003414d802112b20064010800d0536187c15e89a509d60a6c4a789470922343c0ee81e1199a01ac5f0404b804201ba00cc00d053600844ae800d05360a6405184ad0132063c1bb804b021a00844d28e830032150412385350a7e0f1c3898827034a136c7718aa3069a169406583df0d2a1a5c16f86270cc217d44aa8e8f0e4e09e42dc85c910f50066256800d0132063c13780ad010a012c1f883771d0e0bfc00c80d9011e076c10c8477025a2b9a047c4ad0625012e0c784ad00961b0453781b31492121a042c00d053612b404c818f05320ddc01089a5057a028c2a585b30e622dd46858c7f0e5a0dec04786cd02220214621408f8042003414c829b04de307c12980d51886023c06f80dd17be31940ed815d1dc600b2088ce830e6200844d282bd01161b342468c430342105c22a838710d6189405c8d3d119e274206cc22b0e6d028e04c818f095a15a42d380a3022209ba051c569095a003414c854104a60f1c0b2871281330084006829b01320af44d280a305360a640ea81cf0f8a3a8406c40a3801a0a6c01089a50132075415e82a7014609940e08195030e05f408684ad0a96031c165848706e610fc26d8c3306220fe416f85a91b2e1172088c00d053202b404d83a70641028e010895c813300342568753001a0a6414d87c50042269415e84ad078e09bc056809b018e035405180991a16310c6658d15011d043601089468213042407780e5179104265e880e7184d0366665806b17bd031e2568acc816f11fc751409f936a04d2047c46d0ee902164ec877701722262037c1090f55014608885d48053216415c889a801b00a42a5800d004216c415e808f00a230842978d6f134a0a9c0e88ade80a3023c0cb818f00520034144806f010a0fc40b68195057a00842d881670efe2694028809f04da388421d8253196e1c9c18e81c303a210cc1ee81730e12100c2fb8a94813f003425f808f013e01bc01481670ade152c13385fb03a21ee42c784e90c2e3a6a04fc029001a00840b389a5097e023c0cb818f051201bc04282bd013e09b435381c3063a1c9a04fc00d00523b7c1f8808f032a061c04f80c70246036420380b681b30dd41f040c79dbe0fc408d8438813f026c00684bf005201bc047818f057a16c41f8854b013e10cc189811703a20b6204fc3f1018e10e411d87dc80df00a400685b1097e027c03784ec813f00a400683f10b6210cc202840b07f20a243ca82fd02b2023c0cb866716ce00840c7809f04da12d4045859d12620d6c27484bf134a05f41b883b5158a0ee42a6840f05be136c1c2862b0c4a176c69e8a370b56285a04fc195031e0fc42a0853504a6099c04f80c180a21872047c02907e2152c00682890b6209c413586e10136150429d853504a201043ee8c21151635bc520808f097e043427480c11d26048c1f282d31d35030601082bd134a16c41f880c7096a11846f486cd048e022c06082df05a60e142198625022e0d340c1832f0e12157c51340c181b20b1c194805d0696) (ReplayFast.packedGroup 6 0x44c05e40e98276125c07482f2827704ec04780b9138104ee2498495011e03a605c8498813f022c06a800d006202440978009013e03a400681a5184903a606a800d00620244097808b02a603ac06e80e90276002404f8c3b001a069204fc3f5013d04ee4a78145179630ec0e5813a828b0fd43c881530db604d209dcc3108e6311a097c4a5132a345a06ac0d50ed21d7424b894e824b0d9c6ab411f9016003c530411b929e187c4a38ae50c9e34f40d0811b0cc6255208dc9e702c627a208cc1db0625044e00682a081b30034388403d87e600f206bc2b91a59034e31e877f04fe02c41328b5c81a316bc03540cd88a20a4a00cc98d003102f613981f2812b064c04a40b588ea296a04dc36702e5025625781a68127138424a8e08810f00240bc40798de61e0c04887b480a301442d880791439014603c84cd0b62003425986bb01360d3411484f51b5211246bf81bf03a2073c2ee8ad9029e05340c38021134a1bec028896480f312cc26685b10fbe379203ac3f709ae0702038ccc30369018e4058045801e37aa01dc1490d0100c61208164804b03346378c6c802f08a40a84005992203640188c8f000a32346d686190b6e01c462a8017083e02d460b81af17ea04946298079008a324c1e88095025d005e0388c55192200ec036865517ad00160c7839500e2315401d813f191a02d45828b0701f6035c06980871ae6005c32a8167167e324c1cd8c95086200140d7814517e90016649803b00e2315409f80d300ea00c46478c8d059a02d460b804519160094049837d0bae0c2c1dc873b0df2001425c8c7102fe1cca01dcc8d185e00ec6178031191e32346d680b5182e011430c8d5b017900c60318c95192632341cd818f016a305c0688c5300f206bc5fa804503ce322c0188339192210840fc830907a6325c19281f1090e1d1469889b880c706bc5fa8063009e02d460b8c93035e2fd4031833919160df4563859c80c71b546458349016a305c0688c5300f2324c02280930ba6018c19483d30231034664881af17ea04940bd4031816a2c4c01883eb166500c6018833905a60bfc6488c931b0a07ac64a84211666325426a8395016a305c0228b0507a60dbc206811f07c205bc09d868d024a30bc08d811301a107ae19c86d483cf273c7198092835f019c6484199808e1cc20c7cbd700da324205ac07118aa02d464840f780fa00ac07b81fe80e301c464840b5825a02d20bdc07118a9035606a8d910ec50356249847a8107003c4a74045992202d40418c55025a305c06a80b5010631540968c17008a30bc0708c92808b02d40418c550caa059c09f800d025a305c0928c5300f232346498045072a234404a8c97061605ec30c85b700e6321c0c78091079620c40cc8b0b03e2253a0cccb95090232541eb8c8e831f107c09783ce82f732346d68305191e144c0f8412f801e325a04ac30903b2322c63882c9004a0df432086150b6a0aac2c282e302fe0252022cc93016a036c0418c550caa059c09f812f025a2c1c06b80d3008a005c0bd81df095a12fc64380b709fa13ac64c417b816a036c0418c55025e04b458380451926059c0068c17191a2c1464b830b001205142188c950736063c4c44145825e167c0fd833d0e1904a601f8af481b301b45eb40d583ee2f5a063c44d06a502d60338bf4810707ac0f38bd701b6035404186db018e325c1848c9301d6305c015800d1c1e02d2063c0db01aa26d4004848f0db615b40a2808303ce2f5c64986ab01d6305c015800d018e02d44a7812906ce07c40bd83af046a182206ac0d5182e03ac64940d583ce2f5c06d802b00fa003436b83f501aa192c56b87b3075a383c02a82e7192e002406c81b3129e08d40f840d581b6079c5eb800d00fa1b5c6468153192a06bc0cc830903da324464b8c93086a10941cd80d5155218840358c8881ab03544d987b3001237e44fa419980fa036c0f38bd7001a1b5c1fa8e0f033203543a7838a83ff003405a41f781da324a0f5cc9301ca30ba0f3c0ef192507965438a850b3d07060278346836b064c01e41b396620a320cdc3f50162066a05dc0bb0b4506ae006880a834f16b4266887c82cb059441e41a58ae2002415041a387a6104a0d0c97112f22f044be419f801e350a0cec00f16f506360078e348277067c0c6801a81a3034c5fb80d0826f04ec09b807f0dad004e1fa887512be34141b680128333052c35c4197804206e425380371c45058e0b18bc0832b0eec1ff83590d3506467588b9b09e504265e18649021216fc0758bc4821319245de8bbe81c7042407140bb988202ea0c7c091105501162a48045072206c41c680878a66021a0c5cc67043105e60bc8d550ff506261f6843c830f08d47598ad883071384501406f9c8a01ba0bdc54104aa1a3c10841798562203a0b9c211015f02bc6f040878a7a1504043416d89821aaa0b2c84909222112059c0b3164d058e6cb8d8e82bf153c6d741499752202a099c1b50e9104c602c805b09e900e60268191008a0bdc057803880df37fc052806e82571b2c66c4121936a0eca017c07d005d045e0d28486822b33ec23c8ca082230ad437e408f8012023a029c3e700a5043e1b288cc821716342c8858b1b55037e006880c81b3235c3c940cd87f2108a044c65105c2042a037c15b1b0a10ea01ec021007a15ac224849f1b65)))) (q (q (ReplayFast.packedGroup 6 0xc202bc083000207240ee805b1b4214b40108d7900ae2d9202dc5250a5a089c06740578a9215145b8844d134e026c010400180ae020c000854509d6017a000c0570106000408c854500b60b144d28b5480c311cc5ac405b8a8a016c1db80318c3e2daa000c5470a8a020c01885250a9214ac18983af019207440e381db146a0064000403180ae020c2a385450a5601841ea8d67018632ec063836b0061031e11e80fc8063152c2a38545006214942968c7b048a089c11282871416073c57e8181128d030e1ca85250a8a14ac0898d5700e9018608c8b6880bf187c5da40578106003c02b822316d2076c523806114d6085412240578106152400784eb176a05a411b85470a962cd402b805f101627dc5068a09056a153c3b787d50cfe02244b686c108360cb202fc54700be09644fc405f8a9205a4007854b0042011433f865108b6017c00784c30042011433f865108b205f455882df0cc209f43eb82b51081017e4b9818d12dd015e00785470a96017c271844509ba28144258021008a19fc3288661056a2ac422d8a2d0fca0b7c02b897a80bf003c2a3854b1016037c01080450cfe0224063811100be04541f480c2822b25d4270897682230084007854b10160ad41398b35044a2cdc58c40c7881a030e2a380df01860d6c06340df830627fa063c54b1016154400780210882011433e858704ba352a061c9e509c2278a041c0df018e030c2a281db16d22d6400284730105037e0ef80c681a703dc03a40c78186034c06380d5948e01b45d040c78186031c514806d1621031e2a280c7129e11cc5108a38818f030c06980c701a9034e0e981dd01a503560078af9039e2da2063c0c3018e14b4295817d01a618cc0ee8ca919f20ea442a40d3897e07a2067c2870041031e06382430a8a152c0108dc6819b090c2a585451b8d031e061852d1c49030e0e381c9062503060068d28817f003405f40bd943e18941308380817712e460740af88f20012056c4ad0bb902ae05d891d013b02741684095812a0432052c3fd1145027614081148137011404986850b8e01cc703409985be0c2a022c0090ede011204bc8c30796036203ac07516c9021e4bf895a80f700fc5a5407780ee08341098b2080ef2bac1048aee806709a42a4803280eb007453c406f801e126a00cc0d5018e142c00c8491129d014e0298cc909fe33a2029c4f909f63312028c0911211012644f82b1001a2002022c00d1d7900f60068d6280772a0453a84fd1511006e00187930036003470782f505be05e4694803b0da6202201dc1791a521b4c2ff401b9ad2000c1b385650c76165c39e40038006061404d4011839e0872001ce0f05ce0d9c0578b13013a006c0d88367155215b41b383b51c1e0d9c05782e707ea033c01e81b30006076c0ee831280070d9c0678003023a190c5898e271c1e0b9c00880af013a006c2a4856d0daa02b40bb83f905be062c3678ec5010e046c0288ebd0bfe00ea01ec2831d7e1e5c099805503c5004670782e706ce02bc589809d0092299c57080cf003606ec01e400386ce0114024856d00a6163429b858b0b020044175804f0b8a1bc4001401186ce1524700801080a70fd414b80490ada15240228617156a1e441b3868f013a160400d859502e205dc0ba81b304363bdc11380cf058101463698d288093095404d40458ca6165c18d403d8ad2033201aca7914f6167a013c027009200d4028806f009201140c9803c808b009c0248021015637fc16f8d9d0aa601146944051804e0124492854f123e014448d8e6f00890146013891f006a003c02883151241012602483bd121e00d402483bd004e003c06083150d4a2442024c035004e003c48f80530b6201244904053923e014c48d8035004e056c1f8843707f203043528e731241014e01a8051004e003c061809900930c5406040358e82009c052800d0ce201245ce81b500690126024800f123e341416f815f1bd501261e085531272341416f8044806b24d41e0891a804f3a9401380351d4a01dc0138ea5068234a40588049002500d6006857106c61bf401e82b5032601ea013c74d004e080c752807507da014c221802104e6003c01a854f0ede137c33f867d033e1944330809702d61322024c0b10091009e02980271cce00d2013c0271d4a014c03a83ed017a0f143768e9f0de902f600787c10a9e1dbc26f867f0cfa067c3c686510546025a03ac571017a014c2218027001e06b42a7876f09be39cc6f5867f0d0a1cfc33085c700ea0cc4193405388863a94007805313760fd40cb81ad09761dbc0ce867f0cfa194404b80d304ba1bf205ec07b001a0442029c4431d4a003c1f6805313ae15d46a5867f0cfa194404b825d01bd014e7528053008a065c25d405385be3a6a01ac729078a2492013cea5118a0bd4013865f10520f1437f4027918a0b9c43a80bd00a601fc16f803506d21524097858b001e00845588b31004e176c3428ea8825f02f43a388c505ea04ec0978773078a274a09dc9c3078a1d7a097c875118a014c03f82e705be00d41b485490b16003c010876f1662009c33f86510cbe202c1588ae511bd02f64658ea4813f0034402408f811e251c4a7849112b1023e06a800d00620244097808b07ea1e44074809f017a0bcc24b808e817b0fd43c88cad017a126424a89c0817b0fd43c880d50012) (q (ReplayFast.packedGroup 6 0x293c0f7803900690076530845f05be066c08f851f01160e4c013801c806b28ec0d88034803b012449c83fb003900ee01080230f0a0024022867f0ca20b7c0068ab11b39008e01180208003000405f4023800200f405f80450cfe19440048bfb0a2e011433f800905c2022400680628003010401080450cfe00240868571007600040be832d05be008a000c3f7009e04e426b823f000219646be403b821a00ec01080450cfe0ac433080090116147c0be86c103de013c1fb84d706860c5c33488a88087024401e40418042011433f86610012043401d82b10ca201042a782f11151010601d8021008a19fc08682b101b2006433086510012230c04b809115720bc4475403b8042011433f8651001a047c0be866110160434221800905da2ac2014c0291205004e058827f0c7a257c009877902ad000600080ca806b0004051403180020102015c0010b3d007e15e80ab09a601ac56583fb158500761ed8e0308550066177800d065a19c200bc00d1035003e7388e58800f0034214400180be005c2a4800101ee0c2c02f8047001e001c29285450a9214ac0f084ad039a2dac5ac83b50039000602f8047001e001c2a2854900020e5400c81e1095a07345b58b59003b02bc1974019802e0c2a000c05f002e003c00380010b36164c2cc801d00ea2a2453e803b03aa072c0f08a7114e602840f2401780be0c240038dd7001e166c29285930a8a15242cc852b008e00641ca83b5003a03dc5448a7f03ca2c3c00b401980be011c18480071bae00042cc85930a1a003c2a28549016e0cbc02581cb00a62da2007c0070002164c2cc8511001e0064003805f0a8e14a429285450a922eac02380f716ca2a0c0e58485011d006600380010b261664288800f153e00045a48007175a017c2a385250a8a14ac5d584fb170a0ed46eb846f129e011c074825e802f11bc4a7401588de2472007c05f03c22d92003c05f006a07540038017003a0e5400a800f006a017c00085470a8a15242cc854b00ba1c9c39880eb077e20844cd81e115f2026c571818102b2018403c4017802a005c01a4015800e123c01a805f0002151c29485250b2615142cc8515002a1224023808e802b072c02f4007801e00d402f8007002a072c58a8bab0a5214942a28b850912010a00ac03503c2017a003c03500be078402f80010b3615142a485990a96017400c8221003e04dc00a87310806056402b800717f1005602f854b0a9200d40e586d700fa00546bb802b0a4a14b4046823500d9007e2cc80010032088402e800f006a017c2cd85470a52164c2a2854903ca00c4323840303961ee40568c7a8033017402f859b0a4a164c2a285490b32152c00c81e5025a1b5c07b82bb0895006602f80350396003c000859b0a8e14a429285930a8a15242cc8515091200644a7843d025a007a018c00114e229d41098ad2801f00d40078030802f01cc02f400f801e2fe4007803500be005c0838076801f136c1fc805b001e1a0202dc0010b3200d402f801703aa050c003821b020e15242a58067034a020c0f0805a81071bd41e587b680cf00d4018c05f002e041c2a581e1034a2eaa00bc03500be166c00b80670116020c02e813500621b6c0f08395003a2eaa041c03500be0024023863280e707845d54067806a017c03380ff020a2dca033c01700be00d42cd85930a921664018863303c2002407b81e4806300d402f85250a5a08d45b78632802f00d403380310a92017c2cd85250a8a152c295805d026e020c09380f703c20f841d9819917562e9c00480168063019c000803101262d240398b9881372ec45d58b8907360072049c54906fa1d444844083950601de29285450a9214ac1d78730806300c42a4805f0a4a151429583af033100c602f8b7d061200c2033c59b0b2610da01ac03500be14942a285490a9614ac5b2805d0e620e541da807500fa1b5a02ec04700bd00d65b080011676136c02f859b0b2615142a485990a9601dc5b4843d18d210cc02e800707f22c94041806714ba04b40ec803515e6086c10280788107017c5b285250a9214ac340824b018a034c1da407780022cec5b084ff00ee1514007895880ef00042cc878e80bf0004116805e80db0a3c319405f80be01cc51f4061800e086a02fc001045a28ba02dc001169e2be41028b3480af000403b8a5914a2081452a404b906e20e2021c473129d007e53f847314e50006025805b008e077402b805b01b6012c00085250a5a15142a481dd008e07240e98a33000a2bcc0b0801f0086173c2f7805f16aa36f40d48a9301ea2d9403a86ad077a269202fc12904e61a4202ec0fb02022a4c5ac8b65073e01d202dc05b0096000411b85450a92077c0ee84bf095a28cc5b2805d016e0cbc3938093049501762cd85930b32039c0768a9301ea00d202dc04b03ba077c02bca3300d22b22025c5290a4a012c02d80570911016e025854516d2003c4a78061000a015e0e38a3300da2d82025c1c50a52149424485450096253c0e281db01aa015c0368a2908e628e202bcb1108e62e02025c001004e00c60078baa802f151401080a8800300c401080cd000212b4025842f00020914294852500ba005a025c0310096015c0a5814f1645015e11e82c28097012c000852903ba07142ee404b80622d542a2804a80630c04000c0570002151404181dd09d6) (ReplayFast.packedGroup 6 0x11404f8d61008b00140c4401f81c60f0c026807300f60112002c07100da014c00f800300be003400c8005005302240d1807700c60af43748b2d09a600a406b805b07f60ac406a884f06a2021a002c01900a60b9c17b806d001a165c2c680750b2a0024023801b00fe049c5a380051496087c338402d805a0f0c024405380f20c2a028c0830625007600e84e109b601c40068869018a055200ec4e30356138c270895300ae014c23c847100a21104124827309c613842ab801d0b4209d44a980670cea18c41d58027815e012200ec05308e2014427184e100de181c34a855704921104013803d003a01240578952803b1104124855706b20d1400e80bc804f35ac13d800300920e8420081d70012009c16f838a80df014c23880510882092413984e309c2155c33a895300cf02bc024836106b200f4023808500ce34641cc8c4880cf0e8c1cb8c4e80a70144220824904b6138c270855700a609e430385cb0cea1a741ab8067007a0d6402480af1ab1019e00183f500920e2c5768033018224e2029c27309c62bea028c2b509c6138426d8051128a03143d140518002254a022cc9f1a06342c63f8ccb19ee11cc55d84ff00cd01061e48050806701b400fc3f500660e34299809b002200dc0c88003008e3ac40ae813f008a00440388055062601ec00f403780660fd41c6853300aa02da019c2e7000603d401b8389002201bc184807300f601c4006812300660104063815d0262007a020c019000600441fc814300a601041a68349081e0234049809d0cf5024e15880d6811b02343e6809d0052035c18c8af6811b237c48e88e11166239418c80b480670fd400c801a800b00cc002408581f20012041cb63000901ee0e5800480f30234002407581060012039c1db000901960e78004809b0754002403782060012008c059000a01cc03c808f01120044758803700c90046002810d001a01e4047808917361654026812d001608040088d50809b01e4047808917363ac4086807100962e1c2cb8139009a021403c808f01123ac4032c0a1104d018e044881a809702242cb8096805f165c0178eac804b15641ac83ff15810056220807700921c7401e83590aba19d41708dc1099e1c52002c005019e01c403a80bb019a019402a806d002a0094025871d00c624d4248893a80c704ac053404b80e200540258075057a1ba2025c07100da1efc06680bf00ca012c03d801500aa01d466b8c571aba336461b8cdb01ca13e43ab4025802a01540498597019a0194038806d017e2534232802500f6012c66c84f919b5009606680bf129a247401284eb00c50096036805500ca01d405f80cd004a13e405340258ed21d5427c8024802b0154049807100da033400a80a901a2030c4908b2d12b60f0c35140c380aa01c403a80bb004a12444fd40a980e202fc565401580aa033403280bf0096005466f8ced19de11bc27c894c802b01c403687bf019a02fc032804b00aa024c03a80a901a2109c62c8c61184a0e7c00a40a998be029c213871c80a700fc029404b809622da03ac05500e900ee03e83b5076200ec011409784721b9203ac0bf012e034c049859700ea14cc0548eb11d5e037c0618d13019a06442ca810d0626007c0e181c70fed037e003813d02b902a60548074817701ac03a85310176043206bcaff1021035669280e5189502561e4803c8003025400040d181a20002069c6ab0001033e0b68000819b111c00040cb821e0002064c63b0001031e70f8000818b19ac00040c38d6a0002060ce7f000102fe2728000816f10b400040b38d5e0002058cd7f000102be2f98000815b07d400040a9853a0002052c1fd0001028e2c1800081430afc000409b8a4e000204bc5090001024e6a98000811f128c000408d8afe0002044c5af0001020e2be800080fb159400040798ac6000203bc5ad000101d61a7800080e70a7c000400580da001406c40718f660002037cad5000101b600084c11acd0016000800517b6036c0b6806d00de30e40738ce480df00043d98d1280db00145ed806d18b50016000800d000a316c06d8ce501ca03ac61c8c1b00fa1b5c00187b30d990016000800501b600346e1806502ba19540a1814119ce0a140dc81911d763af2032c1670001001600081670caa30e4002812d18360384672400580de00140e3806480df000406d815d028233540a18ce70caa30e413a844719ca13941ce81911d7605b4441406d81de3392035c4b700010146028880480cf19b40374063987e33c41ce8cee80c30004254849c80bf0fd43668e3f071901761e183bf1211016e1e183fb18d50166255800080af12f4000405589820002029c14f0081013e013800900a9012e02c8d708073137c06b80a51c5500761ac85590b0d006e01c8e29000d000e006800300360072001c0030f22165c31d403b828600ea001c5651ca21594092800d0f66000c00e40478012009c1c6404582861052020c3d3083900ee1e98418800f0f84003403987c6001a01ac3eb000d009e1f3800680470dbc0034021877602ca000c00d000205e200ec0011b8d00261b480068003043403880c10042011434385e90cfe18e43288009004600ec1b4800706ce0d5c08683f5003a05f4000803b0a82008c0be86791b39000601080450cfe1984011803b06d2001c2a0853d0a7214cc000810d0886))) (q (q (ReplayFast.packedGroup 5 0x310a00cc0030002201c03686f7007a006417080550ffa001405680af09b620440ca80488033002c03686f7102202bc001803d0792012400b802480030004035800480170154002c06d01b20034001800b00860012005c01b001609cc06b400b803e002c008c003003200f2005c01b003e2034139800b0022008c01f81290c5a036c1398d130052005c627402981b609cc689802901722002014cc3509f63142011c0db0016006c139801f1a26005c621401f8016036c00d827301660294758804b0075002e06d801b04e60014045800b016602942cb801f01d6038437282bd184d007e00580a50b2e02cc06d801b04e6001404586e5021201ec030881101b6022c13985970dca3ab400f80dd1012310c00e814718a1007e15e8c648017001400f88050016000c020805d1031002e001803d1022002c024401f81123a4200dc0710fd1002e31a80dd14450016001800500e20034405800b0166035c75e8e4d00361fc43f587ed1cba233a00dc003001602cc0068071000a202c06b8ebd1c9a006c40f8819119e1a5c2fa81b70fe9006e00580b3001a01c4002880b01ae3af4726801b0172294c3128d3d0c0a169413b84db022e2ea200dc00b01660122005c0050016003403880d68027000c01e400b80e20af400180db001a007c00580710026008c042801b00222e6c7588191037a3abc055401b800601c400f8013000a00340118085100a203406d8d7701c601cc02686d7110a020403f801b014613ac016401b8b2e00a400d40238006003403880db014a1654011802b136a00ba015c00300fa003406d80e305761b5a011c003001a002c5cd812d1aa20804032821c803f000c002800d100a025460f4019877e012200bc00d00e21fa405c80488027003432d8005800a01c4158884e800f01c443640058606000c01e825b000a189452980490166001c1e4881a800f000c01e809915b90016001803d000e00140598049001302e436385df01e201a40794005800600f46b08abf0092096c06d8d591b3a34f413980391c56008c01a83f90009001e001803d04b60efc1e480490166206a002c07d0242001a001c071006600640098005002e0fd401b83f90006042c20f81a300120e2c16f801f019627ec0518acb1d7a058c015800d0ce213446ac401f808a000c00b841f006e068c0238085057a01b406c80e3009e007a022c003009100de00b82bd0dd200dc00c80170006134c1ff80131d7900de00b82bd0dd2000c01b80db00be005c00c84d30786313405c884f10da004c1588afe806f005c15e86e900da2cb2019c3f5000a00cc1c5853300aa023a00bc045002e015401b830a808b) (ReplayFast.packedGroup 3 0x4e00480a28023001c058894d013614bc01882a8801301dc03c8004800f01540028027000e005c02a800500da004c1df83bb00321c72003c011000e015400b80090006001403b80c90abe09240368729002a00661c7835e8013015400280770192001c00b801300120122008c003000e01540028077000201b400b80c900221c7c024803d00130244004401180221c7a003c0710002218c001803d00aa001403b8071000e1c140aa4007802e0ad400c800705c20154002801d00ee0324038878700920e3c0108860803301c442c401780322014408808900da1bdc03880550192001400b801100a2379431b87bf15fe)) (q (ReplayFast.packedGroup 1 0x243824007800e19ea001c00309ee002a001c0070006001402c894c8007000c00480af0092015c6948011007a001c33884d1002623f449b800f12a1) (ReplayFast.packedGroup 0 0x68001000e016400280030ce2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23045 : (runProg 6 (evenMask 217) (s23045,get4 s23045 0) p23045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h104 h108 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s23045 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5343 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5858 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2413,(R (R Z6996 u28 28) u104 104),Z2413,Z2413⟩,Z3547⟩,⟨⟨(R u65 Z422 65),Z5479,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z6150 u104 104),Z1372,Z1372⟩,⟨Z2657,Z7537,Z2657,Z2657⟩,Z3860⟩,⟨⟨Z583,(R (R Z5605 u32 32) u96 96),Z583,Z583⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6404,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7785,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4794⟩,⟨⟨Z882,Z5755,Z882,Z882⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6634 u99 99) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3118 u108 108),Z5205⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),Z5970,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2459,(R Z7155 u99 99),Z2459,Z2459⟩,Z3672⟩,⟨⟨(R u78 Z477 78),(R (R (R Z5513 u32 32) u93 93) u96 96),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1443 u96 96),(R Z6220 u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u84 Z2696 84),Z7603,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3994 u93 93)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5622 u32 32) u96 96),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1899,Z6450,Z1899,Z1899⟩,⟨(R u57 Z2947 57),(R Z7839 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z910,Z5780,Z910,Z910⟩,⟨Z2202,(R Z6682 u104 104),Z2202,Z2202⟩,Z3231,(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5408 u117 117),Z141,Z141⟩,⟨(R u84 Z1215 84),(R Z6012 u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2509 57),(R Z7258 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z522,(R Z5549 u93 93),Z522,Z522⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6296,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7659,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5638 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1972 u104 104),(R Z6508 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2963 121),Z4869⟩,⟨⟨(R u84 Z998 84),Z5802,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2248,(R Z6738 u28 28),Z2248,Z2248⟩,Z3326,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5436 u32 32) u96 96),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u30 Z1305 30),Z6068,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2607,(R Z7452 u28 28),Z2607,Z2607⟩,Z3803⟩,⟨⟨Z550,(R Z5578 u93 93),Z550,Z550⟩,⟨Z1729,Z6340,Z1729,Z1729⟩,⟨Z2830,(R (R Z7753 u28 28) u99 99),Z2830,Z2830⟩,(R Z4670 u127 127)⟩,⟨⟨(R u1 Z814 1),Z5718,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2095 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57),Z4891⟩,⟨⟨(R u84 Z1016 84),(R Z5831 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2344,Z6855,Z2344,Z2344⟩,Z3441,(R (R Z5309 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5347 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5863 u117 117),Z1079,Z1079⟩,⟨Z2431,(R Z7032 u108 108),Z2431,Z2431⟩,Z3575⟩,⟨⟨Z436,Z5494,Z436,Z436⟩,⟨Z1390,Z6166,Z1390,Z1390⟩,⟨(R Z2663 u99 99),(R Z7588 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3864⟩,⟨⟨Z593,(R (R Z5610 u32 32) u96 96),Z593,Z593⟩,⟨(R u100 Z1860 100),Z6416,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2911,(R Z7791 u108 108),Z2911,Z2911⟩,Z4803⟩,⟨⟨(R u84 Z894 84),Z5759,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2171,(R Z6646 u99 99),Z2171,Z2171⟩,(R Z3123 u108 108),(R (R (R Z5222 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z5978,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7198 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z481,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z481,Z481⟩,⟨(R u30 Z1452 30),Z6244,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u100 Z2700 100),Z7621,(R u100 Z2700 100),(R u100 Z2700 100)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u78 Z685 78),(R (R Z5626 u32 32) u96 96),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6460,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z7845 u104 104) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4837 u32 32) u96 96) u127 127)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5784 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2212,(R Z6692 u108 108),Z2212,Z2212⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5415,Z247,Z247⟩,⟨(R u57 Z1239 57),Z6028,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),(R Z7276 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨Z529,(R (R Z5558 u93 93) u127 127),Z529,Z529⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7696 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4554⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2018 71),(R Z6518 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4873⟩,⟨⟨(R u84 Z1003 84),(R Z5807 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2255,Z6755,Z2255,Z2255⟩,Z3337,Z5292⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5440 u32 32) u96 96),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1328,Z6092,Z1328,Z1328⟩,⟨Z2612,(R Z7481 u104 104),Z2612,Z2612⟩,Z3823⟩,⟨⟨Z557,(R (R Z5582 u93 93) u117 117),Z557,Z557⟩,⟨(R u100 Z1741 100),Z6352,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2858,(R (R Z7762 u28 28) u104 104),Z2858,Z2858⟩,Z4774⟩,⟨⟨(R u1 Z827 1),Z5740,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2115 121),(R Z6562 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3058 121),Z4895⟩,⟨⟨(R u84 Z1020 84),(R Z5837 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u126 Z2382 126),(R (R Z6874 u104 104) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3489,(R (R Z5314 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1087 30),(R Z5867 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2440,Z7050,Z2440,Z2440⟩,Z3633⟩,⟨⟨Z456,Z5500,Z456,Z456⟩,⟨(R u84 Z1422 84),Z6192,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2667,(R (R Z7592 u28 28) u104 104),Z2667,Z2667⟩,Z3880⟩,⟨⟨(R Z597 u108 108),(R (R Z5614 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),(R Z6430 u104 104),(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨(R Z2928 u104 104),(R Z7813 u108 108),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4820 u93 93)⟩,⟨⟨(R u84 Z902 84),Z5771,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2187,(R Z6654 u104 104),Z2187,Z2187⟩,(R u126 Z3198 126),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z5988,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2490,(R Z7223 u108 108),Z2490,Z2490⟩,Z3718⟩,⟨⟨(R u78 Z485 78),(R Z5535 u93 93),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6260,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2704 100),(R Z7629 u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u78 Z696 78),(R (R Z5630 u32 32) u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1925,(R Z6476 u104 104),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z7852,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4861⟩,⟨⟨(R u84 Z945 84),(R Z5788 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6702,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u126 Z3304 126),Z5268⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5422 u93 93),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),Z6046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2548 121),(R Z7289 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z540,(R (R Z5565 u93 93) u127 127),Z540,Z540⟩,⟨(R u1 Z1675 1),(R Z6324 u99 99),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2813 126),(R Z7728 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4590⟩,⟨⟨Z754,(R (R (R Z5646 u32 32) u96 96) u127 127),Z754,Z754⟩,⟨Z2044,Z6528,Z2044,Z2044⟩,(R u57 Z3020 57),(R Z4882 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z5812 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2267 u36 36),Z6784,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3375,Z5300⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5459,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R Z1340 u94 94),Z6114,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2620,(R Z7491 u28 28),Z2620,Z2620⟩,Z3830⟩,⟨⟨(R Z569 u28 28),(R (R Z5586 u93 93) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1750 100),Z6360,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7767 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5745,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071,(R Z4899 u117 117)⟩,⟨⟨Z1032,Z5845,Z1032,Z1032⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6896 u104 104),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3500,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),(R Z5872 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2451 u127 127),(R Z7128 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩,⟨⟨Z470,(R Z5508 u127 127),Z470,Z470⟩,⟨(R u84 Z1434 84),(R Z6208 u99 99),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7596 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3884⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R Z5618 u32 32) u96 96),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1879,Z6442,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z7828 u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R u84 Z906 84),Z5776,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2193,(R (R Z6674 u104 104) u108 108),Z2193,Z2193⟩,(R u126 Z3204 126),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,Z5403,Z87,Z87⟩,⟨(R u8 Z1198 8),(R Z6002 u99 99),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R Z2504 u104 104),(R (R Z7252 u28 28) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3735⟩,⟨⟨Z503,(R Z5544 u93 93),Z503,Z503⟩,⟨Z1566,(R Z6280 u108 108),Z1566,Z1566⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7643 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1957,Z6492,Z1957,Z1957⟩,(R u121 Z2959 121),Z4865⟩,⟨⟨(R u84 Z952 84),Z5797,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2241 u99 99),Z6713,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3322,Z5277⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5432 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1282 u93 93),Z6058,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7446 u28 28) u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3784⟩,⟨⟨Z545,(R (R Z5573 u93 93) u117 117),Z545,Z545⟩,⟨(R u65 Z1703 65),(R Z6332 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u117 117),(R Z7739 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4630⟩,⟨⟨(R u78 Z788 78),(R (R Z5650 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u57 Z2086 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3030 57),Z4887⟩,⟨⟨(R u84 Z1012 84),(R Z5816 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427,Z5305⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5469 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z6130 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2632,(R Z7522 u28 28),Z2632,Z2632⟩,Z3840⟩,⟨⟨Z575,(R (R Z5601 u32 32) u96 96),Z575,Z575⟩,⟨(R u100 Z1754 100),Z6394,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2884,(R Z7779 u99 99),Z2884,Z2884⟩,Z4789⟩,⟨⟨(R u65 Z856 65),Z5750,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2138,Z6596,Z2138,Z2138⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5854,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,Z3506,(R Z5337 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5344 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5859 u117 117) u127 127),Z1076,Z1076⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z6997 u28 28) u108 108),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3564⟩,⟨⟨(R u65 Z424 65),(R Z5480 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z6154 u108 108),Z1373,Z1373⟩,⟨(R Z2660 u99 99),Z7538,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3861⟩,⟨⟨Z584,(R (R (R Z5607 u32 32) u96 96) u127 127),Z584,Z584⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6408,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7787 u104 104) u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4796⟩,⟨⟨(R Z885 u20 20),Z5756,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2160 u58 58),(R (R Z6636 u99 99) u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3119,Z5206⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5381 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),Z5972,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2461,(R Z7167 u108 108),Z2461,Z2461⟩,Z3690⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1448 30),Z6224,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2697,Z7604,Z2697,Z2697⟩,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u78 Z679 78),(R (R Z5623 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1902,Z6452,Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7842,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4834 u32 32) u96 96) u117 117)⟩,⟨⟨Z915,Z5781,Z915,Z915⟩,⟨Z2204,(R Z6684 u104 104),Z2204,Z2204⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z5409,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z1221 84),(R Z6016 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2512 57),(R Z7261 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨Z523,(R (R Z5550 u93 93) u127 127),Z523,Z523⟩,⟨(R (R Z1604 u96 96) u127 127),Z6300,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2732,(R Z7688 u28 28),Z2732,Z2732⟩,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1974 u104 104),Z6512,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2964 121),Z4870⟩,⟨⟨(R u84 Z999 84),(R Z5803 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2249,(R Z6744 u108 108),Z2249,Z2249⟩,Z3331,Z5287⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z5437 u32 32) u96 96),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6076 u99 99),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2608,(R Z7456 u104 104),Z2608,Z2608⟩,Z3805⟩,⟨⟨Z551,(R Z5579 u93 93),Z551,Z551⟩,⟨(R Z1736 u36 36),Z6342,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2836,(R (R Z7755 u28 28) u108 108),Z2836,Z2836⟩,Z4722⟩,⟨⟨(R u1 Z817 1),(R Z5721 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2097 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3046 121),Z4892⟩,⟨⟨(R u84 Z1017 84),(R Z5832 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2346,(R (R Z6865 u99 99) u108 108),Z2346,Z2346⟩,Z3443,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1081 30),(R Z5864 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2432,Z7038,Z2432,Z2432⟩,Z3579⟩,⟨⟨Z440,(R Z5495 u117 117),Z440,Z440⟩,⟨Z1391,Z6172,Z1391,Z1391⟩,⟨(R Z2664 u99 99),(R Z7589 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3866⟩,⟨⟨(R Z594 u108 108),(R (R Z5611 u32 32) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R Z6422 u99 99),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108)⟩,⟨(R Z2925 u104 104),(R Z7792 u108 108),(R Z2925 u104 104),(R Z2925 u104 104)⟩,Z4804⟩,⟨⟨Z895,(R Z5760 u127 127),Z895,Z895⟩,⟨(R Z2183 u108 108),(R Z6648 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5388,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),Z5980,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7205 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z482,(R (R (R Z5518 u32 32) u93 93) u96 96),Z482,Z482⟩,⟨(R u30 Z1455 30),Z6248,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u84 Z2701 84),Z7622,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4278⟩,⟨⟨(R u78 Z687 78),(R (R Z5627 u32 32) u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6464,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R Z7846 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4855 u117 117)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5785 u117 117) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2215,(R Z6694 u108 108),Z2215,Z2215⟩,(R Z3237 u61 61),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z5416 u127 127),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨(R u57 Z1242 57),Z6036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),(R Z7284 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨Z531,(R Z5559 u93 93),Z531,Z531⟩,⟨(R u1 Z1666 1),(R Z6312 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7701 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4562⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2019 71),(R Z6520 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2998 121) 126),Z4874⟩,⟨⟨(R u84 Z1004 84),Z5808,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2258,(R Z6760 u108 108),Z2258,Z2258⟩,Z3339,Z5293⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5441 u32 32) u96 96),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1336 u94 94),Z6094,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2613,(R Z7483 u108 108),Z2613,Z2613⟩,Z3826⟩,⟨⟨Z559,(R (R (R Z5583 u93 93) u117 117) u127 127),Z559,Z559⟩,⟨Z1743,Z6354,Z1743,Z1743⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7763 u28 28) u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4775⟩,⟨⟨(R u1 Z828 1),Z5741,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u121 Z2117 121),(R Z6566 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121),Z4896⟩,⟨⟨(R u84 Z1021 84),(R Z5839 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6878 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3491,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5868 u127 127),Z1088,Z1088⟩,⟨(R Z2448 u127 127),(R Z7072 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3642⟩,⟨⟨(R Z462 u14 14),(R Z5502 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1423,(R Z6194 u28 28),Z1423,Z1423⟩,⟨Z2668,(R (R Z7593 u28 28) u108 108),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R Z598 u108 108),(R (R Z5615 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R Z6432 u104 104),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108)⟩,⟨(R Z2929 u104 104),(R Z7821 u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩,(R Z4824 u93 93)⟩,⟨⟨(R u84 Z903 84),Z5772,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2188 u108 108),(R Z6656 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3200 126),(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5396 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z5990 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7238 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3719⟩,⟨⟨Z486,(R Z5537 u93 93),Z486,Z486⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6268 u99 99),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u84 Z2705 84),Z7630,(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R Z4386 u93 93)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5631 u32 32) u96 96) u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1928,Z6484,Z1928,Z1928⟩,(R u121 Z2956 121),Z4862⟩,⟨⟨(R u84 Z947 84),Z5789,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2238 u108 108),Z6708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3315 u96 96) u127 127),Z5270⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5423 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1271 121),Z6052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2556 u117 117),(R Z7322 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3778⟩,⟨⟨Z541,(R Z5566 u93 93),Z541,Z541⟩,⟨(R u65 Z1692 65),Z6326,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),(R Z7729 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4594⟩,⟨⟨Z758,(R (R (R Z5647 u32 32) u96 96) u117 117),Z758,Z758⟩,⟨(R u8 Z2046 8),Z6532,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u57 Z3021 57),Z4883⟩,⟨⟨(R u84 Z1009 84),(R (R Z5813 u117 117) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2295,(R Z6788 u104 104),Z2295,Z2295⟩,Z3412,Z5301⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5460 u117 117),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨Z2623,Z7492,Z2623,Z2623⟩,Z3833⟩,⟨⟨(R Z570 u28 28),(R (R Z5598 u32 32) u96 96),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u100 Z1751 100),(R Z6362 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2876 u127 127),(R Z7769 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4782⟩,⟨⟨(R u65 Z849 65),(R Z5746 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2125 121),(R Z6584 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨Z1041,Z5850,Z1041,Z1041⟩,⟨(R u126 Z2391 126),(R Z6955 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501,(R (R (R Z5327 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1124 u94 94),Z5956,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2452 u127 127),(R (R Z7132 u28 28) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1435 84),Z6212,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7597,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3885⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u15 15),(R (R Z5619 u32 32) u96 96),(R (R (R Z623 u5 5) u14 14) u15 15),(R (R (R Z623 u5 5) u14 14) u15 15)⟩,⟨Z1888,Z6444,Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R (R Z7829 u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4830 u32 32) u96 96)⟩,⟨⟨Z907,Z5777,Z907,Z907⟩,⟨Z2194,(R (R Z6676 u104 104) u108 108),Z2194,Z2194⟩,(R u126 Z3205 126),(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5405,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R Z6004 u99 99),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7253 u28 28) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3738⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5546 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z6284,(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R u100 Z2709 100),(R (R Z7648 u28 28) u108 108),(R u100 Z2709 100),(R u100 Z2709 100)⟩,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5635 u32 32) u96 96),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1960,(R Z6494 u28 28),Z1960,Z1960⟩,(R u121 Z2960 121),Z4866⟩,⟨⟨Z958,Z5799,Z958,Z958⟩,⟨Z2243,(R Z6727 u108 108),Z2243,Z2243⟩,Z3323,Z5278⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5433 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,Z6060,Z1288,Z1288⟩,⟨(R Z2584 u58 58),(R (R Z7448 u28 28) u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3789⟩,⟨⟨Z546,(R Z5574 u93 93),Z546,Z546⟩,⟨(R u65 Z1704 65),(R Z6334 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7740 u28 28),Z2825,Z2825⟩,Z4642⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u57 Z2089 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3031 57),(R Z4888 u127 127)⟩,⟨⟨(R u84 Z1013 84),Z5821,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6843 u28 28) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5471,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z6132 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2634,(R (R Z7527 u28 28) u108 108),Z2634,Z2634⟩,Z3854⟩,⟨⟨Z577,(R (R Z5602 u32 32) u96 96),Z577,Z577⟩,⟨Z1755,Z6396,Z1755,Z1755⟩,⟨Z2885,(R Z7780 u99 99),Z2885,Z2885⟩,Z4790⟩,⟨⟨Z859,(R Z5751 u127 127),Z859,Z859⟩,⟨Z2140,Z6600,Z2140,Z2140⟩,Z3102,Z5198⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5855,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2402,(R Z6987 u104 104),Z2402,Z2402⟩,Z3519,(R Z5338 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5345 u32 32) u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1077,(R Z5861 u127 127),Z1077,Z1077⟩,⟨Z2428,(R Z7005 u108 108),Z2428,Z2428⟩,Z3572⟩,⟨⟨(R u65 Z427 65),Z5483,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6162,Z1388,Z1388⟩,⟨Z2661,(R Z7562 u108 108),Z2661,Z2661⟩,Z3862⟩,⟨⟨Z586,(R (R Z5608 u32 32) u96 96),Z586,Z586⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z6410 u28 28),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7788 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4797⟩,⟨⟨(R u84 Z891 84),(R Z5757 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6638 u99 99) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3120 u108 108),(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),Z5974,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2463,(R Z7192 u28 28),Z2463,Z2463⟩,Z3707⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u30 Z1449 30),Z6232,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2698 100),(R Z7612 u99 99),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z4014⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1919 u69 69),(R Z6454 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2949 121),(R (R Z7843 u104 104) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z917,(R Z5782 u127 127),Z917,Z917⟩,⟨Z2207,(R Z6688 u104 104),Z2207,Z2207⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5410,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1232 u72 72) u96 96),Z6020,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u57 Z2518 57),Z7262,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨Z525,(R Z5551 u93 93),Z525,Z525⟩,⟨(R (R Z1605 u93 93) u127 127),Z6304,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2735,(R (R Z7692 u28 28) u104 104),Z2735,Z2735⟩,(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z5640 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1975,(R Z6514 u104 104),Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126),Z4871⟩,⟨⟨(R u84 Z1001 84),Z5804,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2252,Z6749,Z2252,Z2252⟩,Z3333,Z5290⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z5438 u32 32) u96 96),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1316,Z6080,Z1316,Z1316⟩,⟨Z2610,(R Z7457 u108 108),Z2610,Z2610⟩,Z3806⟩,⟨⟨Z553,(R (R Z5580 u93 93) u127 127),Z553,Z553⟩,⟨(R u100 Z1739 100),Z6344,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2848 u23 23) u39 39),(R (R (R Z7759 u28 28) u104 104) u108 108),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4730 u127 127)⟩,⟨⟨(R u1 Z823 1),Z5723,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2099 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3047 121),(R Z4893 u127 127)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5834 u117 117) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u126 Z2377 126),(R Z6866 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445,(R Z5311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5349 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z5865 u117 117) u127 127),Z1082,Z1082⟩,⟨Z2434,(R Z7043 u28 28),Z2434,Z2434⟩,Z3610⟩,⟨⟨Z444,Z5496,Z444,Z444⟩,⟨Z1392,Z6176,Z1392,Z1392⟩,⟨(R Z2665 u99 99),(R (R Z7590 u28 28) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3868⟩,⟨⟨(R Z595 u108 108),(R (R Z5612 u32 32) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),(R Z6424 u99 99),(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108)⟩,⟨Z2926,(R Z7793 u108 108),Z2926,Z2926⟩,Z4811⟩,⟨⟨Z897,Z5768,Z897,Z897⟩,⟨(R Z2185 u108 108),(R Z6650 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3195 126),(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z5984,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7211 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u78 Z483 78),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1458,Z6252,Z1458,Z1458⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7627 u108 108),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z4306⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6468 u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z7849 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4857⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5786,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2228,(R Z6698 u108 108),Z2228,Z2228⟩,(R u126 Z3301 126),(R (R (R Z5246 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5417 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u57 Z1248 57),Z6040,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),(R Z7287 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z535,(R Z5561 u93 93),Z535,Z535⟩,⟨(R u1 Z1672 1),Z6316,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),Z7704,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4582⟩,⟨⟨(R u71 Z749 71),(R (R Z5644 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),Z6524,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018,(R Z4875 u127 127)⟩,⟨⟨(R u84 Z1006 84),Z5809,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2261,Z6761,Z2261,Z2261⟩,Z3341,Z5296⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R Z1337 u94 94),Z6100,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2616,(R Z7484 u108 108),Z2616,Z2616⟩,Z3827⟩,⟨⟨Z561,(R Z5584 u93 93),Z561,Z561⟩,⟨Z1746,Z6356,Z1746,Z1746⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7764 u28 28) u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4776⟩,⟨⟨(R u65 Z843 65),(R Z5743 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3060 121),(R Z4897 u127 127)⟩,⟨⟨(R u84 Z1022 84),Z5841,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u126 Z2386 126),Z6890,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3495,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z5869 u117 117),Z1105,Z1105⟩,⟨Z2449,(R Z7078 u108 108),Z2449,Z2449⟩,Z3644⟩,⟨⟨(R Z465 u14 14),Z5506,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1428 84),(R Z6196 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2671,(R Z7594 u28 28),Z2671,Z2671⟩,Z3882⟩,⟨⟨Z599,(R (R (R Z5616 u32 32) u96 96) u127 127),Z599,Z599⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6434 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2930 u104 104),(R Z7822 u99 99),(R Z2930 u104 104),(R Z2930 u104 104)⟩,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u84 Z904 84),Z5774,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,(R u126 Z3201 126),(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5398,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z5992 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7244 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3722⟩,⟨⟨Z490,(R (R Z5538 u93 93) u117 117),Z490,Z490⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6272,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2706 100),Z7631,(R u100 Z2706 100),(R u100 Z2706 100)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5632 u32 32) u96 96),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6486,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2957 121),Z4863⟩,⟨⟨(R u84 Z948 84),Z5794,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6710,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3319,Z5275⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5426 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z6054,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2576,(R Z7413 u28 28),Z2576,Z2576⟩,Z3780⟩,⟨⟨Z543,(R (R Z5568 u93 93) u117 117),Z543,Z543⟩,⟨(R u65 Z1694 65),Z6328,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),(R (R Z7736 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4614⟩,⟨⟨(R u8 Z776 8),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u8 Z776 8),(R u8 Z776 8)⟩,⟨(R (R Z2051 u36 36) u39 39),(R Z6534 u28 28),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,(R u57 Z3022 57),Z4884⟩,⟨⟨(R u84 Z1010 84),Z5814,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2306,(R Z6789 u108 108),Z2306,Z2306⟩,Z3413,(R Z5303 u117 117)⟩⟩,⟨⟨⟨Z387,(R Z5463 u127 127),Z387,Z387⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨Z2625,(R Z7508 u108 108),Z2625,Z2625⟩,Z3835⟩,⟨⟨Z573,(R (R Z5599 u32 32) u96 96),Z573,Z573⟩,⟨(R u100 Z1752 100),(R Z6364 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7775,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5747 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2126 121),(R Z6588 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4901⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5852 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6961 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3503,(R Z5330 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5377,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5964,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2453 u127 127),(R (R Z7133 u28 28) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3651⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1436,(R Z6216 u104 104),Z1436,Z1436⟩,⟨Z2693,(R Z7598 u99 99),Z2693,Z2693⟩,Z3886⟩,⟨⟨(R u78 Z629 78),(R (R Z5620 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6446,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z2945 57),(R Z7830 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4831 u32 32) u96 96)⟩,⟨⟨Z908,(R Z5778 u127 127),Z908,Z908⟩,⟨Z2196,(R Z6678 u104 104),Z2196,Z2196⟩,(R u126 Z3207 126),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5406,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1209 84),Z6008,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z7255 u28 28),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3739⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5547 u93 93) u117 117),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6288,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u84 Z2710 84),(R Z7656 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),(R (R Z5636 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1969,(R Z6496 u28 28),Z1969,Z1969⟩,(R u121 Z2961 121),(R Z4867 u127 127)⟩,⟨⟨Z969,Z5800,Z969,Z969⟩,⟨Z2245,Z6731,Z2245,Z2245⟩,Z3324,Z5280⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5434 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1293 30),(R Z6062 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7449 u28 28) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3800⟩,⟨⟨Z547,(R Z5575 u93 93),Z547,Z547⟩,⟨(R Z1706 u99 99),(R Z6336 u108 108),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2826,(R (R Z7744 u28 28) u108 108),Z2826,Z2826⟩,(R Z4646 u127 127)⟩,⟨⟨(R (R Z809 u72 72) u96 96),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z809 u72 72) u96 96),(R (R Z809 u72 72) u96 96)⟩,⟨(R u57 Z2091 57),(R Z6546 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3032 57),Z4889⟩,⟨⟨(R u84 Z1014 84),(R Z5828 u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2336,(R (R Z6844 u28 28) u108 108),Z2336,Z2336⟩,Z3430,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5473,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),Z6138,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2646,(R Z7532 u99 99),Z2646,Z2646⟩,Z3858⟩,⟨⟨Z578,(R (R Z5603 u32 32) u96 96),Z578,Z578⟩,⟨Z1758,Z6398,Z1758,Z1758⟩,⟨Z2888,(R Z7781 u99 99),Z2888,Z2888⟩,Z4792⟩,⟨⟨Z864,(R Z5752 u127 127),Z864,Z864⟩,⟨Z2151,(R Z6614 u108 108),Z2151,Z2151⟩,Z3104,Z5201⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5856 u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2404,(R Z6988 u108 108),Z2404,Z2404⟩,Z3522,(R (R Z5341 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5346 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1078 30),(R Z5862 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2429,Z7008,Z2429,Z2429⟩,Z3574⟩,⟨⟨(R u65 Z428 65),Z5488,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6164,Z1389,Z1389⟩,⟨(R Z2662 u99 99),(R Z7578 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3863⟩,⟨⟨Z589,(R (R Z5609 u32 32) u96 96),Z589,Z589⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6412 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7790 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u84 Z892 84),Z5758,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6644 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z3121 u108 108),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5383,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),Z5976,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2472,Z7193,Z2472,Z2472⟩,Z3708⟩,⟨⟨Z480,(R (R (R Z5516 u32 32) u93 93) u96 96),Z480,Z480⟩,⟨(R u30 Z1450 30),Z6236,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u84 Z2699 84),(R Z7615 u99 99),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4042⟩,⟨⟨(R u78 Z683 78),(R (R Z5625 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6456 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R (R Z7844 u104 104) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4836 u32 32) u96 96)⟩,⟨⟨Z932,(R Z5783 u117 117),Z932,Z932⟩,⟨Z2210,(R Z6690 u108 108),Z2210,Z2210⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5243 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5411 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1235,Z6022,Z1235,Z1235⟩,⟨(R u57 Z2524 57),(R (R Z7274 u99 99) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3759⟩,⟨⟨Z526,(R Z5553 u93 93),Z526,Z526⟩,⟨Z1659,Z6308,Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7693 u28 28) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4546⟩,⟨⟨(R u71 Z745 71),(R (R Z5641 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1976 u104 104),(R Z6516 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4872 u117 117)⟩,⟨⟨(R u84 Z1002 84),Z5805,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2254,(R Z6754 u28 28),Z2254,Z2254⟩,Z3335,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1322,(R Z6084 u104 104),Z1322,Z1322⟩,⟨Z2611,Z7458,Z2611,Z2611⟩,Z3821⟩,⟨⟨Z555,(R (R Z5581 u93 93) u117 117),Z555,Z555⟩,⟨(R u100 Z1740 100),Z6348,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2857,(R (R Z7760 u28 28) u104 104),Z2857,Z2857⟩,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u1 Z825 1),Z5738,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2112 121),(R Z6560 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3048 121),(R Z4894 u117 117)⟩,⟨⟨(R u84 Z1019 84),Z5835,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u126 Z2380 126),(R Z6870 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449,(R Z5312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5350 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1084 30),Z5866,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2438,(R Z7049 u108 108),Z2438,Z2438⟩,Z3613⟩,⟨⟨Z455,(R Z5499 u117 117),Z455,Z455⟩,⟨Z1393,Z6188,Z1393,Z1393⟩,⟨Z2666,(R Z7591 u28 28),Z2666,Z2666⟩,Z3875⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),Z6428,(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨(R Z2927 u104 104),Z7796,(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R (R (R Z4813 u32 32) u93 93) u96 96)⟩,⟨⟨(R u84 Z901 84),Z5769,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2186 u108 108),(R Z6652 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3197 126),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5394,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z5986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7217 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u78 Z484 78),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1461,(R Z6256 u28 28),Z1461,Z1461⟩,⟨Z2703,(R Z7628 u108 108),Z2703,Z2703⟩,(R Z4310 u127 127)⟩,⟨⟨(R u78 Z693 78),(R (R Z5629 u32 32) u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1924,Z6472,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z7851 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4859⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5787 u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6700 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u126 Z3302 126),Z5266⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1265 121),Z6044,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2547 121),(R Z7288 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z538,(R (R Z5562 u93 93) u117 117),Z538,Z538⟩,⟨(R u1 Z1674 1),(R Z6322 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2812 126),(R (R Z7723 u104 104) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4586 u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5645 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6526,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u57 Z3019 57),Z4876⟩,⟨⟨(R u84 Z1007 84),(R Z5810 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2263 u36 36),(R Z6783 u28 28),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3351,Z5298⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z5455,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R Z1339 u94 94),Z6112,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2619,Z7486,Z2619,Z2619⟩,Z3829⟩,⟨⟨Z564,(R (R Z5585 u93 93) u127 127),Z564,Z564⟩,⟨(R u100 Z1749 100),Z6358,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2874 u117 117),(R (R Z7765 u28 28) u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4777⟩,⟨⟨(R u65 Z845 65),Z5744,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2121 121),(R Z6576 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3069 u127 127),(R Z4898 u117 117)⟩,⟨⟨Z1023,(R Z5842 u127 127),Z1023,Z1023⟩,⟨(R u126 Z2388 126),(R Z6891 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5372 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5871 u117 117) u127 127),Z1114,Z1114⟩,⟨(R Z2450 u127 127),(R Z7097 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3645⟩,⟨⟨(R u78 Z467 78),(R Z5507 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1429 84),Z6200,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2677,(R Z7595 u28 28),Z2677,Z2677⟩,Z3883⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R (R Z5617 u32 32) u96 96),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R (R Z7827 u99 99) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u84 Z905 84),(R Z5775 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2191,Z6672,Z2191,Z2191⟩,(R u126 Z3202 126),(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5401,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5996,Z1182,Z1182⟩,⟨(R Z2503 u108 108),(R Z7248 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3729⟩,⟨⟨Z493,(R (R Z5541 u93 93) u127 127),Z493,Z493⟩,⟨Z1553,(R Z6276 u104 104),Z1553,Z1553⟩,⟨(R u84 Z2707 84),(R Z7639 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5633 u32 32) u96 96),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6488,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2958 121),(R Z4864 u117 117)⟩,⟨⟨(R u84 Z950 84),Z5796,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6712,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3320,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5427 u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6056,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7444 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z544,(R Z5572 u93 93),Z544,Z544⟩,⟨(R u65 Z1695 65),(R Z6330 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),(R (R Z7737 u28 28) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4618 u127 127)⟩,⟨⟨(R u78 Z785 78),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z2083,(R Z6536 u28 28),Z2083,Z2083⟩,(R u57 Z3029 57),Z4886⟩,⟨⟨(R u84 Z1011 84),(R Z5815 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,Z3417,Z5304⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5464,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),Z6128,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2626,(R Z7518 u108 108),Z2626,Z2626⟩,Z3837⟩,⟨⟨Z574,(R (R Z5600 u32 32) u96 96),Z574,Z574⟩,⟨(R u100 Z1753 100),Z6380,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2878,(R (R Z7778 u99 99) u108 108),Z2878,Z2878⟩,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5749 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2128 121),Z6592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4903 u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5853 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6978 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3505,(R Z5335 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5379,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5968,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2454,(R Z7141 u108 108),Z2454,Z2454⟩,Z3663⟩,⟨⟨Z476,(R (R (R Z5512 u32 32) u93 93) u96 96),Z476,Z476⟩,⟨(R u84 Z1440 84),(R Z6218 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u100 Z2695 100),(R Z7601 u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3986⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1898,Z6448,Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z7831 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z909,(R Z5779 u117 117),Z909,Z909⟩,⟨Z2198,(R Z6680 u104 104),Z2198,Z2198⟩,(R u126 (R Z3210 u94 94) 126),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5407 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1212,(R Z6010 u104 104),Z1212,Z1212⟩,⟨Z2507,(R Z7256 u28 28),Z2507,Z2507⟩,Z3752⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5548 u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6292,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7658,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1971 u104 104),Z6500,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2962 121),Z4868⟩,⟨⟨(R u84 Z997 84),(R Z5801 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2246,Z6733,Z2246,Z2246⟩,Z3325,Z5283⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R Z5435 u32 32) u96 96),(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1296,(R Z6064 u28 28),Z1296,Z1296⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7451 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z548,(R (R Z5577 u93 93) u117 117),Z548,Z548⟩,⟨Z1712,Z6338,Z1712,Z1712⟩,⟨Z2827,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2827,Z2827⟩,Z4666⟩,⟨⟨Z811,Z5717,Z811,Z811⟩,⟨(R u57 Z2093 57),(R Z6548 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3033 57),(R Z4890 u117 117)⟩,⟨⟨(R u84 Z1015 84),Z5829,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2342,(R Z6852 u108 108),Z2342,Z2342⟩,Z3433,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5476,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R Z6142 u99 99),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2652,(R Z7535 u108 108),Z2652,Z2652⟩,Z3859⟩,⟨⟨Z580,(R (R (R Z5604 u32 32) u96 96) u117 117),Z580,Z580⟩,⟨Z1763,Z6400,Z1763,Z1763⟩,⟨Z2897,(R Z7783 u108 108),Z2897,Z2897⟩,Z4793⟩,⟨⟨Z873,Z5754,Z873,Z873⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6632 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3115,Z5203⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5857 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2407,(R Z6992 u28 28),Z2407,Z2407⟩,Z3545,(R (R Z5342 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23045 ok23045)
