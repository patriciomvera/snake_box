import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s42371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 1071984264730230806) (lf 57349)) (node (lf 87046201075363972919820304) (lf 1035944471588290644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 918833285802065972) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401054597152) (lf 1103500669115629636) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 106507) (lf 3440993) (lf 1044931881579446308) (lf 106507)) (node (lf 11745435815) (lf 6641584557038233780252) (lf 11745435815) (lf 11745435815)) (node (lf 5973254153) (lf 8855355995265201438784) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 128651921014795) (lf 7969885257028256448574) (lf 5436219409)) (node (lf 130304007577765) (lf 9150666010240467468316) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 8634112170965712289876) (lf 14966989007) (lf 14966989007)) (node (lf 132506789224625) (lf 6051252709085342334988) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563844233) (lf 918833285130780683) (lf 14563844233) (lf 14563844233)) (node (lf 3959857203) (lf 9150666016837537234984) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1103489670241091596) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 6272613642368306118676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597573) (lf 3440955) (lf 7969876230037792391194) (lf 1597573)) (node (lf 15101075617) (lf 126452897726550) (lf 15101075617) (lf 15101075617)) (node (lf 12953452704) (lf 1035926877187522612) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 1103512765085892696) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3441003) (lf 7305793449980110340134) (lf 95118293082253)) (node (lf 10920688686960707141640) (lf 9150359765465805717532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13893198019) (lf 8486511185782886891584) (lf 13893198019) (lf 13893198019)) (node (lf 1071985919098699946) (lf 7305793433487435923464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570224147) (lf 1116978478823964700) (lf 1071984267817238596) (lf 5570224147)) (node (lf 4228243495) (lf 8486313014205142695976) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395921) (lf 1080990361923141718) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 1044925282898968588) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 1116991672695062580) (lf 12550660251) (lf 12550660251)) (node (lf 134152566751396) (lf 8265006130714777223212) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 1103503964429336596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 8781442893991406600212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 7453250305681208459296) (lf 1409392645)) (node (lf 15235113123) (lf 1080987064931844192) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 8855491096656953032756) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 5903624711100845686792) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253963) (lf 3391859) (lf 7969786166841337839658) (lf 253963)) (node (lf 1044931881915941000) (lf 864776896133988380) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121510062301387) (lf 8855392030659290234956) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 8191327221019652587528) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836931262867980292) (lf 1035920282600914984) (lf 1044957172897398858) (lf 10182836931262867980292)) (node (lf 62125695672361) (lf 7822338313941447966760) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670224) (lf 1117019159478976612) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 7453277316283856453644) (lf 2023543) (lf 2023543))) (node (node (lf 720662262378037388) (lf 105559827677191) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107989973884518550) (lf 8855392013067104190508) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122060556288154) (lf 1103496268653133856) (lf 122060556288154) (lf 122060556288154)) (node (lf 3195163) (lf 7969714098252183502870) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3375445) (lf 8781587015776552484896) (lf 1105927)) (node (lf 99517145063557) (lf 136348770959460) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912925767) (lf 102261292974138) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394310) (lf 7231844327605877866504) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 3441021) (lf 7305793455477668479024) (lf 1433735)) (node (lf 8633913990596238000266) (lf 1008892084881113116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 9150666036628746534988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 1252017190627065862) (lf 94567328825388) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97318390276241) (lf 1035920280117755944) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974708232082422267924) (lf 1103486371437723656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905708437720) (lf 1044946173620207628) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829787) (lf 112156897542155) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 8855491092258906521644) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 1103489672254357546) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 7969786155846221561878) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 7231844337501482516506) (lf 548871)) (node (lf 106113677910173) (lf 1053958868151468043) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144299262110) (lf 8633995059783214399540) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 1103496271203270726) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155211) (lf 3391845) (lf 8191237164420267802660) (lf 1155211)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477229061658427400) (lf 954868680830386240) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1630361895557480490) (lf 1044928581165465608) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 1008892087498440732) (lf 7969885260326791331908) (lf 14026940557)) (node (lf 1062946280693907620) (lf 7822194198753371848744) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 9150639019429028773972) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367650955440) (lf 7305631306099873546252) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118757994446996) (lf 98965375336500) (lf 118757994446996) (lf 118757994446996)) (node (lf 12148170899) (lf 810742496698466348) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1103503963892465676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 8191075026037589147668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3162431) (lf 8781559990880253329434) (lf 1204363)) (node (lf 2617548835) (lf 131950724382806) (lf 2617548835) (lf 2617548835)) (node (lf 6644342851) (lf 1008905279289163828) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 3162479) (lf 7969885243834116915238) (lf 112710479093893)) (node (lf 97318121824393) (lf 8264952078723155656732) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 1053947873035321408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177933) (lf 8191237149027105013768) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 864783491727163403) (lf 7969930297422576746566) (lf 14161191059)) (node (lf 11879702695) (lf 837761895439482920) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 1117024657037197398) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 7674593209172499939340) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1053944574500093963) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259559) (lf 9150449846254446313516) (lf 12819259559) (lf 12819259559)) (node (lf 15101272277) (lf 1103489670912180246) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 7969885233938512265236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 7969786161343779700768) (lf 4630683653)) (node (lf 29140078370853) (lf 126450683117579) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778691653) (lf 864793389747929146) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643271) (lf 7305577260705321746440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647199) (lf 3375481) (lf 1044942877098541098) (lf 647199)) (node (lf 90068884478223274941366282) (lf 8633941003393546321948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1053954470104973388) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 1071984263790706696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408787) (lf 1116985074618007559) (lf 8781623070961850581072) (lf 14295408787)) (node (lf 91882494649641645491191848) (lf 8633995053186144632872) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5704933443) (lf 9150639029324633423974) (lf 5704933443) (lf 5704933443)) (node (lf 974951) (lf 8781442889593360089100) (lf 974951) (lf 974951))) (node (node (lf 990879889489035404) (lf 1035933474257108999) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120705065) (lf 1053936877918928940) (lf 8120705065) (lf 8120705065)) (node (lf 1810645) (lf 1103473179177041956) (lf 1810645) (lf 1810645)) (node (lf 3391773) (lf 7305649325995941199894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 581639) (lf 3490133) (lf 6494001601647080685604) (lf 581639)) (node (lf 774711505958748292) (lf 1080990363735162982) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035941177349128326) (lf 8634085135074296856634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 3359103) (lf 7969885249331675054128) (lf 1695919)) (node (lf 26941055131661) (lf 1116978477548617756) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1053958868151484500) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 8781316788803793485836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256777031044682629126) (lf 1035922479140667399) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030833297) (lf 1008898682219397160) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237829) (lf 1103496267042521096) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 8781587004781436207116) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 1053954470104891403) (lf 10671579287) (lf 10671579287)) (node (lf 104466155454634) (lf 837768493448773684) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 1103489672657010736) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7231871359099246788634) (lf 286739)) (node (lf 10805813393) (lf 1117009263874179079) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 8265096207105371308084) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 134705745313866) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 3539301) (lf 1071984265669754916) (lf 1155085)) (node (lf 22542605918217) (lf 6641602571436743295004) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 9150539929242110165056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900334283) (lf 7453277314084833198088) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879587985) (lf 85768618082315) (lf 1044946177378304068) (lf 11879587985)) (node (lf 1433647) (lf 8633850937998068514856) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1053965465221333078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 6272631652368769122316) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 98965375451188) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 8633886968994110799916) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1103472078591655956) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1071984264998666266) (lf 1597587)) (node (lf 11208532131) (lf 123154362826848) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9150593965840568942644) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 6051162634893771505672) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7969930279830390702118) (lf 7526974222789667537028)) (node (lf 128104984289445) (lf 9150395794262824747036) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 9150620994035402981440) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 92368037134376) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 12819226795) (lf 7527136365566029725736) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 1117015860944076896) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 7453250294686092181516) (lf 2007157) (lf 2007157))) (node (node (lf 1279039888305635348) (lf 918839882200645643) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16577454247) (lf 8486421102795223040044) (lf 16577454247) (lf 16577454247)) (node (lf 14832787659) (lf 1103469879971020826) (lf 14832787659) (lf 14832787659)) (node (lf 3277077) (lf 1044949472692011028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 7674728328156437577760) (lf 13221568645)) (node (lf 55528357404677) (lf 128652189450340) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 8855355991966666555450) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 6124994647185017716744) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 3473785) (lf 8191264189316566958122) (lf 1187975)) (node (lf 129204227498147) (lf 918820092602056732) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 6051198665889813790732) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295474325) (lf 810742500255236140) (lf 1071984269562069086) (lf 14295474325)) (node (lf 91882494649641645356941328) (lf 8265096200508301541416) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916691) (lf 1103463281693196296) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 1044942875085275148) (lf 2040055) (lf 2040055))) (node (node (lf 4228128799) (lf 1080969471201902603) (lf 4228128799) (lf 4228128799)) (node (lf 171531867521064) (lf 8486511174787770613804) (lf 171531867521064) (lf 171531867521064)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 7674593214670058078230) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3424599) (lf 7453250307880231714852) (lf 1630343)) (node (lf 1368103) (lf 1080992562489983082) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 8855491099955487916090) (lf 5436399685) (lf 5436399685)) (node (lf 136904835915945) (lf 7674584199774221926408) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731789) (lf 3473791) (lf 1044949474571059248) (lf 2214731789)) (node (lf 1351106279510458380) (lf 8855446047466539712540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 8486511196778003169364) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107217) (lf 6051225687487578062860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805764245) (lf 1080958477629521964) (lf 10805764245) (lf 10805764245)) (node (lf 132504104607889) (lf 9150593959243499175976) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406084) (lf 1103512759717183496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7449862207) (lf 7305586274501646270484) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966579351) (lf 116557292945492) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 7822284277342989189172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 134705745100848) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 7305676349792728727578) (lf 1106053)) (node (lf 123705863938193) (lf 123154362794070) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 8855392017465150701620) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913040483) (lf 134705745363024) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 7969786164642314584102) (lf 81000833945388945089052676)) (node (lf 3288670245) (lf 8264916049926136627228) (lf 3288670245) (lf 3288670245)) (node (lf 129206509478091) (lf 1053947873035206720) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690250) (lf 8781442887394336833544) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1204243) (lf 1053928083772227612) (lf 8781587035567761784900) (lf 1204243)) (node (lf 7449485359) (lf 7822230227550390878248) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 128649974808662) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651122103079349665842) (lf 7453223273088327909388) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10671595675) (lf 1053941275965161483) (lf 10671595675) (lf 10671595675)) (node (lf 3557187605) (lf 9150422824656682041388) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 1103489670777962516) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 8781415872393642328084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7231871362397781671968) (lf 872488965)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 1116991671688265780) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245796859940) (lf 7453115184498247565320) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 139275) (lf 3482023) (lf 1044953871946547238) (lf 139275)) (node (lf 1044931881915957412) (lf 8855274910680699322396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920104460) (lf 8265096220299510841420) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211023) (lf 1044946173351772168) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122323) (lf 92368037249064) (lf 8781650087062056714310) (lf 46732801122323)) (node (lf 16040583343) (lf 864783494143279144) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 9150639026026098540640) (lf 132506252353681) (lf 132506252353681)) (node (lf 958517) (lf 1044928581433901068) (lf 958517) (lf 958517))) (node (node (lf 88521223397525) (lf 105562445103168) (lf 88521223397525) (lf 88521223397525)) (node (lf 135252682358950) (lf 8265096202707324796972) (lf 135252682358950) (lf 135252682358950)) (node (lf 14966939803) (lf 1103472079396962336) (lf 14966939803) (lf 14966939803)) (node (lf 3227927) (lf 1071984264596013076) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 7969885240535582031904) (lf 11074183301)) (node (lf 99517145063587) (lf 131950724382820) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 954865382295502906) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526567) (lf 5903651732698609958920) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3219847) (lf 1071984266072408106) (lf 1302667)) (node (lf 129205167022243) (lf 8265096193911231774748) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 1117004865827799116) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 7010429357724455305228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 918828887084204043) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783081) (lf 8855392010868080934952) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 1044943974596919308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375596059) (lf 954875280248963148) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629418) (lf 1053936877919043628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 1103512761596231716) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 7305676347593705472022) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 1044928583044513828) (lf 11342520453)) (node (lf 10847144907794660253702) (lf 1117021359777448042) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436399625) (lf 8265060184905422045248) (lf 5436399625) (lf 5436399625)) (node (lf 131957033582760) (lf 7305658325498614562824) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 3288473609) (lf 98965106622475) (lf 1071984266475061296) (lf 3288473609)) (node (lf 97318390292621) (lf 1080949679992897564) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1035944469373681748) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7305604284502109274124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942551) (lf 864790088797028359) (lf 14563942551) (lf 14563942551)) (node (lf 8855301943827497320592) (lf 1116985074618499112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834291348) (lf 1103469879031496716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014103650366) (lf 6272586620770541846548) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 53330676293661) (lf 1008922874092453972) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 8486367063997741006900) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315920) (lf 134705745215550) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 8781587010278994346006) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 6051252716781923729434) (lf 90117)) (node (lf 10625756967207516225552) (lf 1035944469373550603) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 1103503967650562116) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 221195) (lf 3490145) (lf 7453340379872779288612) (lf 221195)) (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 5973352457) (lf 9150503900445091135552) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098570) (lf 1044926382142177288) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 810733704162213916) (lf 1044953873557159998) (lf 9731940489)) (node (lf 130304007577741) (lf 6641602578033813061672) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8855473099850629562452) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919587536) (lf 6125039685380314759180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563942537) (lf 954862086109429812) (lf 14563942537) (lf 14563942537)) (node (lf 1482931) (lf 7084360466799689891884) (lf 1482931) (lf 1482931)) (node (lf 52232641470535) (lf 1103490769752735756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7010483405318030360596) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3473723) (lf 7453376403172240179226) (lf 1204359)) (node (lf 123708011454609) (lf 126450683002891) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 1053941275965440052) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 134705745477726) (lf 7181459491) (lf 7181459491))) (node (node (lf 112710479126669) (lf 3457387) (lf 7674728331454972461094) (lf 112710479126669)) (node (lf 97318121824421) (lf 7527082315773431414812) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509461699) (lf 8634085138372831739968) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 7453367386077380771848) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 774711497837576203) (lf 7674755370644922777670) (lf 10134659219)) (node (lf 7449468967) (lf 8633886966795087544360) (lf 7449468967) (lf 7449468967)) (node (lf 7584096337) (lf 1117019159478976598) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 8781388846397831544844) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 1116991672963498036) (lf 12550627475) (lf 12550627475)) (node (lf 134152566751380) (lf 864785693166534700) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901717) (lf 1103512760522489876) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 8781415878990712094752) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704818755) (lf 9150639001836842729524) (lf 5704818755) (lf 5704818755)) (node (lf 13208400238163494748198) (lf 6051198663690790535176) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385035) (lf 3473779) (lf 1044931881982099498) (lf 385035)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 9150539935839179931724) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927727) (lf 1044953869933281288) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645553156100) (lf 1053934681110429736) (lf 1071984268219891786) (lf 10182981059645553156100)) (node (lf 62126769446957) (lf 8265060171711282511912) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898653840) (lf 1080992560946430052) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 991351) (lf 7674638245168773726220) (lf 991351) (lf 991351))) (node (node (lf 990879889489084564) (lf 105562176782400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362510377) (lf 9150539918246993887276) (lf 4362510377) (lf 4362510377)) (node (lf 120960373571738) (lf 1103500666699710496) (lf 120960373571738) (lf 120960373571738)) (node (lf 3244315) (lf 1044923084546768918) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3391829) (lf 1044953871543894048) (lf 73735)) (node (lf 99517413499013) (lf 1053968765702455398) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1080966172667199546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 7305631303900850290696) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 3473789) (lf 7674728336952530599984) (lf 1695879)) (node (lf 8633913991695749628042) (lf 85768618557468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 1008922871206690900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 7969660049559096819724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044682629126) (lf 1008900880973791243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030833321) (lf 1053934678895673384) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 1103489669972656136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933528) (lf 8781559983183671934988) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805829783) (lf 112159514984524) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 9150638997438796218412) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 1103496269324222506) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 8781442895090918227990) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 7969714100451206758426) (lf 155659)) (node (lf 12953329823) (lf 1053958870366240852) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 8855355988668131672116) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 1103500669249847366) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3424613) (lf 1044942876695887908) (lf 1269899)) (node (lf 1384489) (lf 756690506016423964) (lf 1384489) (lf 1384489)) (node (lf 1477229061658411016) (lf 8486457142587358347328) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407546245347) (lf 8781415865796572561416) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10805715081) (lf 1008892084880637963) (lf 1044943978355015748) (lf 10805715081)) (node (lf 1062946280693907596) (lf 774711500656181288) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 9150666041026793046100) (lf 14966972615) (lf 14966972615)) (node (lf 1085497268139327664) (lf 7453205258689818394636) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118757323341960) (lf 1008905281637974068) (lf 118757323341960) (lf 118757323341960)) (node (lf 1532083) (lf 8264952087519248678956) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 134705744805900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3244351) (lf 7969930273233320935450) (lf 1335435)) (node (lf 2885984291) (lf 136348502523990) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8486511179185817124916) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 5534653800828964536328) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 3285391) (lf 8191246172719034187814) (lf 112711552835717)) (node (lf 128104984289447) (lf 810733701544968220) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 1080969471202197568) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1044942874816839688) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 864783496760524840) (lf 8191291226307494019142) (lf 10403111059)) (node (lf 12819243183) (lf 8264979106917989695528) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1035951066443448416) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 6494019602851450667020) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1080966174479351866) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259543) (lf 7822338316140471222316) (lf 12819259543) (lf 12819259543)) (node (lf 16711885013) (lf 1103496267982045206) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 1044943975133790228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 8781442900588476366880) (lf 9463472261)) (node (lf 55528357437477) (lf 126453166162020) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704818693) (lf 8633941019886220738618) (lf 5704818693) (lf 5704818693)) (node (lf 128108608643239) (lf 1044916486537379848) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647215) (lf 3408249) (lf 1044943976610185258) (lf 647215)) (node (lf 96218878664867) (lf 8855301932278463594524) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849485) (lf 1117004865827684428) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090799) (lf 5534689831825006821388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 1116985075625295912) (lf 8781650092559614853200) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 8855355982071061905448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933395) (lf 9150666050922397696102) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 7453340366678639755276) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 1035933476472012864) (lf 1302559) (lf 1302559)) (node (lf 171528109326376) (lf 1080958476085805100) (lf 171528109326376) (lf 171528109326376)) (node (lf 1810637) (lf 1103478676735262756) (lf 1810637) (lf 1810637)) (node (lf 3440925) (lf 6272640665065582018582) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122439) (lf 3539285) (lf 7453232293481722200100) (lf 1122439)) (node (lf 810740302977712260) (lf 1117019160485757030) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126457193447558) (lf 1080966172667314234) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870067985174806694) (lf 7231862342004387381256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 1044943977012838448) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 1008892085149630492) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1080980466318360660) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 7305586270103599759372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10671546515) (lf 1035922479140667403) (lf 10671546515) (lf 10671546515)) (node (lf 106114751733905) (lf 8486511172588747358248) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510599237781) (lf 1103500665089097736) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 8191327223218675843084) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 1080976069815566412) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454618) (lf 8633913994989921583156) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321375) (lf 1103490772168654896) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 7674728322658879438870) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3178809) (lf 7453232287984164061210) (lf 548883)) (node (lf 12953329821) (lf 1117009264881107028) (lf 12953329821) (lf 12953329821)) (node (lf 4362477601) (lf 954862083760619572) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976446263456) (lf 972891876573773904) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42333143932933) (lf 3359079) (lf 1044928583178731558) (lf 42333143932933)) (node (lf 3288670247) (lf 7084324429206577840156) (lf 3288670247) (lf 3288670247)) (node (lf 12175328513094859710474) (lf 1008911876090413120) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411962027) (lf 7674638242969750470664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 85771235917852) (lf 7969930296323065118788) (lf 14027071633)) (node (lf 3288719403) (lf 9150359772062875484200) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1080987063388209238) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091))) (node (node (lf 32437673631771) (lf 1035926879402246196) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824083) (lf 9150395803058917769260) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1103473178103300116) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 8781397857995132813332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3522881) (lf 6272631663363885400096) (lf 1597603)) (node (lf 11476967587) (lf 123152013983755) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1035926877187637300) (lf 15235326147) (lf 15235326147)) (node (lf 1603345245797105732) (lf 6124949611188743929864) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 8191291208715307974694) (lf 7527046280383705464964)) (node (lf 128104447385737) (lf 8264979100320919928860) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 9150639008433912496192) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 1044943974328483848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 92368305569832) (lf 1044953874094030918) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 7822284270745919422504) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 8634112177562782056544) (lf 132506252353741) (lf 132506252353741)) (node (lf 991349) (lf 7674611223571009454092) (lf 991349) (lf 991349))) (node (node (lf 1279039888305635340) (lf 954868683179196480) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16577454231) (lf 8633995055385167888428) (lf 16577454231) (lf 16577454231)) (node (lf 14832787611) (lf 1103489671180615706) (lf 14832787611) (lf 14832787611)) (node (lf 3293461) (lf 8781587009179482718228) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 55528894275589) (lf 131948912345095) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 9150503897146556252218) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805324288167) (lf 6272568599774962565128) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 3506553) (lf 1044953872214982698) (lf 1302673)) (node (lf 129205167038635) (lf 8633995046589074866204) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 1035940071327170636) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411994799) (lf 6124985642184786214924) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147925125) (lf 837764092583575563) (lf 12147925125) (lf 12147925125)) (node (lf 97318524526761) (lf 954855486690852904) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728707) (lf 1103464381204840456) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 7453376395475658784780) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 1116998268757737479) (lf 6375612447) (lf 6375612447)) (node (lf 1405189058732654632) (lf 8634085127377715462188) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101304989) (lf 1103496268921569316) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 1044926383081701398) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3473751) (lf 7674611236765148987428) (lf 1122313)) (node (lf 10846892702916925472774) (lf 1080992560946429963) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973270597) (lf 9150639005135377612858) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803241) (lf 1044925282630533128) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3506559) (lf 8781587024572645507120) (lf 3288473613)) (node (lf 1351104630041640972) (lf 9150593952646429409308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 8634085149367948017748) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 6125012663782550487052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659209) (lf 1080958476085461003) (lf 10134659209) (lf 10134659209)) (node (lf 7084346957107568115856) (lf 1035920280117870632) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9003002018649834406036) (lf 666609718516678668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652382) (lf 8781325800401094754324) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966841503) (lf 116557561380948) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 864790090273521716) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1103489673596534846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 8191246163922941165590) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 7453250302382673575962) (lf 1138821)) (node (lf 123708011454621) (lf 123154631229526) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953567408) (lf 9150539922645040398388) (lf 12953567408) (lf 12953567408)) (node (lf 7181475939) (lf 1103512764549021776) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 8191147093527231856678) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 774704904525938716) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 1080969471202082880) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458690218) (lf 7231979435594699227144) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1543675923) (lf 1053928081825431563) (lf 8191327254005001420868) (lf 1543675923)) (node (lf 3154468903) (lf 810740297675210792) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 131948912345174) (lf 6510223437) (lf 6510223437)) (node (lf 2023669) (lf 7674584201973245181964) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 1080962875676033076) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 7527136367765052981292) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1103490770289606676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 7453232291282698944544) (lf 1409359877)) (node (lf 12013854883) (lf 1035951068926492768) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8634112153373526245428) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3506545) (lf 1071984265803972646) (lf 253969)) (node (lf 8560081976655523119240) (lf 9150422815860589019164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1495237412451287052) (lf 954875277900152908) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210991) (lf 7969930263337716285448) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465157) (lf 92365687947275) (lf 1071984267951456326) (lf 29139004465157)) (node (lf 1450033) (lf 8486367057400671240232) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 9150666047623862812768) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2040053) (lf 8781415867995595816972) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 1008911876090232839) (lf 88521223397517) (lf 88521223397517)) (node (lf 135252682358934) (lf 954857685714108460) (lf 135252682358934) (lf 135252682358934)) (node (lf 14161633435) (lf 1103478676466827296) (lf 14161633435) (lf 14161633435)) (node (lf 3277079) (lf 6125012669280108625942) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 8191246169420499304480) (lf 13221666949)) (node (lf 99517413499043) (lf 136347495727111) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 8634031091878768312378) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 6125012661583527231496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 3375485) (lf 7674701315354766327856) (lf 1433739)) (node (lf 6862972516324592599178) (lf 954848889621086236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 8855473095452583051340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913600174) (lf 7231790286609372577804) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136348821) (lf 954857688062918700) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 9150539916047970631720) (lf 132503030849705) (lf 132503030849705)) (node (lf 48933972254741) (lf 1103473177297993736) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456473) (lf 8781541968785162420236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112407) (lf 112159246434380) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 1116987273641754668) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1103489671985922086) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 8781415873493153955862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342585993) (lf 3342687) (lf 7231916400593078714404) (lf 11342585993)) (node (lf 10847144907794593103878) (lf 1117024658043895920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973270537) (lf 918839883811356736) (lf 5973270537) (lf 5973270537)) (node (lf 136355080093864) (lf 7453232278088559411208) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5435957257) (lf 123154362793995) (lf 7305793463174249873470) (lf 5435957257)) (node (lf 130304007577771) (lf 1116978477548732444) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1053958868151599188) (lf 7449862223) (lf 7449862223)) (node (lf 132507057856721) (lf 7453178237092054122508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563860617) (lf 864790093561856052) (lf 14563860617) (lf 14563860617)) (node (lf 8855301943827497287824) (lf 8855473075661373751336) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232775721043) (lf 1103472078054785036) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 10625612834976808796176) (lf 116557293060180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575611) (lf 8633941016587685855284) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315872) (lf 1103490773510832196) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506477) (lf 8191327228716233981974) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 6125039693076896153626) (lf 155653)) (node (lf 10625756967207516209168) (lf 1035944471856726100) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12819325103) (lf 918833286741590068) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 134705745264708) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 3514795) (lf 7305793448880598712356) (lf 352267)) (node (lf 15503515811) (lf 7084306414808068325404) (lf 15503515811) (lf 15503515811)) (node (lf 1477229061658427460) (lf 954868679890862144) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545429098538) (lf 7453250292487068925960) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 85770967367708) (lf 8781623061066245931070) (lf 10805715085)) (node (lf 130303739076749) (lf 7084324435803647606824) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 6272613637970259607564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87970997764232) (lf 954862086377865268) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550840499) (lf 7527082324569524437036) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470487) (lf 1103496267310956556) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3506491) (lf 7674737332057157451802) (lf 1335431)) (node (lf 8265006124671624773776) (lf 128652189450326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 1080962874132316212) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 130857453920366) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 3506539) (lf 7969876236634862157862) (lf 112711552868493)) (node (lf 92919941079177) (lf 7822230220953321111580) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 9150593972437638709312) (lf 15772278987) (lf 15772278987)) (node (lf 15906726093) (lf 7674728314962298044424) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 774711504212951080) (lf 1044946177512521798) (lf 10403094675)) (node (lf 7449600047) (lf 8855247895680004816936) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1080992560946430038) (lf 6510223377) (lf 6510223377)) (node (lf 2023635) (lf 7231871351402665394188) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1008908580172857402) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1098977826827436180) (lf 8486367059599694495788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967257) (lf 1103469879702585366) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 7010555469509138186272) (lf 4630618117)) (node (lf 1351717) (lf 1117015862219309152) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 9150666023434607001652) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012120989734) (lf 6493920521460625080328) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 385031) (lf 3506547) (lf 7453367404769078444074) (lf 385031)) (node (lf 58827831877675) (lf 864776897073512476) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1008918473160179788) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 8781623031379431981064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312403) (lf 1080956278606266408) (lf 8191327260602071187536) (lf 10537312403)) (node (lf 62126769446953) (lf 918826689671823400) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 1117021358502264932) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7969786150348663422988) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084556) (lf 105559827677195) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120705077) (lf 1008900880974135340) (lf 8120705077) (lf 8120705077)) (node (lf 122059885199514) (lf 1103503965234642976) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326235) (lf 8781370837496880168982) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3424597) (lf 8781623044573571514400) (lf 188423)) (node (lf 6641602578041397330052) (lf 1053968763756265483) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 1116994970223034426) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 7674566185375712411656) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 3506557) (lf 7969876242132420296752) (lf 1433759)) (node (lf 1417261) (lf 1035913683047989276) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 116554944135252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317723713616) (lf 8191020978444014092300) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1252047976952643590) (lf 94564711235595) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106114751766673) (lf 1080956277062549544) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 1103490769484300296) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905574121688) (lf 7969930265536739541004) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12819112095) (lf 1035940073541779532) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 9150666019036560490540) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054815) (lf 1103500667370799146) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 7674701301061115166742) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 6272631660065350516762) (lf 286731)) (node (lf 15100813471) (lf 1080980467862077524) (lf 15100813471) (lf 15100813471)) (node (lf 4362592305) (lf 9150503893848021368884) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 134705745281094) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1400971) (lf 3457381) (lf 1044943976207532068) (lf 1400971)) (node (lf 26940786663461) (lf 8633832917002489233436) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8634031095177303195712) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 7231916385199915925512) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879456905) (lf 1008892087766876188) (lf 8781541999571487998020) (lf 11879456905)) (node (lf 1062944631225090188) (lf 8264916056523206393896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 123152013983830) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7969714092754625363980) (lf 974947) (lf 974947))) (node (node (lf 118757994446984) (lf 98965107015732) (lf 118757994446984) (lf 118757994446984)) (node (lf 1466531) (lf 810742497637990444) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 1103512759985618956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 7453223277486374420500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3277119) (lf 8191327230915257237530) (lf 1597579)) (node (lf 2886000675) (lf 136348770959446) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 8634085131775761973300) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 3309935) (lf 1044943976341749798) (lf 112711552966797)) (node (lf 128104447402121) (lf 8486313007608072929308) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 1116998268758032448) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7674737322161552801800) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 954855489039663144) (lf 1044949476047454278) (lf 14161207443)) (node (lf 16040468655) (lf 8633913988392851816488) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1053965465221365856) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1116994971229945914) (lf 15944730714125) (lf 15944730714125)) (node (lf 12013854871) (lf 8265060173910305767468) (lf 12013854871) (lf 12013854871)) (node (lf 16711950553) (lf 1103500666028621846) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 8781541973183208931348) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 7969849211738563002400) (lf 10000343173)) (node (lf 55528894308389) (lf 128651921014884) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 9150449853951027707962) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 5682272789415183171592) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 8781541985277836836906) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 1008918473428697164) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058063) (lf 5682263784414951669772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312389) (lf 1116985074618007563) (lf 1071984268622544976) (lf 10537312389)) (node (lf 91882494649641645491191824) (lf 9150503887250951602216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1745107) (lf 9150666053121420951658) (lf 1745107) (lf 1745107)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846491) (lf 1053947874981527616) (lf 2214846491) (lf 2214846491)) (node (lf 171531867521076) (lf 1116987273641639980) (lf 171531867521076) (lf 171531867521076)) (node (lf 1810589) (lf 1103486373316771876) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3359063) (lf 7674593222366639472676) (lf 1237127)) (node (lf 810742502000967812) (lf 1117019159478976523) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457663250566) (lf 1116994970223149114) (lf 126457663250566) (lf 126457663250566)) (node (lf 136905372803303) (lf 7305649318299359805448) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3408255) (lf 8781541988576371720240) (lf 1187857)) (node (lf 26941055082509) (lf 8486511165991677591580) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1117009263874195540) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 7969669056758351577100) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1237139) (lf 1053936877918584843) (lf 1237139) (lf 1237139)) (node (lf 132504104607913) (lf 8634085125178692206632) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 1103503963624030216) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 1044953870201716748) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 1117004866834595916) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 9150422829054728552500) (lf 104466155389082) (lf 104466155389082)) (node (lf 123160269275294) (lf 1103496269726875696) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 7969876227838769135638) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3211577) (lf 7674593216869081333786) (lf 548899)) (node (lf 15100813469) (lf 1117009263874179083) (lf 15100813469) (lf 15100813469)) (node (lf 1441187619047604256) (lf 8486457135990288580660) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013430876934635680) (lf 1103500669920936016) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 42334217805837) (lf 3408231) (lf 7453277330577507614758) (lf 42334217805837)) (node (lf 26940786663433) (lf 7527046286976412385308) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 105559827857472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 7969786148149640167432) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 1035913685262712860) (lf 8191291225207982391364) (lf 14027202705)) (node (lf 3288719399) (lf 7084360464600666636328) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 1117015860944044118) (lf 6510223439) (lf 6510223439)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059))) (node (node (lf 10404224882845061103626) (lf 1035926877187244043) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 1103478675661520916) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 6494019607249497178132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7453223284083444187168) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 123154631262304) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1053941275965554740) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105700) (lf 6272523563778688778248) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7527046286980976582794) (lf 3441009) (lf 1044949473899970598) (lf 7527046286980976582794)) (node (lf 128104984289417) (lf 837755299309240348) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920104516) (lf 9150666030031676768320) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584211051) (lf 7674755336560062316552) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 1008898684568207400) (lf 8781623065464292442182) (lf 1220629)) (node (lf 12819226791) (lf 864783493203755048) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 7969759128750899150860) (lf 958565) (lf 958565))) (node (node (lf 1279038238836817932) (lf 954868683447631936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16577257623) (lf 9150503889449974857772) (lf 16577257623) (lf 16577257623)) (node (lf 14832722075) (lf 1103500666297057306) (lf 14832722075) (lf 14832722075)) (node (lf 3162391) (lf 1044953870738587668) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 8191237162221244547104) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 131950455947364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 954865381355978810) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 7305586267904576503816) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3539321) (lf 8781623050071129653290) (lf 1433745)) (node (lf 102816082649251) (lf 9150503880653881835548) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323533) (lf 1053954470105088076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796814) (lf 6272559594774731063308) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408773) (lf 864785690750451723) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 8486457129393218813992) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 1103466580228128776) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1116998269764829248) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1103500666968145956) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 8781397859094644441110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2751602697) (lf 3490135) (lf 7969759141945038684196) (lf 2751602697)) (node (lf 88859811084653856798556166) (lf 1080992562758418538) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 7822338327135587500096) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 6494001586253917896712) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5435957261) (lf 3539327) (lf 1044953872617635888) (lf 5435957261)) (node (lf 1351106279510409228) (lf 1035913683048103964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074449) (lf 6272586616372495335436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563860629) (lf 1080958477897957420) (lf 14563860629) (lf 14563860629)) (node (lf 8855301943827497320616) (lf 1053934678895788072) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9002984002601856041108) (lf 1103463281961631756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652350) (lf 6051225691885624573972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 8265006135112823734324) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 1103496270666399806) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 8781541974282720559126) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7674611231267590848538) (lf 1204357)) (node (lf 12953329809) (lf 9060515926) (lf 12953329809) (lf 12953329809)) (node (lf 12953567392) (lf 1008905279020646452) (lf 12953567392) (lf 12953567392)) (node (lf 6778806339) (lf 1103503968992739416) (lf 6778806339) (lf 6778806339))) (node (node (lf 86321394720901) (lf 3359083) (lf 1044931881713664038) (lf 86321394720901)) (node (lf 2751766537) (lf 8486276978811053899804) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 1116998268757917760) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458493610) (lf 7305766411889671651336) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812111379) (lf 1080949681804935196) (lf 1044953873959813188) (lf 1812111379)) (node (lf 4228243499) (lf 8264952085320225423400) (lf 4228243499) (lf 4228243499)) (node (lf 7583965261) (lf 136347495727190) (lf 7583965261) (lf 7583965261)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267))) (node (node (lf 10537361555) (lf 1080962874132037643) (lf 10537361555) (lf 10537361555)) (node (lf 11363716796102272647188) (lf 7822284272944942678060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901719) (lf 1103496267847827476) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 7305703368091958116372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 7674593220167616217120) (lf 2483101701)) (node (lf 15235080355) (lf 1053965465221333003) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 8855473082258443518004) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7969624018563054534664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 3539313) (lf 7010555475006696325162) (lf 385041)) (node (lf 1044928033423917192) (lf 7527136358968959959068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495239061920055308) (lf 8486457149184428113996) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960551) (lf 8191291192222633558024) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 92368305684520) (lf 1044949476315889738) (lf 46732801187861)) (node (lf 62126769446959) (lf 8633941009990616088616) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322190992) (lf 1053968763756265572) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 7010555458514021908492) (lf 2007253) (lf 2007253))) (node (node (lf 86322065875085) (lf 1008911878707740736) (lf 86322065875085) (lf 86322065875085)) (node (lf 135251876954262) (lf 8486457131592242069548) (lf 135251876954262) (lf 135251876954262)) (node (lf 122060556353738) (lf 1103489671583268896) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293463) (lf 6125039690877872898070) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3539277) (lf 8781541979780278698016) (lf 13221798021)) (node (lf 99517413531813) (lf 136348502524004) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 8855392020763685584954) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805726941351) (lf 6272586614173472079880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 3391869) (lf 7969849220534656024624) (lf 1695883)) (node (lf 8633859947400709554314) (lf 8634031075386093895708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 9150621000632472748108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317645164718) (lf 7305577262904345001996) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957683957892) (lf 954857684640038923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1008898681950879784) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308436063486623812) (lf 1103475376321282056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121531563521933528) (lf 7674755338759085572108) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375596055) (lf 1008918476045942860) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 8634112148975479734316) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338135) (lf 1103496269055787046) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 756683911430455428) (lf 3375457) (lf 7453277329477995986980) (lf 756683911430455428)) (node (lf 11342766243) (lf 1117024658312331376) (lf 11342766243) (lf 11342766243)) (node (lf 5973352517) (lf 8486421113790339317824) (lf 5973352517) (lf 5973352517)) (node (lf 136355549880488) (lf 7674593206973476683784) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 3288604689) (lf 9060515851) (lf 7674728344649111994430) (lf 3288604689)) (node (lf 95119232770189) (lf 8634112140179386712092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1080980466318475348) (lf 14027448523) (lf 14027448523)) (node (lf 132507057856689) (lf 7969687071156861091852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805747849) (lf 864790093830291508) (lf 10805747849) (lf 10805747849)) (node (lf 8855301943827363070096) (lf 9150620980841263448104) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 48934106587207) (lf 1103473177566429196) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 6051252713483388846100) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 116554944118795) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 9150449850652492824628) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457250336) (lf 1103492972534120516) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 1044953870872805398) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 6272613645666841002010) (lf 286725)) (node (lf 10805829789) (lf 1053958870097805396) (lf 10805829789) (lf 10805829789)) (node (lf 12819325087) (lf 8486421107193269551156) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 1103512763743715396) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 3375461) (lf 7674728330355460833316) (lf 614411)) (node (lf 15503581351) (lf 756690505076899868) (lf 15503581351) (lf 15503581351)) (node (lf 1477229060987322376) (lf 8265096213702441074752) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630363545428901930) (lf 7969759126551875895304) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 1008892084880637959) (lf 7674737355146901635140) (lf 11879456909)) (node (lf 792728653582860428) (lf 7527046293573482151976) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 8855491114249139077204) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367919390896) (lf 7231844329804901122060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972865490509791368) (lf 98965106901044) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12148170915) (lf 7822230229749414133804) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1103500665357533196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3522875) (lf 8781541976481743814682) (lf 1597575)) (node (lf 1335331) (lf 131950455947350) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1116991671688151092) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 134706148212846) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 3539307) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 128104447402149) (lf 810733700605444124) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246211) (lf 1035933474257403968) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 7969876220142187741192) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 810740301231980584) (lf 8781560015069509140550) (lf 12013707411)) (node (lf 11879702699) (lf 9150395800859894513704) (lf 11879702699) (lf 11879702699)) (node (lf 7583965201) (lf 1117021358502264918) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 102261292744715) (lf 1286173) (lf 1286173)) (node (lf 134152566636692) (lf 8633941012189639344172) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930389) (lf 1103472078725873686) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 7674737328758622568468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 7305703374689027883040) (lf 2483200005)) (node (lf 55528894275619) (lf 126452897726564) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778626117) (lf 7822284280641524072506) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563297027211302) (lf 7231790284410349322248) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 385055) (lf 3252619) (lf 7969876238833885413418) (lf 385055)) (node (lf 90067113590792198824411146) (lf 8486367050803601473564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 112156897624140) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090855) (lf 1044957168468213768) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147925139) (lf 1080956277062172683) (lf 1044953874765119568) (lf 12147925139)) (node (lf 91880723694654925561987088) (lf 8486421100596199784488) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 1117024657037197412) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1044931879968833548) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 105562445217856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120606761) (lf 94564711579692) (lf 8120606761) (lf 8120606761)) (node (lf 1843421) (lf 134705744969760) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 7231862349700968775702) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3473749) (lf 1071984265401319456) (lf 319495)) (node (lf 810742502202319010) (lf 1080990363466727526) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113263053914246) (lf 1008908577824047162) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076843046387410583718) (lf 6125057697579801018376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 3539325) (lf 7674737344151785357360) (lf 1695903)) (node (lf 26941055131685) (lf 1053928081825906716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1035944469373567060) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 1044916486805815308) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1252047977422446598) (lf 94567328940076) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 132504104607917) (lf 1116985074618384424) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 1103492968507588616) (lf 117112149942421) (lf 117112149942421)) (node (lf 3113076) (lf 1044949472155140108) (lf 3113076) (lf 3113076))) (node (node (lf 14966595743) (lf 1035940071326973963) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 837768492509249588) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 134705745051690) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 7453223280784909303834) (lf 548875)) (node (lf 123708011454623) (lf 1080980468130512980) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592289) (lf 954862082821095476) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764448) (lf 1103496271471706186) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1663115) (lf 3506533) (lf 1044949473765752868) (lf 1663115)) (node (lf 2751782949) (lf 9150341751067296202780) (lf 2751782949) (lf 2751782949)) (node (lf 12175202411205714526218) (lf 8855392024062220468288) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407546245291) (lf 7305703361494888349704) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14026940553) (lf 85770967482396) (lf 7969903274725300846660) (lf 14026940553)) (node (lf 1062946280693858444) (lf 774711501595705384) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1035951066443415638) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1044923083875680268) (lf 974931) (lf 974931))) (node (node (lf 118757994430600) (lf 98962757812235) (lf 118757994430600) (lf 118757994430600)) (node (lf 1466515) (lf 8486313016404165951532) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215052822) (lf 1103469879568367636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3383707) (lf 1044925283435839508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3309887) (lf 1044953871141240858) (lf 1335443)) (node (lf 6644129827) (lf 123152013983751) (lf 6644129827) (lf 6644129827)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 1053968771877191842) (lf 5903588682303826657288) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 1044946175365038118) (lf 6346382602072256233604)) (node (lf 97318121808009) (lf 8633886960198017777692) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 8634112159970596012096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218401956012) (lf 7969885227341442498568) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013756563) (lf 954855489308098600) (lf 8781587036667273412678) (lf 12013756563)) (node (lf 11745452199) (lf 9150422822457658785832) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 1080987063388242016) (lf 132505178595533) (lf 132505178595533)) (node (lf 1108019663920054450) (lf 7305676342096147333132) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 918839882200645639) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819161239) (lf 918828888695078956) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007636) (lf 134705744887830) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 7305793446681575456800) (lf 11074084997)) (node (lf 55528894341157) (lf 128649974808587) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 7822338323837052616762) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 5903633718300100444168) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3449251) (lf 7674755355251759988778) (lf 1187979)) (node (lf 102815948431523) (lf 8265060165114212745244) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 8634085144969901506636) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058031) (lf 5903624713299868942348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147990677) (lf 1116985075893731368) (lf 1071984269159415896) (lf 12147990677)) (node (lf 91882494649641645491159056) (lf 954855485751328808) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916739) (lf 1103458883646619656) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7969876222341210996748) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 1080969472745799744) (lf 2214846487) (lf 2214846487)) (node (lf 171531867422760) (lf 1008900881242652716) (lf 171531867422760) (lf 171531867422760)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7453232285785140805654) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3408215) (lf 1044926384021225508) (lf 1368199)) (node (lf 810742502202318980) (lf 1117019160754192486) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035941177349128326) (lf 9150620990736868098106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404841) (lf 7453223270889304653832) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957193) (lf 3441023) (lf 1044946176036126768) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8634085118581622439964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1008922871475208276) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107241) (lf 8781325796003048243212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302679) (lf 1053936880133685292) (lf 1302679) (lf 1302679)) (node (lf 132503030800529) (lf 8855446054063609479208) (lf 132503030800529) (lf 132503030800529)) (node (lf 121510330671253) (lf 134705744773128) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376496348) (lf 1071984264059142156) (lf 16376496348) (lf 16376496348))) (node (node (lf 12819095703) (lf 1117004867103031372) (lf 12819095703) (lf 12819095703)) (node (lf 102816283967642) (lf 7527136372163099492404) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 1103500667773452336) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7674737329858134196246) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 7231889373497756303386) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1117009265149542484) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 8634031088580233429044) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 1103503968455868496) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 7674638259462424887334) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 7822194192156302082076) (lf 2751782921) (lf 2751782921)) (node (lf 13893214411) (lf 1035933474257289280) (lf 13893214411) (lf 13893214411)) (node (lf 129207851638955) (lf 1044931879700398088) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 1035913683047514123) (lf 1044949475913236548) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 7527082322370501181480) (lf 4228259887) (lf 4228259887)) (node (lf 7583965263) (lf 126450683117654) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 7305649320498383061004) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 1053941277911760948) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187621) (lf 837764095402262572) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 1103486372243030036) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 7453250299084138692628) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1044925284241145888) (lf 1089541)) (node (lf 15235063971) (lf 1035951068658057312) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1080962874132430900) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 7231754255613330292744) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 8191327237512327004198) (lf 7527046286980775231620)) (node (lf 792726454291169416) (lf 8633913981795782049820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12248998395249496195084) (lf 954875276960628812) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211047) (lf 7969903241739952013320) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465171) (lf 92365687947271) (lf 1044957172628963398) (lf 29139004465171)) (node (lf 16040452263) (lf 8265006128515753967656) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 8855491120846208843872) (lf 132505178579089) (lf 132505178579089)) (node (lf 958549) (lf 8191120057635816423436) (lf 958549) (lf 958549))) (node (node (lf 1279039888305586188) (lf 105562176667712) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104465551376534) (lf 954857684774584364) (lf 104465551376534) (lf 104465551376534)) (node (lf 14967005339) (lf 134705744920602) (lf 14967005339) (lf 14967005339)) (node (lf 3211543) (lf 8781623037976501747732) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 7674737335355692335136) (lf 13221601413)) (node (lf 95119098552483) (lf 131948912345099) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 8265096210403906191418) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3187075) (lf 1044957170749915178) (lf 1695889)) (node (lf 129205167055019) (lf 954848888681562140) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 1080976068271964236) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 6493920523659648335884) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295670933) (lf 864785695783780396) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849709) (lf 8634031081983163662376) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1103469878763061256) (lf 1744981) (lf 1744981)) (node (lf 8121147481) (lf 7969885229540465754124) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228112411) (lf 1116998270033264704) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 1035922479141126188) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 134705745002532) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 6494019608349008805910) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061023700435124228) (lf 3162463) (lf 8191120070829955956772) (lf 9740061023700435124228)) (node (lf 10847144904496058220550) (lf 1117021359509012586) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352519) (lf 918839882871832640) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664621465768) (lf 7231871349203642138632) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 2214731785) (lf 85770966892555) (lf 8781623053369664536624) (lf 2214731785)) (node (lf 97318390292645) (lf 1053928081826021404) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074417) (lf 7231817308207136849932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805764233) (lf 1116987274916986924) (lf 10805764233) (lf 10805764233)) (node (lf 8855234388183685070992) (lf 1080956277062664232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002017000365523092) (lf 1103466580496564236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 6125012668180596998164) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 53328528793629) (lf 1008922871206674443) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 864790091213045812) (lf 4362592287) (lf 4362592287)) (node (lf 53332287299617) (lf 1103500668712976446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 7969930271034297679894) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1044931880908357658) (lf 1335429)) (node (lf 15100813457) (lf 9328951382) (lf 15100813457) (lf 15100813457)) (node (lf 106115624206496) (lf 98962758090804) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806307) (lf 134705745428568) (lf 6778806307) (lf 6778806307))) (node (node (lf 112709673787525) (lf 3391851) (lf 7453340380972290916390) (lf 112709673787525)) (node (lf 3288670217) (lf 8633850931400998748188) (lf 3288670217) (lf 3288670217)) (node (lf 15772262603) (lf 1008911876358930496) (lf 15772262603) (lf 15772262603)) (node (lf 1062978719843958954) (lf 7674701293364533772296) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812127763) (lf 1116978478555529244) (lf 8781623064364780814404) (lf 1812127763)) (node (lf 7449468971) (lf 810740298614734888) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 1053968763756265558) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 8191093036038052151308) (lf 2007251) (lf 2007251))) (node (node (lf 12550643867) (lf 1080962875944468532) (lf 12550643867) (lf 12550643867)) (node (lf 99517816152213) (lf 864785692227010604) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1103500665894404116) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 1044931880505704468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 6494019613846566944800) (lf 4630585349)) (node (lf 12013887651) (lf 1053965467436007520) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 9150620987438333214772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 5682263782215928414216) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 3359091) (lf 7305703380186586021930) (lf 647185)) (node (lf 1044931881915957384) (lf 7822284264148849655836) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 8634031101774372962380) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 1044949471886704648) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801122309) (lf 1035920282332479528) (lf 1044953874362466378) (lf 46732801122309)) (node (lf 35737416605737) (lf 9150449844055423057960) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080978823360118928) (lf 1080990361923141732) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007221) (lf 7305703363693911605260) (lf 2007221) (lf 2007221))) (node (node (lf 88521223348365) (lf 1008911876090232843) (lf 88521223348365) (lf 88521223348365)) (node (lf 135252682260630) (lf 8634031084182186917932) (lf 135252682260630) (lf 135252682260630)) (node (lf 122060556353690) (lf 1103490771094913056) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7969930276531855818784) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 136347495727115) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 6125039683181291503624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 3416479) (lf 1044939578966261808) (lf 1302663)) (node (lf 8633913991695816810634) (lf 9150539909450900865052) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707800064226900869260) (lf 9150639015030982262860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1076488969238724782) (lf 7453151215494289850380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 954857688331354156) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 92365688324136) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308436063486623764) (lf 1103478674856214536) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905708437736) (lf 8191264172823892541452) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375858207) (lf 112159246549068) (lf 6375858207) (lf 6375858207)) (node (lf 1414162721943142426) (lf 9150620983040286703660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338127) (lf 1103500667102363686) (lf 6510338127) (lf 6510338127)) (node (lf 3260709) (lf 7674638250666331865110) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3408225) (lf 7969786163542802956324) (lf 1138699)) (node (lf 127004935774371) (lf 6346436651858344083484) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436383241) (lf 8633995066380284166208) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 7969741112153366380552) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 126452897726475) (lf 7674737351848366751806) (lf 5436088337)) (node (lf 97318390243469) (lf 9150638988642703196188) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1117009263874310228) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 8781343810401557757964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942549) (lf 918833289090400308) (lf 14563942549) (lf 14563942549)) (node (lf 1466419) (lf 9150638995239772962856) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1103486371706159116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6125039689778361270292) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225564) (lf 116557561495636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691405471) (lf 7822338320538517733428) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738332016672) (lf 1103496271069052996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p42371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa541a791b724511eb63d680cca5c31a0424a482d819a1ea4455882d07f14b7e2c381688f471e8c066522ba45609d2460c8df11821c6296ec0f90fd14b6e380837aa5b30c6c96bc2970fd14b560318291007a01da969c3d707f14b463ca8802a59f03dc14a83150fd1490e208834e8fd3018c93c88790fd209cc0088007248549e603187990f7a49e2966c70106ed491e066924704054b2e17283728fe721e43f9484190622102944d28901991e963d280cca593499c0fd52c781a60dca962c7950f3d4b0e1958408858f0214163481f91be207a960c06301ee073c0fd8161257f49ac3ea52bd8b22183a95dc7f310f21e8295cc10705fe0dca95bc65508d91e9e044810705fe1e9a95ac2210c294ace0fa841ca5631fcc00b88790f094abe358866a8f1b1e3443448cd919e23323d5c7ab01994ab643a888511e5218e46f8862a36b0e041ed47ef8fde46d41a352ab85020ee2954c28307714a9e3a585dd0eed4a9610981c8a4430414910481d87020f6c3c7c78f103923a647588e911b94a8e0bb82bea50b140c075524f82064a123f8c2c9019a493c3f852a191ae1fba94fc8c70fc9499e3ea8795918e1e5292ac067052a49520b4c065019a499c0b4529d8ffe0d3a93ac8eb10390d2e3f8927506951e7646c879ca44b48941a551778e321d9c8bb88bea5374a2c3bb528d8e664a3294cd15f110d48f638c923d110d4a5e8d3863491c323843b347a780aa02ba3c1c0cd0f4e1e0c3f28278a4ff0214033822d24fe0b243f1929591b21fc2949c21b08414a46033927ea51f111c8d4528d91ba4a2e3c788e8a5131e8c46b879aa50f05dc21052858112012c0574aad953a2ab41278af4a5071e9c066483b918e20ea940c2fd04d949fe1168274a4fb10ac2c38462a4f7019492e47b980ca03e414f877d819a1e8c3d3877d0f061e443dc927980ee00140b0518b809e462a932d265019949de04b83470f3a49d646c8800a4e7047c92e5271811e49be27e80eaa4db499c066526b918e1ee2934c0fd0826489a933c7b9118e1e9a932c7ab100f0d343c3c787100d498e35e8b8ea44302240df92208f6b235c3da526180ca00f407b925f80ee488e06692230f214976066925b8f4e1e0c3dc8160a4b3084c210523580ce48d4066523f823e05823f0d23f0fc1495e0ea8160a4ab00ec03b525388260d1a928c8d70fc11f0646c87c0906f235c41b524f91b21e92926c0850626104c07e924aa46b48d43d5524b83f649260669247a4461f42922c06d00de0ef23ddc7bb11561f9a921c16100ee49063da923f91ae1e4291ec8eb117d09be046826ea4771d248e4523980ca05823edc7db045648de1cd804704a948d613992338f0e1fa2918c61b0d0648be3c7889ca45b23b444fc8df113d48ae3f480cd0f0e1eaa137c33105bd099e133801f04dd48a61168272a44f0d1c912c0cd0ffe488e46b87a2a443014c057521f80de0cd41188288916f1b9c3c5c78b116d48763a1877522c345843ac521b80a2460290cc50b0c19485e3a185910eb148561108420a38f169429191c6847b08ec11e872ea3a717648e952138b561d823c6c78d11a5484639e876ea41f01ec0c6517d8e8a1d6246ec7430eed1e263c488dd22f948363ac8733241747d4465480b91be202a904c14f23ff1cfc8ff478f8f1e236e46d8766a40f19cc1b952058a46480e8fb85f8a4031d342308588a3ff0e0c1d151fd83e647bc20451fb8ea21d828fcc5fb23ef21fc8fac78911ba1d9a8f6d1ed0bf51d7639d875ca3e71d0c3ac51f1a34a00d28f7c0e90bd947b643188df10fd47ae2898702a3d31cf41c281570745479e2e5876ea3cb1adc230912e8ec31cec3b051e38a6e1c1a3e5c7cb10cb233c43251e18e7619b43a7875e8ebb19b43ae51df82220dca8eec58923b72184436c8eb10d947661f583ed07220b728ebc7cb101b233c40651d586e20d7407542198bb2028c10c81c4a3a7085c05181c4a3a31c748bc51cf86620b6a8e6c32f05b9472e35285cb093e136a8e4c7730dca23a447588b0a38f1d648e2c5f90a87233446788808a7714ec06b8542a3871cdc2ca85470ab9470600e803108a946fe02d845ca37b08d411983eea3770fac1f791b9811a08cc19882dc87431cfc1d051b78fc246d646b87fe9053235c41451b388ee3aca233c07108cd46c641e91af91561eea8d6c385074146ae06e80e3006946a639a8639234f1d9c44588cf11c1469611a82370e5d468e038850508cd4686381870b065a467e28780eaa33b1744270519b8e9e1d8a295c4e90a5521de46b8876a3331744272519781a2037c11251958d5a1dba3b2c73b0ec9464e30391918a0215028c7c67d0cf21d3c3b0518d80d60434157807ca31701ac159807ca313051c12d8034a30f0cb436e518589fe11a6038842d08d1460e27f8540a30301ac087807ca2ff13fc233517b8d5a45ea8bec7330ecd45ee38f91798bb21dba8bbc8eb11b51a3e347917586660b7a8b9c23905b545c6465888991be22228b7c2ef22db1d9c3fc88b911c545ae38f91698d5a459e2e8876ea2cb1cb439282830779458e396872503d207ac1dd51619192457e47588e8a2bb457467a85971a2545762cd85a119d515462a785510069456e1a186eca2a7166428d9152a2b316742d28c92a2af0d0c17747598e661d628aac51d0a4633428a9c4610909) (q (ReplayFast.packedGroup 6 0x43929dfcf630c7a3d4a9dec04b01614eee19686f90a061b629dcc1e9025606929dbc6ad09c54b3615892cca76b0dcc1bc86f705794ece195936906ed4ec604b935f03f94ebe097838503494e36086805127194eb620881d125914eae09281e1037206929d4c0f5008a12cc04d53a7834a04c42de434b85ce08ac1a553a586ee03a429f533980b64ce29d1c6fd05794c9631693248caf195c32d872ea7431754908539f8bae1dba9cec32b06f110e621c84370e5d4e6e267876ea73348fc3dd8272a72f4b8422a539589fe11ba9c9c5d703894e4620b938f83ca10229c6c2b500f94e2e20792c8a71308a496a87e104e54b6e286846e823b0e0c1d04047823a011a814c11525b5408e814863d20454e1e27687a2a70b01b40f780eaa7071a9434f5381803601f291ac31b045a021491a531b80da4c6a9bfc6ff0edd4df62ea876ea6f70c0c3b7537988124dde1c583eea6eb1aac186537387fe03aa9b8c32b03e64c1a8cfc1f3233d4dbe36e86db26db189434f536b8d9203aa9b4c6a90edd4d9e27f846ca6cb017422a5363807601da9b0c1fd01324d7e3ce87d28283013c03e4047808e0e6c0a0535da5c211629adc03903564b229acc78f07b14d5e287933aa6ab142c9a1519f8672467a9a9c50b08d94d46351869ea69f142c2335331a6624bda9a6c38107b14d2e2598098a69317542b9534789fe14f29a2c6fb0edd4d0e2168466a68300cc22b51a5a34a09a299fc73b0edd1ebe3da87aea67b161c0b1533b86721b7299cc56d08b14cde8d2826ca66b1f8497b533390661d9a998c7e7265f20641e5434b86260d2c164532da5ee1eec92b532b90ea1c62994c7b524ad4c26081807ca607047c0e6879f24d648e297cc42d08ad4ba608484d101654b962168458a5c71a9c18547ef810a0b9c11587eea5c310cc218872e860b0c143b752cf8c0e17b2944c0772482495a93fd28b0ee549f644185f8a4ef48cc3cc8076a4c3044c29e5243896a48ae42d88c4877f4a7c97b43b7876e1c9c1df47ef86261fba8d9c08124ed4626040928891d7019c915478380ce1e0a473c0f725f1239618a92e291c7073c93048df82a6462246cc3172485235e04392e0919f0c8497448c789e649f20b0c1cf02c11ea603587a8917301c498148af80e24c22456c1cf259d22ae04092e491530c6c93f4897890646ca03bc06300ed18de39a863684e7019c139409b8102026a164c085059106560418194812f020404b4491810e1242231c06908c509de033827684f7019c13d427580ce09d213cc06704f1058e032816282cb01940b2416780ca059a247c087091d124e04384928133020404c439d8e720e722b0c7370ac1159639b85648ac71cdc2b1455f8e6e157a24ac0870929157639b855c8c731cd431c46338e6a18ca31ac7350c69222e467889690e3233c4384885919e222a42ac8df10a91f2646f87c88f03231c3c04817918e205a3d1c8d70f451dee46b877a9093235c454483591ae2122419c8351065209e41a8826902320d440847fd906a1ff23e7c8350f9d220e442888290eb221443a4869910a21a242dc88510b5211e44288468f9b22143e648a39172228a44cc8b91131216645c8858908b22e4422488d917222323c2c8eb0f092276475889c912723ac4494831906222ba43dc83110f5217e418885e90f321e4456481b90f2206a40cc8ab10311f5e45587d68eff23643bf47dd91b21f723b3c8e70ecd231647287669187238c3b34719918a1c6245fc8c30e311e1645f8718802f1e1400b47818f02005a3bfc77f002d1dee3bd8016a59303dc03192c8a5ef019c97b5257823e019492b52b789fe4ada8e6c08d2399473e04691cea3371cec8cd517f80e245fa8c1c10f2305464e0899192816f022405b40b3811202ca1d2c73f074912a604784a8851301bc14442e3811a0b8a16dc08d05b50b7604682dc85bf023416f5173811a45ca170c08d05c115ce39e85728d1f023434740b1811202c2057c089015d02d604480b48af31cf42bc45758e7a15d22b8c73d0ae115de39e857687471cfc1d143a78e7e0e9a3afc73b0ebd1d8e39d8762834b022c0d2446b80e211aa236c07108d91d763a7875ca35b1cfc8d651a3886a468a993c10f23151fbe3f782c8a5934b2403b53258c5600d2991c6a50edd1fe645c87f8a4ab03e492a5321862e03f42088346a5bb1ab426d523f83ae019c91f52d38c161502237c07108dd48a614a92dc905749ac415482f90f220ba3f2c32100ce075c96992290fca231c4154851906221420b0c11b02c14c7e04581ed260d01f6035807ca63b049401a518d809e463298dc1e301d54c6628792eca62f05b40995315846209a2989c701021a0aa4194841d06f545d60469174a6230ccc36f530f8a1619aa986c28d244d1ea6337807c819b1ea4066530b821a009400f9302a613045427f80eaa60f0454982c50101d54a26944809aa6070ad403e53018e0219e23d8c8ab0f61496e03180cd00c6496a97fc08702d14bf60318782a5f703ac083811103914b8e03192e2a5bf047c0ea92dea56f01bc95b52bfa57e080a970c42b25c14be6031829700ee001c13952f7863648a297ac5f504054bce08a92f0907320e4425c8d910954bc6046832701d54bbe1b480eaa5db01bc19480eaa5d7088420f52e983ae020c973c11f02d14b9601c809aa5c7) (ReplayFast.packedGroup 6 0x54567bc8089011a3b540d48f04aa27174c10d81c4aa1b023c04585c92a1954468ed855eaa1f2044435550d8a9a170aa85c03900ed5426461878b0dc9541e355830aaa0b228c4115503916e230aa80c8c3111a18ca803c24b29013de6044808d01163bd480381af1ef153fe4518684a9fb1ac4a7dd28b0ee91ba6461878b0dd153e630d8634a9ef463421054f58a821382a79c213083953c6044808b0ba608540e254efa8562382a76d4650ab953ae22091a8a9d306b478654e7865e08e414454e585464c52a71c32904620a8c14454e180ae02ca5a0cb53088e2d02a6fc70d0e261622a6ec6bd23ea23b4a665359858a4d62a6dc23f04821cbaa6cc87f0bf5535e11882a7051120e6278842b08c620e424a54d58c0a17b2a69c4f5085618f423154d1810e13cc3d15011a02612c48084255852208a412a511b82a60e9a82ad11b0be217dc82a511ba23617d482954cf83d60f940d254cd8e921dd2a65c1112993079407554c78222079c07554c58a1a11b2a61c70109fe14faa60c32705ee52fe11982daa97b52f474b8297213952f6149829f1d0523a647488c8a977453c85c863d226552e622491a8a96f186c31b54b5a95a03ac04583ee93bf111422489dea96712bc2568edaa9631e2c46854af822604147704f93862a0c647c9483589ea1a0407a84af01321e6c41a8492812f4b1404b54ad811a0cc407554ab8d4a1a6aa54c11b023e3b32a53c05d00690b1e11582eb058d529631387530e5d528e06b80d50db552861b286ad293f0294185549d862608ac17382c8a93703a406b94998512525e00f807ca92b1b8c1a7456f8a0a15ba936c1cf24da059aa49c3e5239d5246342837d87e60b0c1f4437586fa03541ba548f87f60e2c1f4548d8bb202b40e45489a9121082a45d15f0ee54ace1f992b294cb08842e78a64a9134dc430a5487809a01f2a42c6b72391520e2ee9200a7d7518c2c985dd28fa0fcc43193eaa903186431a547f8d6e1b9aa3ec5470b26157aa3dc6190d6e18d432094799126221aa31c54728c547b62a385930bba47b42af547791da18644448634a8eb4a9ca39c5fb28e3220c47954638b264a9c2af886511dd517e0a783a2a82f175ca0b4a6d82ae0e8a524c727074528e62e78570944704940d24a038d6a1dd225bca49096e220c43a886928be29b42c89463147216ac5118a02a8c7517c2d68a6c9447288c2ee85472386518c2fc47c98f9221fa524ca4928df1cd446254638b221d2c2388588a88b228ca1d53fb8e6a230a8dfc6a30edd15be21a846e896f15bc25b85c91405299630a860f084225ae9b8841c8adf15bc5248735122e280c22491be922f15342b847f58e4a1d822b7c91714ca280c9fd856f0fea25ac356945f267e29b2a19c63327cb221445047f5a7f6245c3fa8a65140546fea32946294cb11045328595144529969fd8135132b1cdc47fd4650ac91fd602d8441026a23fc03f856f089e29245328995029600d41c387f501020214179824507411fd6a2f8a6d0e761fd444e944494cb0204042824f05e61fdc4068885073a279e38a8636922f4fec4f391bf0ade1104a2f8a6d0e76021c04084bb10a6217444e87cf0ffa29249fb8a6527ca04d40418081010a06d41798917049e50caa36c05b08ad50ce0ad8994a37f46fc9fd445da86612ea229c45300421172a35c52328d3230c3c586eca8cf042405953fba8ba280c25b945f14da1cec9fd876ea8cb21a446253fba8ba280c043873701024fec4f3844528ca12ea9fdd22f27f512de25b85c7147112de04380810b96279c28d8445096e519642b886528c7470c511546190b212e2a2fc7890b3a288aa2ec5c90a9a15ca3c4c78928b7232c8f95459870a0fbaa2bc863111218cc389855ca8ab151c431855ca8a715342bb43dd87ea0f72a0fc0ad283d51461c283a28d0f236c44e8686a89f0db4382544d90ca1592a25d16d05e5512646188a30d11511e44e87f4a88b4fec3b754438e7e1dbaa20c2d307dd50fe2af943d90d2234c3ac543b8d6a1a1aa1cc21b083950de2e5849f0b7950d62e6942ca8672274429543190c6177443f85f8a85f11042b8542d833e16faa15c8650abd50a61b68420a84f0cc420454258f9e1d9aa11c8cb0eb1508612e811c82b305642bb541f839213940fa85130c0150762a685bca5df0d5c977541b8e361dba95ec1f52579506638f876ea82f05442b954158ff2208aa09c13d036950463fe82f2a81f0d9c210540d87be502e93a87c6a8130b4c34d540791b60e0493a83dea417482c3ac540585a60fa2a01c38507d150061b38706a7ff0e041ef53fd84660b729fdc6a514ca4fdc52453f9810e02049f853f7810e02149f353f5919a22829f9c35f08354fc628f84b8a7df07d420f53ed83f206ca9f5c87f256617ea9f4c5010a7203aa9f3c61b0d114f964b593e38d4e1dba9f0c067107e20ec9199283001a09d29efc08709ea1e8a9eec089020a03aa8e9c5d923a603ac04481c4a7b7172c2e153d9913222fa9ebc1fb26be025a9eac42f23313d0e07d80ef01f23d0a79ec319064a3cf29e9c1e702264c129e8c0650b0e231c8d88162a79f010403280f1279a05843da879aa79b06bc04b53cb862e10441fc53c98e7e09aa9e3c6250d314f1618b841110594f0e07984b1008a46229e0c5d30391439687290e909024382872c47508f6))) (q (ReplayFast.packedGroup 6 0x67cad349d993be276422389faa3b7413c23c9050a13744b424191329d8f20f441d91af2506002c0b14e979d2e3a0a754c48b108e234a724c91f03f22752720c6fd0cf938fe42587e28cd30c843f446658cd21c8c3324a67839e4012523c00f08c528363a1877293cb127c34c49b38d5a02b4272493981c6009c49c499b8856123a4bdc1d525cd25c60ae8184928b25147208e29035638fa4a2c9451c5e06b472c4945835e06a4716493f849e18e249cc6a90d4612a2439d1fb0b56279449c86710eb61644037806d077a25141bf873910e627d450c8a31146e151c49f4873a3f616ac43989e5127219cc33885910a46283452a8a67144e291cae184490c32223c1cd8636927347ec4f2897110e601c40138019004a16ac49c899b137a26cc4db85231d82273c3368459138609ac4bd89cb08921184842499b878625168fd85ab13ca1d6c2c8887300de01b476083bd1316260c4c3837f0a461cdc2a3899b0cda26344c9893f8c324caa49cc9e523f616444398935125a251449c8931127e11242a395bb2401291e036806b10d227ae441947d0bf604d40fa818492e347ec2d5897093cb2794439497190e625c44f2d09b1d8d25c6724813510e647ec75491db0b221cec4f2866d128a283452a8a270a3611242a389eb0abe219c446954b12e21ab48f349e5a3f6392409a8ea923b616444f28a47143a56d44fd49e59c9247ec0bf813510e63aa48ed802700321164038806b004a279450089f1141a1184339940f125a09a44ad824b210a11fc73649e590e6146c8fd8591089215944338861111a21b44f295c58c3218caa6fc5472401279651089e523f616442a3920110e6144cabf91cb14c5476e8fd859113ea28c452084490cda286451b85472402476c2b04ea990e647ec72481350b22148c4fa8a31089228642a3856110ce2184446886d0c66537c23c8ea89c93392443980270032116472355c39482299c51395b58a8e48048ed947c9c93102c4398e492b6a21cc038806f08f211fc89b90a0ab6b00ec07d8755052e01dc3cb954190320f42724ce491d53038c06f806b004e00642f684591d513e8e2e594429c9321cc07180df00e201ac23885ed1d61391e0388e4708f211fc7d14e4780e201ac72484711c8d452e3a5929a928b19c43368944a26f009c00c84589d8f01c4035913708f23b1a4a2c523128942ce2a3855c9d831d44adb497b92f609344e14e5780e201b40358ec11cae1604758487390e647ea84dc0e301be17b2844c27b0f76058a75ec0e301a214f48f38e8181c603442a086a90a7921ce84495c101c6037c038806f00d617b48a5867310e642cc74090ab0e02426c14f95b490e7570484480df01c617b48a586730c76164475e95410e0216ac4394ebd80e201ac75e912b052e56d28a5c63b01c60384068807100de150436e90b3225618f48a55089ab821d6c07180df01a201c40358027003216ac2f690890a823af4895845908ea4452844c02700320094339866d127e280452384592b6e11241358993049a422293ec77724fa23caae0c7510ebd3a5e1468e96ab7f17340cf81c2ab7b17343b755bba3b61572adcc36704d156de037806d07060ef2adac46112613a660378e99053e0a748344e9980de01ac73a82991ccd21ce013801908b201ac4398a01148e24fc2248293052e3a32439c06b10e618f4230893105260a5c74c4873ab6a24c449689390a8e11249008485108a21caadac07100d60a4c14b8e8ea6571d349959200ab67151c90085f910da21f2aa0c0e301a25502ad8d3c906194f2e0e893caab5f1034149834eab5b0c5447555ab8e521cb412155a985c6569e1c583eaab4b17340e455a38452568619182748aeb0084013802d006615442ba559fa35611baacec65529ad566e36886250cc1566606b80d50dbd565e0888417044a18140c5524b83a2103c925484f89221b1443c884eab2b075408f8162ab2701940ee87aaab2310f4397558f81a2033c217805b0069563618d827aab171cfc8ca5589844614d43085587878a3092ac2c06f051200ac07555838c36188466955818a9e115aabfc4492afb186c319557b8ba61842abcc4470c6555de0f294acaaeb1a0c9168772aae7167cab8c44928ad55be38985590c6d55b624f84e2aad7216c4475569812a230c42c84bcaacf1ad430d9565a8661a0aab1c5a928b9558602b80b6a6db023c046936caabf19e43af555d910a22d2aadd1a72901556601c9188aaaf186c94b46078c0e14f2aaac3a72aa705f4210555190da162aa9ec08f011200b400d953caa9f037406d808f011a1c8c3a79524aa9b268c09e8920aa97092c31c5549889a46a2aa3c51d0dc9551630c873522ed4d6e0e6935aaa871d3c3af55418dea1502a9fc51f240554f622c84dcaa77146c2fc40179036005aa9cd46528f954de2d68760aa6b1d1c2cb920a9f0317447c0553386da4852a98c221083954be8af8774aa5b023c044802d00361a94a8e552b848a46a238cc7192a5321a42ae55278bb21382a92c69f0d421a8c36e55238d621dd2a90c4490ab9547e047808b0a8a4f6a7c0c6a91f01547622c84e2aa37022404683672a0d544e044808b2a2554667be81ab1da1240e7bc8902aa2f1d9c3e781b4aa2b5454124824f12795456493824b13213e0604780890a6613827bcc08d1ef254540d581ad1f01) (q (ReplayFast.packedGroup 6 0x3e34835908303760a549d6903488bb021c040808512ca3e4433784b70c42257422e8688949f067c2e049539302518430388a512b212ac3b68a4f01ae04242548033004210bc21d85bf2c9e25b405b81bd0aee26044ac84ab016e09b44a94a4f92b212ac3b68f4129c202d4059801f0042015452784a901d213f416e8952a01b1db47cbc19f13ef16fc39683ee92a725643b68083010a254c4ae900d20ee41cc0dd8611206617d4519844d13ed25764ae844513f92576127895c92cb0934124896492a7020c0438081010a12ec80b885310ba067c93a87fd1d22254a7a0d64f114b25640438081010a2292748c083010a4ffa527c05328a525b606a80d705ba00cc2544607a8c226044ac80870102021430388a592da1fec52746079302518439c8081010a40643038e91048a1d9ca0888a49d230214043907101023cc439c895928de12ac7a080b700a63a427a0c087010a020c80d80811e6206f4748c39b1f2d181e80c898128c2594439c946f010e02048e6860701aa0b7416f801f006608cc73d86fd020e3d8273dc0d70106021c0408e7b1e4e3bec78c8f4107ca0a344aa8f9102160aec33786ef096e11bc9df4e7b81ae25642558083010e040c05b89232026403c7488f91057619bc37784b708de408a491c1bd07ca248a303c9810e722564a30946f239a4064b2884ab010e020473d90950c0e099c81d8f60a12b020404386fd1ec1181e04080871e32020c77d81ed1e4e01fc7a0828d1f2240ec15d806b1e161c2428094ad0c0e2552785c50f066603aa4aac08701023d2c7a08f0b083e1044b248954a0770204043866f0dde12dc35e8f629cf747344ac84ab0106021c05a80b3003e012c02a805305ba0cc419389232026403c748903b1f21248e0d38087010202140dd8e7b1d2240ec49d89231f22511a81dc739010e021415d901d8cde595c25b4f919276093c4914e919d2239bc14a907c9d230a341488e909cf741ac84f8f91212a40ec73d829b275940664c094610e722564a3784ab010602040428507095200cc010842f087a10d42dc96551dea405c80c946708e24072b2bc621289159560418081239a0b8416e80d506620ccc05983eb1dfe3be477987272ca718f433584b6aca31ce44ac946f09561abaa37c6ab28de295a452c959010e0204b2788a512c9593e4ac808701021aac539c8a514ad25b653986ab12d9593628f85f892bb11344ae54619302256439c80870102230ca30851d12b1592e2d4860cac93093c4e24953810202144d3964512a5591e110860eac8b093c179522ba45612ea3fdc24f05e658e43fd5643843655eab20c19f2c0958fe39c922e93c35184461495992b21ce44f086a90d4a295c527922f010e0214a1d53f7a7ee093ca0888a6a88f0bcca2393f693d30e2c1dc499d849a18d24acc99d13d21a9c352895893d3267439c89e90d5a51bc4b6563d83ea58ee19d842093d31ce4a3789e8933b1ce40408085049e512a4c0c99d13021a944c789990e6a51be91793f6933b58ec4ce898f010e020428e84b910b651bab1dc08701021a8c35489991302263c452d3f7114a58e642d8447097558de35a86e6ac6b1864abc56338ce2550ab18c4470c7158be30d9578ac5b22cc373562b805e007413556298e56199ab13c297023600ecb139239018e02ec93bd27704f1589e01d82970f7a46bc919879704f202f403b56258e5a0ef29d6c03b2759588e1c283eaac430b9c990561f8a120ccc34a86d8ac3b08a41478272ab1b08b4ac6551180b20572805c5472016165ca8854e9889a52da805c5970a8e163277ecefd29d2402ab0dc5cf0ae558663a9846aabbb041c17f8378ab8f11e4aee509b87de0bdc8dd4897a1363afc44b8ec2a137571c84d5617827a518ab0acd05089a3372b09cf511d56025e01c8096ac2318e4b07d55d0dcd5836114832104e54ef608193bcac172a5454d844d152d582615882f72c0f08cc13456058a9a16fab01c1ed1445580639792e12bff18a401a51618e8645843b955fd885a45fa247c427095a123aafdc64d25b5473611c91cc812f03bc04b8076952303dc03b4a818d4a18ac24e869894ff29fc5408a91049a2a6a540c24904962aaa53fca7f1516093c54055f986e61aac1bd55f78ba6552a9c5c03b01f201da36bc1d127151b5636a80e90dad57d6391871d0e520aac11e8329051157ce02b80aeabe3008423355efabde27d42cd89f0abdf16842cb8a18ab4318f4ad055ed8bb20722af5c5d50aed57a6431887f0c014d860209360a65708a499544c7804e00642638456a3ef47dc30055e78e7a16baaf2c6090edd578e0e780fd02d157860d793d781e24f5a8d8d1b108c53c9e04080871e4d577e4c3846113253bf60d781a91df94cf60ee933cabbb442c23f912c8ad301c47064455804e00642e5856908a9576e2e584e0abb301c400c802527923742aebc1af01e20262addc0270032173cadd5361835e4d82731ce611cca11c473155d5804600642d4815caba7179c43d87beaba31adc31f55cf81f20a5418a87a302d21e440028076ab9b442c2409132ab9711d423d911cab9311fc6fd55c788f611e48a355c3845a23aa948c31b25214e261489388ab77174422a55b59d6611cc75555a78026118aaa5c6ab0edd4cae14695aca5cf073c1015201804e006439e84589d6b3ad42588e3a93bf) (ReplayFast.packedGroup 6 0x3d8e1e28afa9ec30f1457f4f5f9592312c09e8f5d870250340da4f4b878a29726facdf50edd3c9e39b813d2a2d22b66d58ddd1b8237b44568d689e470ccc36d4df5a99e1cec20d8f27034a078479185af1be93c9e39d81a1044a579c7918df59c3a38524bcc2f9058612344bc802f03460b8c1998df49e47164479185f10bee41542ad8f889e473c8c88a85f320a12fa634487150c360f7c5f44df58e6e1dbc383873b1e4d25e617c89791bea3d2a1eec3dd17d53d2e3b787070e761cdc161848d1e4f3c9c7a58f53a3ea516a70ecdc30bea3872793c7370b423d2a6fad4cf05f237d40f0841b044937d6199815d011e1dbc39d86db0dbe1c2c31d87a90c9e37d42cf8f2701d607a42d78d6b1bbe367cb138dac9beb36f42fa8e0292f325e4a678df49e9731146218f41a45e50ea79bcbfd17f62fdc8f9861b27ea1a22791c55b1f5e17cc7c34df58ede37d470b87711c3525e679182f9066625e40f08f2727b925e619994cf05ca25e2793c449131925e63b7841f1b8237d46f68e170822074407e83170db625e437085df24c93c8e6ff876e909f13d44274f1f81e24ec278dc0f323653c663a3900a9e2703c49b04f118ed256c2782c7492ba13bfe18b95ae9df70404a4a4ef981fa494a77ac1dd27a13a1619093989cf70c5491448e581f22392737c5132b8d38d6ae595cc9c631744a9e41d983b20652539c5cb2ad9095601e8254949f03d49a549b3822a530a4c0c32b299525ce0f394d492cb0454966496380824f3246cc0fd11b1235e27888d6918f01a4463495d8b9a293a4acc5c92c81255602e9608891f13a424749538082575a45cc5d9136522ae2e8952c82c301940b048a5821a22e2429c0ef11551fee32595f48ddf012c984468f865e45ca303c6ab0d461aa405c860701ae403405a46078d561a8c35480b90952403401080b6817325b449180b280ff01fc351946114ae26044ac8081010e021435387fb12e5027602a826c80ff51844c088a500fe02040438a7312b101fe04e80830102021c05c8efb010a3cc43038f5f0d5601fc07482df07ca3d2c347808701021bbc7b0407f8c0e027405c88530102021c7af898128c222943b6876912a601fc9a28f6092a7020404280871e621aac8e680d505ba0b7c00f82331e32254c1b78e7a90a71aac0418081010e3bec0428f311ebe00cc16e949306663d2c347c7711ec501fe04080871eba1a3c7a986ab010a3cc44c0807f1e32099c119885305ba0ccc193870880ff01c40408085010e3cc435580831df6254c03f8f6310a61c2497881eb0ee23d2a429c66f08dd1a3e0408085010e3cc435591cd13021a3c78c823304da013c23c8e388d1f117c79386ab010e02044a984791c7201ac03f93bf096e19bc332407f8d56020c04080871df60214798807f0de61a3c19983e501d607844aa40b9930251844ac84ab1e8202e435746f189521534217857681732604a308f41013a2564255876d0ed2020404280b901ae25b44ae40b9930251843038f41013a2564255876d0102021405c885312ca13f428485051e663cbc4b18f110de211e471a49638102021479980831dea3cdc1cd8ed503723c1430885f512c6093c5194965813a0214040876d13022564255860728c23d0405c88530ed22576254842f086a3cb4797895d268a3ce24aec081010a11c47994853810602048e682bb01d2142428282dd05be09040cf85bf1de63bfc77c87252ca50aee2548033087650b417040b99302256439c8087010202e415d851313c10aee4c0809d010202144ac84ab1e660aec01084a90a0a3cbc23c8e35009e0134788839b1da90aee04e8081010a3ccc4c094611e82020c77a895909561db415d85090a0a3cbc23c8e350de23c441cd8ed5024a06040ae85bb0942115c2b846f184ce0acc1578708857702040428f33095210bc21a8f2d08e23cba05cc98128c23d04452895909561db43b48087010202148e689230172144c378934509fa12e42548853086a0aea491c01f0042117616e80e9095102e64c094611e82473445289590956117449180e9066612a421a80b8924747344ac84ab05ba00cc25485090a0a02e64918087010a1bf433280b89247021c04287090f5202e625b963f017111764c094611e82256425589230066117425480e905bd248e4c094611e82027445289590956020416e826d01d20ccc19384a90e1210d449189531e363c5c23c8e3092a725947c849238e72021c042901c88bb2604a3086071e82473404e89590956020c0408033046612a4284845d1e463c7c77883e50ee23c4a22ec98112ca3e449d182b68577199444e84b701731884344409d9302518430388a512b212ac4a9964f0d5e02e4084876d020a1844081810701aa2294b2789590956021c04080850576027422e90d1219e41042fa896327ee28ca22ec0d5114a473416e82df006608cc73d42bb810e0214ab080b7003e0b748628e8508fe433a05cc8a52c9e256425586af12b21db43b484ab0166015402580b5034e1ce405c80030182020c0438081010a0aec868901b20e23a140dd8965208201dc3cb87d703fa17d44f042bb895602cc02980550096007c05a91cd05ba0b841988333064e25744b28f9108ba4d1415d445d895602d4059804b00aa014c4ae94e10e1211742bb872d12460faa4aec1a70106021c807907d1cde)))) (q (q (ReplayFast.packedGroup 6 0x2fa2624c73b18d21cec79b8beb20fa30d2412c7371f0e31249ff88251106507c80d4c4998920f146364c699172144ca4681f518d222b49ff91e5283f167ca0f4c6998d231cc2cf87430eb2150c3004f3797ea167c79b4be98e6e2fa2a3ac02504664bbc187546f8b96067c8bdd17b0b7d51862ce921ca8b7118431f544787ea31b255ccf8715721a1aa22c5dd0b260fd40fc9474a87711248e1542d8b3e3072264c4c92799479e8f385bea83321a446991f2a823119c335540d8b2604f40fc95e928f94fde17180e100694fd60af858aa7a316443b051e78e3e479a9e6c5cb277f50642df53b18d6a48729d6cf871e82351a9d1cf871e8233f29ccc3c519114b3639c9173827a53ba838c3c51929408e57d96171a393ebe1e28c989b472bfcb0b8d269603165c3ac4ab98d6a30da55bc8a311e21dd255ac06b030913261e084c894e348a46464a63878a351a3e5c5910aca157409e854715cd0f9e1e28a7687830f041f3906b2082172c24682c30322125c838808f20aa403c79187cb0edd243e580813d1a151f2e39c890f1f0e2ad43e5813d1571243e39c8ab70f9604f47d747cb9b42365c3b88da287cf0f042e5849709360b0c047848d0ede1f2c79183e7059e068c2e592cc87cf00646fa904107cd1f2e2e5876f059e068c1e084970936023c299860d0c221f2c06880a5261a00d23e5c1f50b221ce40c882c3011e123462e806b00e257546fa890f0f9604f46cd84751aa10f9e037871d0e3601c4335873922e6243c5388a63027a1adc6d143c183220b0c24683e70782408a9b0c7330e6e306a9a5c6b72999408e7c88737204541c682a85330c2207840d2802f00460b8c97883330e0d0f06047849707ce415480785cb0ede1c841e0907108350f9e2e584970936023c0d183e707ca0b3c3b783c1259b317401a8535014a1844272811125994c3629b836926131394966c05d061d405e7c388c3288a34ba456cd39078a328a264d01709920644161848d115a3872633cc67203734c46cac3c5193d319e39c8f86915b22b44bcc739280e31a2484c45909c922b639c8f87280e319a264d0170b960b0c246876f0e6213246778f8719e5132639d82cf07ca068c80b84c9092e126c04784ab05ca22b425f890918ba00d407681150226043c29b8037203524260c8801900c201ac0378071131624244bc9041027a3652456c71d0e361cec16783e50346405c26485cb092e126c047848d09560b942728441259a317401a958f00ba0144187836906c20d94791867d26124c3445694e708ce1982936c06524d922b6456813d15d6559c57848ad9aea364c03388aca61b2db41e18ca2a61330a46169567185d4b360c8801900c201ac037898b121225e4820813d1159494e0fc91f6a45f0f1467f5229878a34228f2d27510f92fa63b388c3104e228c5f44b3d878e2cf28d9c34528d145ce7c388c3288a295288ac449296d43461e18b52a19f04f457f4ab5a80e2ad255bd407156d4316a038c728f9704f42b287cb0361243e4878f87123140ce09e89970f9615924cbc1f9036126364c68f87132d270e4e18f871399405e26485cb092e023c80b906b030e40ca84fd0831f0e42562cc8ce4a10716646744187a0aa403c2a0906b20824ee483b933f203a15042d79083061e08cc17183330e0a4c9c0c3508386c601f40c34c478e72501c623507d87ea11246f9507786ce106a839c239065e0b8a838d2f103c21072835c01f003a0b8c07281a4a0ab035406982e3005e0692820c12502b940ee4668758a06b148c8f250338992172c272849b08b1408e46188db114649d45f483dd17f540760f08224a02f13242e584970936023c25582e503460f9c1f282cf0ede1cec1e08c5d006a03b401b9017022a044c087853720370c3c791825f0cfa371c6fc8e231b1637c46b78e2703a60c5c03184fb2311405e39d84e500ba0c3c088836906c219f480b50199b0a36242fa8d78a02f371c71185f51c310f0638d806d00de0f026cacda11b2e36646c98d9b1aa2077c022832109ee03bc8c448ad9b4236746cb8d931aa213b407a81df06425562264c5cb092e126c04882fd05f2132426280ab014a22b46ca4f899c3a1ce47c487391e4e405a70ecc291f1a30b26cac08f03220b0c24682e50ede1cc44bc8c5d1c3a36547c4d40718ad36560c889790e620b0c7c48d95027a405ea038ab29b2b403c80c80e506220ccc1978a23044a368c6c98d911b4236746cb8d951b1e13ec03381df0202405a80cd00f05c603ac0178239039607840ae8d931b1e36446d08d9d1b2e3654033832101fe13b480bc41126193e26807841a9c3b30a47c38c2c98bb0b340d080ea92f3262c4848f2713e922b617c809112f23e244564c5b95be0f1455f48ad858612344568f9095731ce446d9407113a50ec62e48ad8e724ee4047900f03220b0c246876f0836316c3d487671572501c3e793ed188d1ea639d87070e160ccc36f82e30c9e1ea401280eb0b5e07844568dc59c3a17c42fb8dc498b7316c56e8c8d070250349f6500f8662533c0f5802301d5402e39c8fafa80e316a7c8cc13182e3e3639a8f869f130b0c047848d03460b3c01a8df5940e260c39c8f8713f525e639b82f901220644161848d12f237d40d18f889573501c46d8ab9113a50ea6fac15d1be93e267939407156e2ad47c3c61b2891) (q (ReplayFast.packedGroup 6 0x263c4cc4d7f878a33646988d1d281a40cc2598f2694130b0c47e848d1f2235fc99f85c71411362622690b294131cdc5048c2d155e2fec61181f90b2626a2504c7371f0e2fdc6148c1f0b2628226bfc48d030e0b0c7c889010e6e2ae461a8c2318125564580c547089a53b255cc7371f0e51248fa8c1f0e1a232c5804ab597ee3e1c5fd4a3d87165292504cf87155630a460f89fd83f226a62ee91f8934f10d428284a8933316fc39683ea931f0f949df4911922233fc7c68a70923716842cb8d111f0e3432488c9111b4634e2488c7391f0e408c69849098e7247d2480cc391f1a310a47ec5cd042f067c9df41878b96061c7cb821691ef0f0c5b848258b2e2b821eec40707d10f063a187491a8108d61e18a8e842f023c0c384970b9627dc0d083c1042e0f7411a47a980320094185830d06c609aa262c24d2aad0f7600c9041232e01b455a4235811e061c24b85cb13ee06840d1849b0469085e299876f0e421c6c1f4924525de1e3c10b4235a5de085c1ee8309061608d426283e90f1f0ce438344c99ea62ff21eed2ef006a02ac18543c18b96125c047876f06ce528438f872106120c2c2df83e9098a02ac0d083fd28021c2c07586df004a0b2e337826a842f4bbca4f80ea830f061c05685d90992020c047849b092e2094a37821707ba0b2c3c7819d033224220c3c3c10992020c47b80810f5213142e58497011e1dbc0c38d768f530f042e584c9058612343d488fd12024cfc55c49018e723e1c7a08a5691fb020c040899912363c9c50447a9891a0b0c264808311ee02047c485cb092e023c3d491e7091a0b0c04180811f12023c82a906b208240748078901131e23f439c8f8713f923f639b8f871222271447e89a6931f3e344c74901810602044cc891b14123d7c4d488fd83f204f41fa8f828f531dbc1b3871f0b7e41549dc906b0f5123de47b83c187824f3247bd3cd07ca068c2e5849709360b3c26480810586023c24688f7098a1dbc6c48d7f11fa00d462e930d1e461dc46c648f7a79a068c2e5849709360b3c26482c3011e123447b88fd006a317405584e500ba0c3c088876f01021cec80c8a3d18ce387247ec8fd1f1a240247bd3cd0346172c24b849b059e1324161808f091a4cfcb3688f7006a31740558365261123de48088f911f637d49d688f6acdb4f341f29076acd7175425f8916acd316743ac56678b3a3d4ab32c4fd0a81598e0bd82b6acc31c1c1b1867aacbf13f4306565d910a52dab2dcc711965150e2fd85430eb14c7604785710ae610bc98e41598baa11440ac565991422214abe542f8b2250ba55ccab91f1a1ccc61c4f4b8b5615c24e1c7330e6a30e24c6c5a50b3a34421f3d655131a270c1f38f871e95595639987391341594e19382e2aca307ac204564f996a0f0c5c0564987922c62b20c02104d5107e109841eac7f0d7c18756278aca15741cd956eac1304d4a4655f58b26349aaf4c20701d5575e220957cab530fccad455d184220712ae6c70d0eb1572e1478640ab8f21a444755b18ea60ee2ad7c6b72439563e1e28c8aaadb044c2a0542ba89250ac4705419a832157aab3c5090db555863a1920b2ab3165c61153ad8e7204f49d6944911c21684a15c713285554f62d08f52aa5b1ce47c38f63158953560fc81b6a99750940db54c390d2158aa4ac6192a0151d6a328562a89b148c8fb541f88e618faa03c8b30dc94fde3a486b70ee54e8e30d899ca6675204373828d0c8143168628d06a3cb1d3c33051b39a5a45eea5c8cf2a1a30e2c39d87510e5d431635b8d00a0fb1ad435e8d02a02f15742c484710bf1402e8af92a69e6f017422c4c7187860f145bf4c69878a32325f4cbe919193126442957e97d33e1c6444b2d8a5e25e628487068993023c24d84970b961324056882528de085c3c78191033a06641ee82cb1213242439c82c3091a501c5f44909811e31a40568979064e4bc41718535121125e605682c3061e08cc9fb825f00ba312445c851316590b2e047849b092e172c056946f0f1e0674412897905960c3a625ccab07862dda624c739280d2cb639c8c71189646cc596497987ba023c24d84970b9602b4a37878f0332085c6348825267e4bc40888115291a139409a897908821ce40c882c3091a2fa49d19017275a402c9ff4be98e723e1c7a08c6a92f311040c882c31e6e2fa44bc8c4927fd402e2d0944d104131264108865201616842b24be9878a312a1eec08f0936125c2e580ad28de0f743c7c1c7038a16fc2aa878f061e08cc02c93f68f1f31a4088820725e10f7610b882528de064416183dd0f1e1cd439b8c129213007c484478f8586123455c43dd982e2fec39b878f07b90b2e11982e327ee03545f44217a8de31a405685cb092e126c0478c490596085c104901ba5e2106a79bc73921890b2e63480ad0b96523416581c4989331a41988c4903d608240e24c69804a03841714be980ba150445c42cb833a066462482cb064e2fa49fb4c4985c603ac1198365061d311e999841497d301641874825815a125c24d82c3011e1234a378be9032206740cc882528ea0b8c9fb8331064e0c3c12f841b18923e4439c8f8721a2311a624cc17191a0f0c5ab4be98b9645ea412c08f0936125ca3780ad0b960b0c2468191033a0664a3a82e327ee0cc4193830f00b2017445c853308361dbc39d8c49104a) (ReplayFast.packedGroup 6 0x307a3d4c1870172473416189a7091a25b43d4891b0e6e242457f8cdf1a8a17340cf81c7089a16fc09a88c50a8a530a484cf8728921a1c57d86170c421ac42e6819f1212350248dc7a9030e1cdc05c91cd0586269c2468ab5174e31fc5648ca90b9a067c0e3844d118a246c09a9054974f1cdc7c394490d0e2b1430b86210d6217340cf8909194d2ad63d481870172473416183c50e6e269c2468ab5155e17340cf81c7118a16fc48d813510d215142af4ab58e6e1a1ca248f870d62185c5558a090b9a067c484c66b0e4a16fa3d4c18712da0b0c24687a91212320c6598bfd195a2ea430d844d27ce093c9f286369213061c3d4896d08ba248c0d3815d0e6e0b0c4d3848d156a242455e496d92da2444254803305ba0c9c19987070a7a171c99f4abd97c6337c62d8d44922303a427e850912f2481c38149098e6e0b0c4d3848d1f0e242448885c718ce512434396570c2e1ac41f38d2a922304f4161848d267e1cdc7c38d3112224af4a154909891a0b0c39b8f87027a07e4484876b0b622444a24838b0ea2185c397491197b633643b380950f9e06da484c1f90bde123416187371f0e04f40d380b912da4734484901d267e3b3c5ed809519b1242624687371f0e269c2df87250e5210ec4888909095214243354ab58e6e24045388f870d0e512450486b10c2e0f9a3d4c18705861ea424691e50e6e2ad455e8ba718fe32a462dc24f16030254a254abd827a1d5439b848d1f0e319c5d18c7b0b8e0254a15930912351ea60c383c50f51246e2c88737091a16fc21d891b2cbe12a23d4c48d134e0b0c8f28737239a29c47c38c290b8e1ea2538c73709891ea67c38687289228243588617283619aa22ec02f00621172262cb91186a3024226809524550b3602a80b0830f0b340c3933f059716d49bb41878f52061c47e82cd059629c40c388fd0f520b3416584c518b62a92262c18711fa1ea416682cb134e123455e8739160232443b38c7119ee3d8438d871d19fe48c435886bd1a0a19ac14184c516b531c61c5903296031ce41e28c7511862234b178c88957b4d843e5cbff11862234b178c128e2f1c5c1ce47a9830e45cc3d48abd030e23f416682cb0e6e023c2468bfb139a31fc65185c713ee0684654844d118a2c0443492ef0f96597a55ec737091a2af41e28d4519be1134580836318e12af639b956118851ea60c388fd059a0b2c24687a918f22b3455e8ac50c36113484f8597158131e639b8c79118a230c42d888d078a2bec56a844d208131e655891e70b2e2a9a59bc3c7166d1ea60c382cd0e6e023c63c85c713ee06440d0922f027a1d9c79387cf012206c418587a903ea49129d6c4fd0c2148be39b848d245e4c362d18f52a48b184427e92ee98f3061c47e82cd059631e247bc3c511ed45ce0c388fd059a45cc165c36712f20c2418584a900aa00cc05880d50212500438582cb0dbd40ce3e7883303f20fbc1f4819107e64fb420a809106760c2a63cc2cd030e12348b98c791a72328c1e28c2c8e2f1c5c2b14c798e6e31e4698903319a131e639b9245193e40cc63c5245878a4912984c1911e4d491639b8c292066300a8b9c737030e23f48b991e51a8a310c66f8aff027a113446288692bea15928b9c737059a061c47e848d23ca45cc57d903315a945ce39b9173195a40cc64151738e6e07e49178767027a20cc3e78997036e064404883ed06160fcc8b9522f8e6e30e46069033918a230c226885b111a12ec81994b6a3cf2aac551861b089a427a8f2c5a10e6e3d4a8b9c33b0829427e319906ba2e247ca82ac8690ac94106a7484bb20670914048830ca047301460390198d7a48c2538ca71182d2cf61e28b3ca01f0b049de830e9f130f0c5a64f83878a2af27b1c3c518f92cc61e38b30962f0f2458b4f618b8e1dba4bcc4fd12f13d7e2aa81a30b7d3d064429578859b0b34791c36707f6106a70ecbe90ee937d68f08c3a993313f42544c5d8d7a53345f4c3f308352c06462885b09760244a95830e941330d4b2b8c3293fb0f1463f498f99b2168466648ff878a31ea166ca090e720b0c0c389a711fa12341668be911fe3e3456e8ce9131e1674684933f0b8e427c679498f8e720f14684933f0b8e27f467948ff8e7233ecb2b8cf928921a1c30b86b1245e0f9e33691e4859b282439c82cf059a0b0c0c388fd091a0f9c99f85c70b6a23fc2c8875d12123e34580844d131e2bbc2c98ae6931f1ce409e898f0b3e3442580ccc90b26333a484c9092cae34642c98d2c921334ac2c98d1691ff1ce41618c5d1f1a242409e88ff193254e4651490995ce2c0456948ff9f1a1ce409e88ff199224246674c5d98ba32a468c8d2d15ee24260fc85dd1212536262ec7390586244457591f515c61774476874b2b521dda488c739027a50aa1f3ca090e720b0c0c388fd091a0f9c7c689110b462bfc66f8d27027a11344c7c54728e924467c687391222326470e8ac892233e3439c8f61027a0f1466f88ff889a23fa1f3ca09059e0b34161818711fa023c24689110b8e263c6fa85910c1e183408984fd07ce31726fac7391bea32545628e1d8a8e45ca6facdf5027a3d8a6fac739078a34746d1c54729dd24466bf87390586244448d8d310b2634726bfcca9078a3512488c739058654b409e891113333254a9c8c9e92230b0ca968d7f03220f14ad48910931f))) (q (ReplayFast.packedGroup 6 0x3e0a820cbc30b4a2ee280ed2291f2e1ce41e29017974e33fa7cbc3c517853e0e6088c1b26c2365e2d28f5290eb220c43a88690e96365a7a0c5dd2535365e2a385dd202d364e1c58ac98ea60ef247ec5bb0e5d117639b94ec842f23f422e82bb0b96061c5648217267e2bfa564c5cb042e172c5648d93175a4cfc5504d93a67e2ac2564c217267e2bea54bd2a7184d246639b88c3111a445247ec45d0576172c24b808f11fa2a5c6c985330c22085c48c83c519462b226c9c5cb042e1cdca9e8aee952f364c22e82bb030e172c3d48217152e2b126c9c3c511fb117415d85cb11fa085c55748fd88ba0aec2e58d970a6618342c88d9311f9368610791d49b2f172c10b88fd155216846c9d06b2afd23f647e8aaa914f07d420587030e161ac419686df06760444341875306e6229c1418833082a0fcc4f44c798146574222ec2bb030e31e422e8c710b96364c99f8a971965364e2e58d930a6618346cb85ad0e6e238469388652875365e2d68d449b2704f439b8d930ea2316c1e1876116da16440fc91f90bba2d8a6c9c7371a722384432947d1a4d328e3b795890e42328a654c36d0e0d328e10791d501d61c1c1fe8ca288bb0aec63c845d195135fe299861099531ea409e87370b96125c047848d19521d9c46187cf114635fc55a83fb267e06440d08a5d036247549f74d7f995a1d4455e891b194d32a62e5813d0e6e125c047848d11c2230c43288a307862af46bf8a5d16f23504654866f05061d4c299870b13d226043084d7f8ea2316c3af866d16e532a6698947d1a3926668ea842088bb1cdc22e8187057631e42e58a97027a1cdc2e589990a66184430681f50b2223843b388650f9e15940db8441012213924ccc13d0e6e0f144cc4c798b9631e4638933f1885316e3a88c5a98f31ea463c4ca386660fa263fc5330c1931e62e5933f18e230e21bec37d0ee931c639b930c98d314cc3814c6786de0d6c0754bafa39a27a254bd48f07f61dbc8e6871b13d11a1e2c88f52898b12ecab58636887b2234abe42bb8d0e13140c382bb087a2a9454b8adb15ba2a8e39c8ba6887b061c15d843d177e32fc04a8c17091a33ec39c8911ac72231221ec2bb0d0e061c21e47cb80aa02da21ec48d0f96244439c88c311462af421e8ba719fe2a6e8f08cf8887b269c2468bbb17862ef4918874f0cda1ac4381843d0cc124465c38bff1826306c04a87352462231435886bd10b6305425c866d23d51f2e3e58911291e263e3998ba7273124461e2948f17391f2e39987ca91433d0447042bb8d0e13140c382bb1142263c0c38687098a0aec450848d1222228439b848d1536230c4518baf10ae2bec55e91e115e92a6e39b8a9b2c162a7a488c4c51222523c549cf8310ae0f145624911898a0f14a478a9291432abc551882d1555215e2268737118a23847c3885b110a12ec17594e8898b17347cb42bb830e1a1c15d84c5091a244409e8737091a27f44508cdf0e76523c1c5875110ae12a45d9c43b2b2127f639b8bb317b2113446288690ac6151c5e449118eaa1cdc48889fd012a231442d84bb089a523c6bf49fda91e27f2488c13d0e6e2ecc5ec844d118a21a42b285971791131639b848d0989228604a890890bb2af45ef42cb9186228c55e42bb85761a1c0c382ca90af035c48843e7827a12ec42b885d10ca1f3c2b194130a8a06442df42cb8e6e1234462885b05960f9c5d780951141316e339875e975f1cdc46188a3091a2af45d38ab999b2478466943e78e6e230c451848d07ce20b45ed8abd23c22f5a1f3c8c31146269c2468baf176a48c455e86b1176219b41f38703087b10f464c42cb85962ae4a47813d0e6e1d9c4628869175a216c3e7848d11fe025479384b9036e064428981f50b7e18442a2855f1893165c2d08d0c975b1cdc5d3c24f2aad2ae6a47873717360f1455c8ba297370f145cd4ad3975a07e45cd4abd8c421af434142bb8d0e0b2c15d4ab9889a2a7e30d950085770aec0c38737091a231442d933f187230345c9844d012a12ea48dc66d0ebd2426462885b1143111425d482d889a186c39b950085770aec3d4c73708bb312447042bb8e6e242211fc45d124602e48e682bb033e071425091ab0b7e071c11f872502e20ef2343c18701721ea4343882d11422b742e6819f038a4cfc684821318d12286161848d11fa3e3456d482d858612345ff8c171826186c9f38f4111411a1e3d481870586246c39c882d0e72473416189a7091a1a1a48dc48d05861ea47c8482d977e32fc62d8cfa8d0f3e3465d8bbb012a595c3438767118a33e435887fd10b6199417984bb0cde09245a047a98f5223f44168187239a269c48d8a09955e263e54f8ad315ee093caa4491b8586123455c87370ede1c7c38d871d0b7e067c7c696570d0e4abc57a482d8f52061c22e892301720b0c4d381a702ba20b448d898f0e6e2af455c933e931f0b0c246813d0e6e3e1c46294490d0e21a438986b10ac6157c50485c7088a185c4c783e72b05282699f876f17b6336404a8d74923712345388737134e123434394491f0e1ac430b8a0907ce30e2416c2c3091a246c09e8737017247344d3882d157316d455ac38b07f60faa4b6c75313d120b620583d50ede1c7c6cd8d931b4235d42df876700d213dc040819107ca1f3c0d88d9703a603c4190882c92372ae45384909aa6a) (q (ReplayFast.packedGroup 6 0x2b4c03f8959157215342e485bf0992240439c84c515aa2a8412788e1110a111ca5b44c580fe15342e489590b7e2b4c30d8ab9099224042468a9d190613145d44a9d80fe15342e489590b7e2c14569861b15721324480848d153a2f5466884c5849e025422384c4953b15342e485bf03222a72569c07f12b22ae42a685c90b7e1324480873917b62b4c5c28cad12b22bec39c854d0b9216fc0c88d31118a07e43e68997026a15cc68e859113512b4e6568afb03222c1466c8ad31a6124060c8848d13862e4c5d68b85156230e45fe89c318622384462890103f222143e681b1036604d41758577088252da5d6cab117fa06445828c0d18622b4e04a88c50f9a4fb2264c07f09922eb41e28bbb0e6617242a68ad2977717245d88b85193d2ec63998d96975b01fc5cdc54d0b922aac56ec57128ba10bca364aab8e661a1a25dc8c5012a1f3442d84ba89931ccc03f854d0b9225642648aab15a7186c47088cd110a1d0c3ac942f0c65132655c807f0a9a17242df8ad315ba13245c28bf489931ccc2d284c895bb1ccc2e488e1119a221456e8b9b0b92153490b95d70ae12e6e6148b858a66592a56ec733118a1f342a685c90b7e06445c24ad38e6606442468b05118a1f3442d8add15a62e164cb81350d0e15ca569cbef15a62e0a582cb05095200cc01380210b524c72582c4fd2c952b765c58c0315a7025425dc4bb036a110409a8576957b0e2c20283e895731aac03f8aa58b92484254ec739118a220c3e688e1110a07e44cb81350ae615dc2c884410bf6177468e839b296d2a6e09a945c952b1d4cb004a938b92153402e80590aed29c6339836d057128263559400940f47148f949fd86c60c3a4fbc547087b112421e498faa52223a4b6c24f049a2c124b4c24f2351248e226845c9237167ca90491195422e9c57d4909974e2ea242bc2152af520b635e87490ee51afe22694568c0f0fec2a5c28312d91526161948e887b10f4433855c89730e648bb42f381220b0c18642bb820a02ba0c3c3c51671024e2e88c7e80ff01fc0c386a90d561db42468a0701260aec65f8add177e025467d824f0e72230c46287f910b21f3417982f509720b0c19d851313ee06440d981f50c2233cc9f6842119190f9e2c38ee485770aec049818700fe12341f38aa30e721aac2468bc323c23e421f3c73919fe236c44e8abd15350aee049807f030e1ce43b68f5f0d5224e4355876905762e9c3b486ab12721aa43b68f5f0576186c39c88a117550aee39c848d1776236c44e8abd131e229c67c4093830e1aac3548a0700fe2e1c5ff8aa5012a304c39a86a917fe1234488407f830e1aa4355848d140e01fc50486a90d561db439b809314e204f415d824f05e3230c470888d101a0b2e1ce87150c690aee09e89fc81271cdc66a8c3517b2025409e88c3118a21643e68869097206dc68c851303ea51f43088d2c80ff123404982cb10ae061c35586a9140e01fc15d80930e6e24e43b68769091a230c4518abd15ea0bc48f08afa85e3123439b88c311462af457a8f5f114e2a4a03fc2cb0576024c0c386ab0d52281c303807f0eda025409e87371ebe123446188c51e4e1fe442c87cd032212e40db85bf13ee073407f843b0586473449184a92cae0bc4179815d09ce4cac76942cb8576024c0c386ab0d5224e43b68769175a1cdc7af848d1186228c55e8ab919a6229c47f4247a0aa223a049c247105a091c0c386ab0d52281c15d809312721db43b48a95027a1cdc7af848d1f0e231416187cd13ee06440d888a703ea2b4c5cd860f0b5a2ed2123c1870d561aa450382bb01261db449c87691ebe229c3a9824712362f6a123c3c51745024e03f86ab091a0b2c30d8909089a024c7cb8a9c81271134355876d07aa123409e83e70126113439b923111863e1c46286bf0d7a2234434896929d2158c12382c70a92152c95849098e6e1aa4355901917610b2e39b86ab05962f5a15dc1870d561aa4503848d0576242442b848d170a1aa463891e1181924266028aab012a1cdc4844b85970a215c6d04f97a8662af26d0c7370d52408a5c2c737059630ca453c753011e2ad4a4785bb1246536c51e80348577061c35586a9091a2e345c2861b089a0aec4538da1030e1aac5c6861b0d562e343548b85089a2e247c1c597213d3686aa18b92994717743b94a078eda08fc80648a7889a19b45c985a3213d0aee3558b8d0c36498cab242178c421af4a2d4187842e0aec2e58497030e3e0c99f85330c1a1644308808f091a229c7cb9017222a093c6d08a07194632326d0c533011e123430d94f9110e223444e88d10d061ac438391f31426368464851158a6618444fd8ca31911405e299861112b6328c5ce4f978a6618444c18ca317e1229e45392291f2e0f1467f824f0c3653e4443889d157a1a0c68286b10e0619bc1e18b5a914f2e1c60b8c131836186c45391f31196222444f94f9157a092c60a866f16313e0e15d85cb267e3e0a7c8cbbb20322ef27c1c187042e3e0c39c8f91222a478c80b8d08a3c7478c8f2c59d19d1478e39c8ba722e7169467751158e7244547a98d08a22b1ce480b906b8e723d4a820c3fb203b0db420d4f91978641047a94f83891a061c15d82170b963e0c24b808f1306305c6098bf126c21dbc7c8871f0e4248c416185bf07d21ac40d083fd23aa478c0754f83a03a) (ReplayFast.packedGroup 6 0x56443fa815b1861574602e84572b5300cc13452ada55a162a0adc15b0ef156465d385a52b2131e609a8c78ab2355445d35589a56617eaac1c15f076d55ae18b8101244d554639a8f52a7cf166c2d08bb6a3d75544464514b8bb647e263cc4410af12e9e3bc89e18a9a522a48cc25904c200d23bcc38b0ef21fd46988cff0e6e47d4476819f07d60fcc9538d1c8ef31fd43bc8bd527ce30c41278d39123255aa3bcc7f50e6a067c4f083eb0ef20fcc8fa88ed254e2f324f0c72d29151de63fa873523ea23b40cf83eb07e61de49538d268ef3067c1f78ab9003e0fac1f987f50e6a55ac9f388e110ca17343bc823f038e176c09a89e1089a4a6c387856293c31cd45d38c0c8ef31fd48ec819f07d60fbc1618ab9004a09048e683f32376173439a8c79080e47ac24b93db12ba176c8cf850b0ef2278435e914b1a4555ae3fa8bc327ce306c5518d089b2b36546145565878a304a63fcc7f22ad558635f88caaab31cd48fa88db2aae22cc44e86e705ce51b21d2c26107495526b2c946caa7b04043718319244954e61278bccaa6b0b0c17751718eb245c4a7c552f8d5245e2a96c88d296d54a61e18b68aa4354bc45854ff815257b2a7ac737253553b62ed929aa9d3211c4475473a8e61dda916d29929f136262c98d888ef351b49168778a9b3111c49f54c3854e1d7aa58c0592629528628f91f6953f1cd454f549f8d6a51b2a48c73523e951be0a885ab0ae52ade55b946d8c361a1263fd46f29f11fd63fa85cd033e522c392872d15720fbc00f91cd038e08fc63f85ed01ae02cc1de817103891fd62e6819f28da1c9439683ef239a1fd41de817902ea070a11fc5cd033e08fc2e0548b8b9a067ca1a85c318fe48a2a3acce50e963d02a37c7fd112151b60cf93db286a125c63f85eca897557437654499186186ca7f543d889a481aa19c43908dd50c639a9556a85f571c31c542b826a506e2c8855ea21f1114889910f095e3d3a25ac51d0969504ea3393d30389500606b85eca79b067c9e648bb917617e29f6d4b10dd94f9e1c2945e8dd30d0c37453e5891a110426d53dd881e4a6a9e6c385237646b29dfc59f2862470a9ccc5dd27ed22ee44188baa6fb111422e537786861b9a9b4c32d08354c7644988b0a61b1ad493f53098a0e12a295ec747287a470a95dc44523854ac61199054a55f084ca1441c78386071c08280b2a553148c1a09468a4e70d0417752638b4a321a922d22f248730c42cf8c1aa45f16942d18c1098ff036463f522b878a0f1c59952298a0e17b290bc089011e033c06e94f4a40f151c22e51c580d601b40c64d159a2a167c2d291c4a3d7009412182d501d534568f585a31a2947ae671859d19ed479e2338664a3c701b4035818aa3b3022c0158ab89a2b165468a51c58b3233b2453c5d702a216ac453857282b7056c1d1519b83ca070a88ac327020e0dda1c9c391072600d2842c08b0112071a835c52322b5415619382dca04710bc25450198d6a283280bc5ab0ec9403603292729f8f188435e949129993e5e292924a9f2305449524f8d8ea64aa27c3c3fb13d13d7e28185409e4f0feca794da18d6e1b926cbc6670cc63356286846698ff03940f991d897af17742cd916097370e2c5cd40b98b9a071c0e180b9092e4f725dfc67123352ebe35886e6960b24fcaae915a95fb42142c38fc695cf118478249598c325204443888d22be224c46893f71e0a15fc8be493987f61072480c17f0839229e39292128977236c3a486b70bba522a09dc07f0e7a172409d854d0b7e4da4582413b80fe04ec5d7813b00fe1724354933e827701fc2e4854d0b7e06444ac813b0e7a12344808bd70ede1aac4538aaf18122e444e184ba914f1ce42e4854d0b7e1cf43b786ab032225642468bbf114e337c57f84bb17c5229e2e4873d0ede24e43558f5f12b231fc453859b15cd229e39c91f5119645f44538afc98ff1ce42e4854d0b7e0644246906b0b22166ca2e8571026a110466488c50f9a216c0d885f709692f5e03f85c90a9a16fc0c8895902762f5c6218bfb155e30b439988c51ea61f342c88a9b132d2f5e39c813b00fe256448085c90a9a16fc0c88bd719be2bfc6598d39118a1f344cb813528ba164428d925297af22b4835859b1f5d2efe6678aef09762f4a5ddc35b056d04ee03f813b12022ebe2d584c4975b093c1268b0c97372ebc1f44b858ea618a43974add80a6041c05749e18e521c944f04ad387922c6a55cc3ef07d60cc416e4a9d8bae05442bb4a65a2e21d624f0c2850cd524262c8920c920301fc42ec73d0d524df22a4c72b07d113262ce8d0c827701fc39e848d0a9a17244ac85bf03221dbc35586a9099204ec4e18ab1181a12ec5c9413b899201fc09d8959091a217457d85491f192176264807f0b9204ec7af890112121cf42e4876f0d561aa45da8939091a229c42e49118a36490a42ec4470c3650cc42e490980fe132455189018e72172439e876f0d521aac5ed8cd9012a336424684c50b5234c428d89e0899301fc2e4873d0ede1aa45cd44c58b92153456e42c78b52299209dc07f12b22ae42a685c90b7e1324480873915a613144888739121212342e4854d0b7e2e14255819107aa04ec5518bd482771ce447088c524623e3444287cd063e4fb44cb8135027615cc2bb85910882494ca5b80f5049e0b1c95d809a898b))))) (q (q (q (ReplayFast.packedGroup 6 0x290453688fb01c6037c03089bd07f617b47f981d30bc6080c3ea87d10f2a4a7c3d192d525ee0c547e48fd929823f7249ac8bf148601c403689350b3a3fc249ac8bf14861d1c036806b031604d449a973913e924d6036806b031604d40c6815702a2262c8cb88bf14861d1c536893500de01b403583b707f60fcc20b89a5056e0e04122839d101220448af88d50eee15fc8f94a4180da01c40378fcd00d63944536893501c6034423c84611fa63f4451b866f0a8122fe4398a6d126a01bc0368afd1d821d4462d95c113160ef452086710e720dfc51b8a310c3228643a684610b0a22fc44c8f0495fb5704536893501c60344038806d00d6009c00c867315fa15047f78e5508fe120c7f48ff10b56116257eca6d126a19c451b8461143129b65368a4310e60a2c038806d004e00640128ec123f6262c1358a31049a16ac50c89f508b2112457e4a6dae6228dc3a283c713160e0c53683a313ea04d450c9739abde151ca1f5737a8da09141618308ae6b1aac1b38704ae6702c41875731878e262cb97c7532b6d5cb62568682ae570cec20d53338c3223b447788f11112222c3c59332a8131a9ca0457298ea619aab93d5ef1426164c52157258cbe5a4ab91d1ff04d551ee3a4947a9df70c6477d56cd8d465b32652c0ad1949595e2e69656a8df175ca374a738d4a29ca4b1c0f112c559de2e69676922f172448b49c38e72270ab90c7512a6d565e39a91f8a78b0794acb53b583a24f12763c32d2769137e0328ec689bb137c3b684dcae3f1f9c3cb8077000e09d2b8ec08312f55c6e1b2835501d54e5e02d9396ae3309741d0478d8f1a4aeab8bc1132509586e2d4961aa98f0cb4a6356478b52591ab8ac35908315c4e0fc85fa91d323a48f9571180ae016c0e0570f81ca039c36d570d8d361a3c335570b8112023c27157098116023c2e157079c6a3b0ab82d65107755a861cd96a0ae0705b41de5701854a0ef2b7fc7530506365a081c10301655b7e0c181c8a09b5b7c6485049a0924374209904cadfb0fd494d56fb8e561c8c1dd56f984fa090ab7bc16f0811582e3a1960aadeb01040e893d68cbb197439756f384364f02b78c181057d5bbe0f98408addb4e3c0c2453d89fa14f2b75c7530ccd5ba62eb815121095b9e36386cf05c55b9606880e30a795b8e28d96e18bba480ab6fc59519393e267c48c0c96632cc45f756dd87065292b6dc6cb2d8e1c1ab6cc2c505dd59662d19658adaf0544ab156cd8d8e1a6ab61c68f2d995ae616196b8a0ff022c04683eea0eb023cb614f4583e60faa79acf3521823d14175907e9e6b41d417382ed1e6941d678e82e920e95b561fa83daada71704b68c5010bd95b3e06780db06e55b368d18664acef0674b3b56cb864e0b7ab64c5ed0b815b1e193832d0d354b1e19382da949f03949634045808a293ab62c23305c15b0e2178034ad83046c0b156bf86ce0c3ab5ec33105c50b2634082c8ad771cb41d156b98d621a6a9b0c73926c1582e3a5960aa8cf14cca3356b7866a0a22b5ad2290b855ace19c86dead633a4c871847521cd5abe98485c2ad5b06642df56998e165a6438256ab8ea65a5c397484f8d02213ab54cb6707863272b53cad317e659261e38b34a45748acb248bf0ad4b32441fa8c5e825b0ef4096872ead4703540698408ad432fb41628c42ad3f1a7c36582da87130e1c1c48034ad2f0e34b4b569d80de0384b3c52e980ae4ba2b4dcbd50b3e2f0ab4cc5030a795a5e1c78034ad2b140429e5693866e0a22b48d0d322060f5c817568f837606f40c755cf80ce573a569c3c515a559fe63986bd18dd23de47b967e825706ec0958184840f066410381c2ad1b167c2cc8c0ead175a046485689815a549ab43c72d0771498e2d19262ad0b08543095049881a103c824568387ea0f62b40cb5b0786306aaf4c5cd025306642e14127824e04a439753b7842257a2652c5d9276d2cde2e685bc91ef23dc59b8ca4acff30c458e83c917e959f61fa934aacf71474a3456758a3659d2b3cc06d01be10241db56778aaa16fab3ac4452ce7167c889567197fa31141a28b26a6e70ff49b9566f8d6a4722b36c44912d1516ea2d8c8eacb716746114bb78b4616745db51e58b464792b2cc59d1909595e0cf85c2ac771c942b856398ba61dbab05c7491a4557feb2d8c42ab23093c1268b12aac31c9c3b054b5885a11aaa45c5310a7252d2341c61b0d0551d63a98662a8b70f1460c541392320e820e3c38b038d501e359945aa79b2f941278c44a3b30b0caa44c499112501a11fc4492c2108663668706838f086405c85d3033e2ae400f81c707d60fbc19891cd006600948ec823f042a17a4a098615095205d42e1872507790b562238bfe8433067c1f58ab907de0b5410c4ba7ac761b9a4f0d28b2695086620391d90172067c55c8219004a03ac24b85e912b91fd6359955882b714d429680ea8173056c3fa80b91a62067c9e68c29078a2ad464f40b9871627840cf8ab9004a0fac203840507e6522c2a283ef0b9a056c5d38c490e662314a3a88690abe04d40e180b903ea452c4ae4c499892166c672415b8716056a80cd56123e53c9e394854f1b2d31c631395fe82b72784793815a8ef34a6480c415b8ef2056cac883c518e2321a0adc9e102b558065c2803482b7517cac88c1118e2056aafac59d1839575e227857682b7) (q (ReplayFast.packedGroup 6 0x3dae1b6870b0e0a0ae41608503066e043c0758e578416100c20c489b913223c2423c3f32e55191e2ce8ae089132bacb198aed0e92186472b8af106da19cc38586470eca0b04289889b0b2201cc4238ae108c2122272bd63315da1adc72b833b06be1b9c54c88b31112520478cc24f1d6304745544e57ac662bb453888f117d24d2a538c6b70c32223444c878b0c663c1423886e48c8f58cc576836d0ce629c438282710d62191c724c46115c1391e25385bc974f2434030963315da106c21083f303ca2bf457886730e161c1419c971695fb51dc9a54a43820213b49134a418c36223445197370c6928de35a8743083a0fcc50188f10f162e9a513c05d20e927ae39a944893b70784045811324dd26b60468089060e2492234c65508d1262e087806b03e64c1248ac08d065e03aa120c2df05b6090434c4905821e180cb4a487d86c609b2439c5c92c091f2643188428ad71b94b96957c88ab0384037806d10e506e62b584550f9206e2439c9152cf11f2603085dd0b2229022b5c4550372131c2b589868ee71894a04456b8eaa038c06f85ed00de01b42d783c5136e0ef47e6872d1e31115626380610ad6261c51588730ee626dc263856b14561d7c22a80610372261c39c8023003216ac0bf815d0b9a4cfc21086fd067651ac51344558ad628ac439873b00c2261c0dc859101c6037c2f684c700de01b403580230b5627c40c28773136e084c482813d0f923e1c0d28ebd0b7e172c22a89db1c8e11147d247c9827a1ce42a294ee8ee701bc03683bd0e5a1dca2b5c1b901c6037c2f684c700c20384037806d0f9204d47588873076e0ef41f9872d0716518c2048a131f9a15ac2df47c983721644030806f00da01ac0c281f50f922bf42fd887d22be262c953491587160ef23e4c9eb00c106e6036806b0316038c06f85ed00c2008c00c87c902ba24542ee8e5710e65c9c0368ffb00de42dc035818d052e06e40df902d1ed603bc01c9288922b008c00c87c902ba01842638987146e26b4036806b122928de036806b10e628ac48ac3c5143226da3e4c0e301be17b47248a4310e615342e485bf00c21f2491181a701be0344036806b031a3f3411247c98a9a17242df8191026a01b4035859b122a06340fa81b10f9217ea48ac06f216e01c48988a370a9a17242df80df00da008ca0b81a51b262452521c873145615344c385c9148616fa724c54d01c6037c2f685c90b7e018426385dd130e484c5158a43878a3f344db49ad8ec22bf23b9c40b01c201bc1e287852cf2434457e44c78ea2131c4d691970ee616448e249ad8ee626b43928591282e57ba4d6c4c70ee61644036806b135a465c0c649ad8ee61c945158591282e5c9a3b9d0ab098e3f4c7f988730ee616bc4d684c71fa63fcc07180df0bda21cc030807100da01ac521905b1f923922521c0e301be17b4263872501a20894a1a969c935b3f4c7f990ab10e6290a3b9c0e301be17b443980611fb21c94038806f135a44c485b8a130ee623cc44197132447505c48f50ab9fa63fcc4398a2a9fe73f4c758875114553f6603089d51fb221ca7e9c4c71fa629040308fd98bba26da7e9c3c5148201842ee89869cab123434c44c79fa6395452084c69fa701842d284c69f9b037c036806b00463d2c1fd81a504263f260a881849e9701bc03683b68243048408d855e9cab3954758c5dd00c139562ed8e55098e1c94037806d00d6008c00c83c7076e24c41fd8eb10316063410993ab02ba3c662e485be9d6301bc03683b707e61d4c51084c70eaa1c6c0358019004a1644ad78a2706da0adc2d7826d0b92552a2c4c5470b11395603089870bba131c2cd8a4180de01b44c588e8946f18f48b044c780c2131c4d0898713d7177443949ad80e201bc4d644c780c2131c3a88afd01c6037c2f68a1314565c9c038806f13d626b685b9131135a1dce3a087730c7a29024f5c4c70ea216ba4d6c06d00d623b4479886313d5131e392806101c6037c2f68a370eda26b457e85bd098e3d2a57ec5dd145526b607180df0bda018443989ac946f038c06f85ed00c228dc4d6ca2b135a290e2308a418ea629aa4d6c5dd081601c4037806d00d63fcc75890ab052e0edc1e883f307f6204c95389ad0f6a4944476925725ee207c9ff4a378b924cfa518c15d03152866109818c93eb04f42b2406180c228624dec5db11d126960bf83a293170fcc1db48bf8d624872030c061146e22fc521807100de01b43a983b70f0a0fcc33586b128c11e16037806d0b0b1cac39183bc80c322fc521806f00da0edc2c2898b078a01844de83fb1349161645f8a43023a091451886190c6a2234468859d22f90186037806d076e0fcc03088bf14861d1c39983811462167430c917d11d2232c2c288c08b070e043c24061917e290c037806d00c227d44c583c5137a0edc1fd83f3134a0e042c14935857a0d7c1364583926a164452088bf14861d1c399807100de1d64474921d1192160c358863d0f0a28dc30b972893eb24d44fa8a6d82fe47fa4fac935117e01b403588fb830a055c2d7406180e201b40358e55148222fc52188fb01c6037c0378061076e27d40c28f7123fe262c1e289bd082e17b47ee8ff301f20c5492a85e30bca488a4fac06f00da0edc49a88bf148601c409a817f1f7e29b41e2898b02ae3c644fa4a6d80e201b40358e5501ee) (ReplayFast.packedGroup 6 0x4ec619c86da840308043eb8804a75700b422b5369a9b60b6a982c1eb07ca4e9a95fc64f051149be1748313068d499e2198456a4ab4b441a35223a4ce01da8cbc29b00ed42de3b784cf213d42ae3eb8202a13f4dfc08a853ea0b70fcc9f7502d81a6039c29f50238b52063a80dc4fd2045405e0d28fd3803a3f4a7fdc1ed03493fce1d784188fdf3b5c76887ef1da93f4e01884569f9b04342104fc9839e4afc91c4f87810a0c4c17392269ed7099c98a88eb870601641d14015801e00544754f19885e4c22758c4fb09de17e262ec6e5091e1a0a578c6ab06112bbe24f93da95db17a4b2f85bc959f4dcc80d9402956f0ee41de82bf08020dac9c24aa980ba09b254cc389006a051c1d14a718a8e165ca0c48478e6a483438692968fef173499f46478e7e5b722b5c6a5267d122635a8c4929f10bbe372955d0c6508fe5448ac3047e1fdc32382ef15e615ac2448af08ad70db433994290eca060c160448995da1adc244833b06be2a642b58acf0d4a2bac5778ab72c5915ae576848906761adc57586190dce22cc44495788913106c1f9934b11e229c457542ef8c8e2bb45448ac3047e1fdc575861905de2bc435b8755091215ac42386a70d4a222454c8acf0c66093c2268aa915b22fa60ab83a685df1aac3518a9915d62bbc35e8ab711da0bba323ca89047e1fdc5618647174f0db43378ab385060ae2323ca89158608fc3fb96330ad61a9456786a715322bcc5788aeb0e86111c28e8ba70dda0cec20d83f30c8e1d6484f88cb0e2a222440f893f0c722aa417391ad07b22aca323d6330c8e2bca5d3c8b5119a3c62423c743116623b437388470ee915ae5798af115d61d0c57786b50ad61ab454c8ab7116623b4373884714052ade444889f29f251b412782c5155246b4559456b95e22bbc35a8af315d61d0c56786af06be106c1f98a0311da23c4444889f0f1615aa45ec2830ea62ada3fbcac30fee22f255bd6eb0cc6143436d832d134b100420d47f78fee2aa4b198ab6917b2bb4561824509122baa3fbc24515d61fdc579963315da22f457895c115fa0ac45f448bda85219cc3af87650e4e26923fbc6470e862bac12291f322e2232c57788890d4a18e42238ace89135204443915f05de2bc457e88470af90bbe1b686a318ba2bba11fcac315120bbc122848915522bac39a823f0fee22f457887050cde556c57648bd9512091457587f7174e2bcc45e8aed12b22b8245eca8915d609143fb823f04ba09645d38af30e86387456c88bd0d6a2bbc3128eb10d3522f65d388bd15e53ac68f491cf0835387622485a3121b299431c47f7847e2bac122890d00c20cec158836d05462bc42be8aed0cca1fdc35a8aef0c4a4f1c34d8435298224640a394508fef15f457686e71166222431a861728e915f635b960f2901156614183b6847f1ac4575825d15320984122855915da58cc57987430afa2bc43fb877507e64da470e80d301ce1504057823f06763ac211fc23f2c222b642208447159e17542724eb18416106270ec6b1121a018420d955906d62bbc36880ea8afb58cc57987432852407433786cf03ca0fcc70e45598ab22bc41b6901d174e0fcc7588af28ab31d2430c9481110e224c31f88891166223446886e50dce11dc19d917d174e2bca244c2ef15862a2439c848915660e042be8af106da156457996330ce62bb438287490d622b8480b8ad908c2151c575861927b218fa2acc245203a1d0c575836d1cae0fcc2008e1d0cde2bb430c855911963c6632387588ab30e0439c88891016230431b839d0a8a1564220813515b217242bb4eb18c321d0c3ba921d11da23bc444888b283e18da70ec36d121a018438587050a061ac407587750a6e23b456788892c6115f62be8ab795e61ce4b338ae094871894331490b8c4a241e9e391a30cd522f63a18e1d0fef23b447788f1111223343c586390eb211f4372457d8afa2a22244cac3121a01842448af30fee15f457847f786da19cca14901d0e161c140f283fd2e2d15f6b198aed048a1adc5758ba729020cecb074489958609141fd901d15e2152c5768ae112b22baa177cac31512122457987330e862bac2be8ab715e2241c19d835f15320474554824f1216523c16182ef0fee1ff44668885117a1d6449f847d0dd9242e57891f511661b9c35886b70d6a2bb45778753278e468cb86490795862bac54484890afa2adc5788907056e2bac55b84891f4a0fcc1fd8ab31d622bcc57887430c8e1d649d8921d11962bbc358881f0d360b0c9a6490795e61d0c4858a89120e09c41418aed0c321adca3d86411132222c47888b527ee4d2c6d086e703be0c5c78c8a42956f0db42448af30e8624340308f6b0cde2bb472b8f87056e01ec7d283f307f6100455980eb1c922bbc35e8ab705860b141848a989f4b0edc0bb84189f0f0db472b866f15da1864486806104e20a0413e82ad1f4a2bbc20d83f307f60ebc72480eb043a503c0c691cf0b2222fc34d4e4992f21b2434c457d95862a242448af30e561c8c1d08aa91c920ef41dc83fb15660e042be8af106da3e1a2bec72b15c21c8c1dc83f30c2e15f4576862515de16749d8457d8e861ccc9a595af11da23bc460888b0afa3c12724ca8915861224579828315da09c430b87430c8e47cc46888991c92190a7d2c7430d7a190444c88f118b93e1e15b81772851))) (q (ReplayFast.packedGroup 6 0x1c6c390873f07720aac1948b1b053a3754ace823104d6382c02e84751c015c5e38d87210775581623c8e0aa32719ac33d4099a326240c04c873b0e7e48f4a169605042623dc2d096a8ac0b026491e91932c0950b639e873f285a303ab02d6050b42522ab8ac5a516a14fa66e987011b954aae114829104ed4a0667f824d16b5464e48182150442026439f948b15a6580a16ac55b05a9240e2c881351206063a58ecb1d1852092c5c54bad975a2f3c1248b68920704d48c98902a47b1cec39e873f169e33b41e38c0e920716440c4876b0e761cf4b9589031a29464e04c8591026a1dac2ad86ef039248f430a921b1b7a38142ad8591026a1dac39d87690e7e1bbc78b867d039248f430a921b0e02373c8c98d80a47b1cec39e873f248a04f42cf85a315e5464e0d7830f14fd3c5e39f804f04d608cc13387690dde46341854e038e7a1cfc6778b51049a30426f9c21b0c1d356e169948e89a348f4319435b9c0a0174b6640998132164409a876b0e761cf439f835b09a210840c4918d056a240c7018dd686b702642c881350e761cf41ad818e907f374423c8dd289a31cec39e835b8442345204cc09906b64aac41f81770e7a114c2c881350ed61cec68a948b0c2a13449e0483f8b2204d439d873d03125cc468a435b86b64a04702435b813201ec8c58d5b2502373a04cc83f06b60a2c2c881350ed61cec39e873f0316063c03692812e5602642d184832a9a37ccb66935500ba57f43068dd31c070e6c9224df38e7638146ff86750caa193427f9193022618ec6ed8e071c0637cc9288791271637a44c093e89be73c5c9488df32aee378204cc28b2e2a20fc94080990e7a01dc241847b01de38246fd97171b050266940883f013211ec6fd40998f261e74b8a883f2e561cf422984ab0b46120c23d8e0909a2360c0778099034e522ab96c79100ed4a062ad972a907f20fc6ac8d5b87361cec39f92ab184d20fe1ad873b1ade19d431d828b0b2204d43b5871d0e361cf43b482a70562062c0c78d5b1abe01b40f183152e56156c6b1845300ba4b9422c8d650cd6108c2178d6709e2118c41f923325224a046ae8f7709c15cae39d873d255633b2b8bc4d108a54a0602a873f04ea4a4411392811ab95c5639e8037007601040248d631a9e114c97284d12cbf359423b8d68ac3f1e7404c548b8e761cfcb9654678e7e597c60f435badba54cc1ad53e98ee237ca1add6dd0b2204d43b5873b0e7e0d6c955954d184e28acb9582151e3a183c30a81ed27d14aae39e96590e7e0f142d18c0e86b70d6c38d872125552b961e2898886b71644b0f96dd2e721c6c390873d0ed21154a458409284e0d6c19a83390e0a0ef4383866f02da14cc9b3845328ce08540bb971515c9519e09a873b0ed21cfc0c7807923160c24a3393c12c0606946bb8ae9078a2a9aa45c5912dba5ce4b0f876b0e421da483f8405291603ac30686152342141c285850f042a19bcb9b870715ca0aac15a9715ae2a5c5c31e8d5b0902376ab9cc76b041a07cc30757378ed61cf43b484530a66138430a870700ae08541b180ae85ab1cf439f82d518255cc639d873f042a5cb6613972b8e761cf4676813d15d15c5e2398e06ae2b35942408dfaabdf57bc515561f8b225b743b585392c3d5b7639d873d1a2945ce2d19172ad9b1cf4972569581ce1da428091a0ad0f04f4614554d826a1dac39d873d0e7e4214aa68a16acf304f461f566786b60a0415f565f827a2b8aa30d4610e054bee3b592faac63041c0e4562d8dde063ab0fc21f0c292b9639e873f15ca308409e8ce6ac1f1dac38f9708ac0b1cf439f8ae1183a04f467156038e7a1cfc6428bf3027a2b021efc381058a0f7a916d22d1405557635386250d35556616982d904d1547e1b0830e94830cec520539f8e7a4e7aa63c66b07521cba63fc2c518fd51de0938034a8db4f6cb0185bca8af515ca115341803e4d02843c51d210d518628794c6a8970a7414f9449a89618e24aec49f12b942762878507278d3d160f68f44952b5a5c54a4e97a13a3a5c739509da13a0a541489080a13b41bc14d909ca83f07540e68e4ea8331db40e25255a32e0a6c92a52ad8e964ab43bb53ef8a8e1d2c95385dd0b264ab29ecc76d0615040e0258102a6bf0bec1ba523baafe168c53251dd80b615c2859d0b30a8e477247ec8fd07dd427e28793b0a0131894b664f8f8dee587a7c2c5d70aed3dfe35b923a9ef71b1c9e34f77811a0cccb8b4f1d8ed6070a779c1af03523bca78bc32104f13c3639296869e0f0ccc17143ed858606441eb83ed18bd3bde2ea85789af31cdc8fa4d779af236c40d78d769af306b40d48d7892d725ac0d681a91e0d25ae77b81af2011254e4a98ed2920701b430a860f084225ac30786150a0201b40f88f090842463408e91fb0bde544cb84871f021e006c03e90b712061dba4bbcbb712ed3c26087917f005a0084075807d08025c524afcf7b03563e124a9cf7703563dfa489cedb08e63b72481c08908160abc15a835f213e1a94489890312a6257c4b785a31ed925be5308977049e268a4afc98512be093c4ff49539e2a3c742398f16920712ac4a989031f1d244e0448f09206e240e489896f05d6093c481496f92be25dc4b7951f0b4610f2489c91312ce0bac7bc4f099e0e3c342398f0892a703c40d7895326be08128cbc03d232d) (q (ReplayFast.packedGroup 6 0x165c2af41c18112022c0e0891d12ea3de281dc08901164e4a801c089011a4dd243ec01b005621f41354ffb811e02340458f7d0b8a1db4394869e9efb037406c808f01165b227bac6a726d93c7639a92309e071ab48bc4f0187ea53ea6f7c283057d37ae044808d2a0d37a6a8c8f749b9b3c0480181ad1ef9372e0d68f029b7f1c9cb144a498eca0604524875e9b7b17b46ddc5c70b853276067938098c70e2c83f4b3581ba036c047808d2a492ca614186670e560ee253ac08d011651624bac97514ea0b144d54ad38d564cfa55bc74713112a1e018855327b629967fd85bc93132994abe490784260544a464903892e17a42de48bd861a041c058481d8e66540a3b4d1ad28a20164aac47318eda1c0a320c59b1205027604c803b13120e6c32083c5013a1c7438d873d0ed2321491e8ce5083a50a41f98ceb0e862bf490e922d19ce1ac46748283120d02764c48641078a0e6c04c96a913120e6c320809d28ce1d0c70e409d807610741fd809d103a0d7ca1483f3013226241cd8641027a04fc19d81350ed642140e48f1d0122064439888bd150e36e245ec36b06be1c7438d87210ed20a8c15782b100aa530455b80b3092e1a7c45e88472b5e345a398cbcb0e62318a543c3c7078a375c15a8d592592074c474481d807610741f98099131219041e3813d026a2a1c1fd8f1d165206448da87432076208204ec9890c820f1c1e2803b08422cd401d81350ed610844c48641078a02641cd960303921cf4642813d027204fc64a83c70e76112440e809d1c0a36f46f480fd1c020acc2d78d630bde488c102409d8ed6072402a873d0e7e114c22c948d0066027240ec73b0e7a372c6dc8dd51ba6373c08085af00ae5b342f78dd11f9211e46d3817b1ab11cc617a9415236919064c48641007604d43b587310386522a398c73b0e62064464e841d07f60fcc40e8c648c8300ec09a89890c822b4ca458f1d1b760e6c6dc840f1b9a07ac19580990ed60724083840b2a9a1cec51592fb0e7628ac68e8dd50ed61c7439e87690b5e11243088dcf233e141c20484530d325a240e34dbb8c8200ec09a876b13120f0ca4581c9020e102caa6871b0e421cec39e8769231a28ac5b3818f030a0a8c15885af02de0ee4308832b23425772569c73b0e7a33b2320c98907860e6c01d8dbb1bde026456981350ed61cec39e8ced1a3a522c5b381c9089201548b6864108f237ac2098dbd25ca36fa6f5c73d1bd24b946f5516d8e361c840bd97009bdf372c2098db89bdb45b417a49898e761cfc4c48c2695a737bc2098dc2931300ec04c89890e7e10845f98ad30e7a1dac39d9649082637b46e156498e7a1cfc2108bf315a61dac39d8def1bdb16bc6efc9bd0c2136ee6e084131bd926264c4803b026a59240c783c91bbe1dac38d87210e761cf42d786111b760ee414182ab26a60952b24c3c91bbe026438d872105520ad4710ce210779377e39f8b1a931300ec04c8ddf2c920434035876b0e7a1cfc38f8989181e307c5f9841d0656100c8f980eb119622242de8497094a3004611844d2af959263b5803b1bbe184409a873b0e7a556e2d7818ea58b1c7438d873b0cfa19d4155866a84ab35bc12a8e189c4305ec70f4ddf8076026439f8bf32e6210726ddc3f30bb602644744d5f8c2216ba569c40f081a36ea3eec5f503a6080a320cd570826357a1add2c510a500ee1ad954d00761c7439d87310ed21cfc6138d1d291628ac1cd95571a4e1904b6d8e49276d1906320803b01322b4a320c35b00761c6c390873b0e7e309c68e839b1c4219043ee8d228c831cc4aad435b8e7e5924b9c8bf30076026432086e106b62b4e39d867d0cea5cdc0bc8e151bde04046ef435b80761cfc569809906b519061e49739007602643b4873f0c821c2c592835b9c3e060c1ad824505811906b9c803b01321da439f8ad3183e3094383866f0d62308430c8640ae7711e46e85739878a592464a80990736211ab9bc71b0e425cdc1de46418e8a1c6c39091f3243a23441f98899077209c432057378e7619f41418674ae630fcc4de572b88fe376ab8bc66b0ce9592601d841b07e602643b497171c2a37bcb24972b117e1c1ab95c73b0cfa19d408097170132377a9b1c5231849377e31d828b0e361c841418ddf077a0c5413c817724a235ac3c89362ac935924b8bc73b0e7a4a8e11085ae8fbb0a0c95183bc86b738646eb8d6f08f211fc1ad8e0c84ab11e4706403b84aa026438d87210e761cfc3ee8c2700762b4c5f98e1f082e046e0bc83ba80770a2c12a964902f2060c70c8daf1ade046c01d80fb00ee1e443da8164ac93026470f47dd867607d404c873b0e620e6c71097170fba3274b2483f3188d579e39d95e6ae2f0f14710839b0132592420b96a9908e3252b24c71b0e420eec1dc817905463752710c73b247a3b1c09e87dd078e084c54347dd8426522a12ac73b2e2e105c12a8e210fba3b1eb5483c52c911f7638d87210fb9388638d87210e761cfc6138bf315a61f7615583bc84ab5c5c20b811101321cec39f817902ee38546b580fb00765cac6138bf315a60f2415882ab00ee37546ef879327121f7419182551c420b94763572b8656026439f839b1baa0ac495c923d04ce361c09e82e5075e025c14b8ddeae2f026438d87212e2e05e40bb8e151ad65cac1cd8dd507720ca4ace9604ae57) (ReplayFast.packedGroup 6 0x1cfc04c86410b265a2a3d8c06d0ed61854307853103e209523c9c1cf0b02059a0ddc02108dd01fe39f873d02d61e4c429898105f202243ed836306d20d5c1b382e5053a01fc0bc931b03c6269c0d381bb042a213c6f28d9f1b6a08ac91b80470f621f7a4d3c76b044a14c4306850b134e120c23d8e08934f581470a407f8e7e1cf44c0808900e61dac38d87210e3e0eec1de81e525da269c9e282250b7a129448184a100fd269e0f281bb26f126060df887c90a7214c3b5879305f205ac38d87210e7a1cfc1ab83670ad21c0430a8611130221f40ba81bd077607cc9bc49818ed6214c2b487010c22260403981851b3a01b40b7847904aa142c6cd49818f260be43ed871d0e761cf439f83630d560a741cd8569163e2c9c58c8b1b0dee1d1c34d923b1645214e3c9807302d61cec39e873f10a621f4aad4853abce069c1b383630fb60a743c982f9007a01cc39083572d1e06341f7816f109e370c36b84091bed213e39d8daf1d8e50b241fc4fb0f45061e0c38b1e8fc3160404c47938fb600f439d873d06c60b942b487010dee19ec31d87931b0a386c07787e11bba195470484751bfe114c25588530f3e1e5442747e181de1f823c9c73b06c615a433d86f70fb603ec23c883f0f2600f4427c29d00ed1e4e23c847f0e7a0b943c9879d10a612ac25784531bfa468c6fd483f8c7636346c186551afa1f8614892d50fc2568a3edc73b06c61aac42789810fb6144c2b4847f0dee20fc33d47db86c6213c4c082f70d56379c4c082f7109e1dac39d83630d561b842b4867b0e021bdc31d9009107e36146f184e51c3611d418f87db1c1101fe254930901ce01fc0d285be9303213c6bd80ef01021aac18680630ed61cec39e836306d20cec17285690cf61c0437b93e91bb211fc23c84ef1b9e3744aec84530caa12ac2708dc910a61414191879b25e2072c3d1484f85fe213c4c0847f2702373a4c0c84f05fe5cea43ec05302b9213e17f833b27d215a241fc76b0e3a0b9417b93750d3637fc2728de11c0e11e418f8dfb1b0219544d3879b1bb637f4950822d05911f6e4d38e0f084e12c442742558e7e0da435592ef25e2022443e830c82d71f6c1ab802f06c61c6c390816b02461cfc1de8289024a0954b158031003a1cf43558d631ba620fc01e829d08b2260423f8e22930336cc9448da88fb71c6c390816b02460d9c1dd814504aa00c400e802300520da435580fb01ee03bc3ed8d631b811f6e3b5873d130207940bf82250a6218346c284590a0e136c058416b84aa01cc390871f0fb605ac09981e10309374eb928dab8caa1c0a3edc16d06c61cfcb1582551c1a008c01492ef1c4200c400e87db1ba61cf422c847f1b9d1f6e1b181190e7e58ac12a8e0d004600a49778e210fb600c400e873d1b5611642b4873b0cf6385c3c892d51c31385e39d867b0c76385c70cce190caa5caa70cc4792b91385e92892aa9b5709541b181190e7e58ac706802300524bbc71087db006200746d58f110f22018c39d873d08b237fc70c86f70cf6386c23a8e090a0a142c32a8e0f1c2e37740ee832329a13c4612a8031003a1cec39e836325aa15a46ee84590cf619546ff8e2388ea38223edc2e5017603ec07b80ef1b3a37046c2817905f236ac6f192390f6a374c14e87da9c431cec39e85310b5d383612a80731c19384639d873d0a623452706c16d0315380e2fb88f684ab0d8c00e836900fa09526d7c73b0e7a1cfc7068daf0b26166c60d4daf9c1a1cec39f8daf1c05383639d8e0d1c06165c698824d16e1383639d873d0b26166c9404dc58e761cfc70a8dc511ed37e638d87210779095612a8d691ac71c042b4425586c600740b680310e361c8439d873d04aa116433d8d6308e2359432a83bc9b5f165c618456984aa15a470c4d8b80a201f22b4c5691c0a362c1b1873d08a6486c2998dae9bcf1cf41868f111e6d36dea7394e3061936beaf38d6f1c1a11ec70f4d8ba40215a412a871d0e7a0d5c35582e51c0a38646b784532d9a4e0437c8063095612fc00f801b006e01746c58e271c221a64457830d01de13d417181cb2312101c1928df88ad3388412a8e190df2389c23a8e0d09fe15a438d872106ae3c5c6d783bb1b6e022417c82ff13024dc46f38dd71b8e388c042831f053a13ec4714f1789fe05bc233802d115d36de7108d8b01de0d8c12a8e1908ea383427f8569007e1c6c39083691b5e0eec6db8f1122fd36de17b92f11bae07ac14e92891b6d388612a871d0e361c841b186ab1c3235bc37c8f170dde4804330830d1c1a539c2398e209e2300cc0108f10a40309541b1836900fa00848bf8e1884ab0d8c1b486ab0a261c0c12a847108fe38346b7807d0042335212ac36324021bbc12a8e052703015cb6642558a260952900c6ab0a261c0c3b587210e7a1cfc1b483571c0a114c9ba84e1061a1a54900842f0a124bc422c801f05c63d1409d53758ed61cf4229805d09c24db621784589b03144c2728d811bf6269c42984af1bf941be0d0962294871b1c5214e83a0de0a7474152fb9efa03aa972c12f03494b2658a896d167148f623c84711d5548c600f803308b1488e1e2892692eb25d44c251a1a8520db4141817d057d255e4a883c512ad45e62a3937ca2db023c0469350a0ff41fc2cb85a1143541fe4f9859b13f13de628f860092eb0f144da491d8a8e)))) (q (q (ReplayFast.packedGroup 6 0x3b5c07f8d8c9b1f0c5427580690202143c2848ee51dbe021c6ae8ecf03a617d43d18d8d8fa2361620982029b07161c2bf8ecb1b0305ec7714d7d8afe3b2c6bbc1791dc535c6a4b80d7006611bc32a8ee69adf08c41528288800b0a6400247e189ee1f847724d6d88ee3b826b4cd5d1dc100160028ed31ad211ec7144d6988ee3b846afc4731db6486c0b2c2ad1dcd001618a8d5f2c3a3ba43f39251235e1e44aca879302ca059c7668ecf000a02ec0ed81dd011601dc76c8ee51aba38a419c898b1dc1359e19d8d651dd20cdc32782ad29ce535c0c18ed51da20c1c771817705ce3b2c14c8581161535962d881771d961f7c76b8d5f1da60ab46b1c1831dc6042c6c58d6188e63b6a6afc31909f20a3431e82790fce1fac8d788412b4e05923efd38d1db6060c2398ee28b631f7c2c085b087cf042c035931b01d63b2c0f383e69abb11e423b8e290b63060c77143f78d020c4c042949d05ce4a5440087a507ee0d321b9c327075e16c41b98eca9ab311c476d487b86ae3b622d8c7bf10f60ebc76583a929ce1d4c11c832f1aea034c0e5840703ca07cc1bd90731d9e3b94b7386251dd21cbc27d85b11dc217d42f385871aaf468c76e45b18b624dfa1b9cd5706e60b4ca1381eb1aa9355e20b8ecf0b76073ca5492389aab495c7664d538816104c76b8d531d9a020c3c14d538656354c76a83e52ca1354e04295c29aa3072c0e98ee51a9f1404576c6030bd9260604280871daa3b7c27e94ac800709e43c1925100065cb2146c28d052a3b9c7688e2910fa4c9c770487d85263b9c23c8e29064618f48c5810b1d9e104c77d91b704f1214e25f901a909f07cc280806b021e52b419c919f011e3b9c37a936f0a7e1a9436d47e189e213ac76f8ee1011e262a3efc1771d95075e0ef81d71dca1ec62dc8ecc8f5f193477346419cf63b2a302cd750edd15a6152931486d30a3c76843578ee23b9216ac7711db1095631e842509f2118a100c41103a20802050c0a1039107f60a88a2282d715cca0b8a22813b027475384792225027623884751d750266a238cac80ff32241fa8c58809703dc0fd404799222b3409e8bfc80871734b56403b86c601fc01d80431aae1c6c39080471ad6012c1de806d03c6095470885690dee1dac38e871b0e761cf433d8d15243219aa025c03b00fe012c3808d6e8097011c021807f0076355c1b3836302d60da41ab86ab01320a146e9804a813335ac3b5873d0e7e1c7c6db94e3011226046ac818b109e2bb498d404b807601fc023965f1ad5011e01d807f06c6010c6ab871b0e421cec355817f02f235441de804b013a02640238d6481331f7c429867b0e05011e6a9873b0e7a011a025c60b2bcd011e2c385af0c0a35b201dc04b00861cec39f836306ce011c01d81770f62363c04c8dc28077011c0fe8363009601ac3b5871d0e361c841b486ab03120ef41dd8d7d03ca0954377807d1b16526c186801f1b02198438084e50c821ebc1cd803b1b520b546d647af9b3a360c6cd403b80760e6c3d78e011c1611c470a47af8b020b546fd46419baa369c6e887e11b21011e1b1804b008605ac38d87210d56060c0bd8da5077a0eec6be86ef1b72363c3b5830d0392533c6d88d7724ae1ebc02341fd86c61c6c39083690d561bbc03e801f03fa05ec1de97251b6e358c6d541fd808607f40bb87b12dba370a0fec36306d201f4010801f0dde1c6c39086ab077a5c946db917f1b55012e1b18369290d010e0fa8d61009606141b1807f009635846a98d631ad21904037816b0e361c841b483570d560eec02187df1b6e0a240fe803309ce11ba3efc2851ba5010e38d87211ac20d8c03f804b0776354c6b18d690c8201bc0b583690d56359427581fd1b6e0a1402180592791010e320836300fe012c3558db71a9e358c6b480ff1ac2354c3ef806f03ea0b946ac830d0086357c0f982550a0e42746b39073095e0f9404d93031aa907f60e780ff0e7a1cfc04482f910fa06f46ae81a71aaa021408f925724f649ac18f87d51ae207f48cf85f51ad9012e3ef818106c619046be87df1ac2358c03781f502d61dac38d87210e3e0da435583bb00fa012c18681c9299e357c0f982550a0e170a6c1c4711b31357e3b5873b0e7a357a6c0c6cd2dce101c12a4d7d809e269a6b0cd630fbe190403f836306ae0d9c172817b02be16440ba83af1aa23584207809d03a235f46ac92b9134e353c01b95e09afb358439d873d0e7e0e6c5f88bfd0a8e1d1c6b786f71ae21dc46bdd1eb23e51f7e0fa836306d21f7c6be8d7b0f625b743808e1e9afb07d43b586150c8201bc6be96dd03ea1dac30a87df06c60da41b38e151b8a05bc12a960f0a165a54705938d08e238026bec7df06c60da40fa8d7ba90e06223efc1f50fbe0632429c50d10a5269e39f823104d5214eb92865f006611ba04cc09911ed19060fa876b0e3a1c6c390873b06c60da46fc806d0c8205bc12a80dd0fbe0ee4af385310c225a54285919f23251f7e036836706c601fc0b7825503ea1cec39f8d6b0f6238447018d688c8337e403681f50e761cfc1b1836702e605ec3d886411b3e23dc0b785f704aa38446ce464183ea37e41b3836302f61ec40af871b0e421cec39f88f707720fcc3208d630139190639e873f0c824fbc9154641a7de19023edd6151a81190639d873d0e7e5a2a04cc73b0e7a) (q (ReplayFast.packedGroup 6 0x6d43e3915f24ea4ffc1fc83251419359e0808ecf039e01a40b392390b0e002ca548ee5019a022c0f68317064a3b5c774810d263135960808ecf01fe073c6b991af0fae495ca8b81fa9ac708a4147832104e6353e3f3929f235e2c56941800b247120160808ecf039e1ae47698229051e0c841398e850fce3b348d781670b0e1f7e77281ed1a9d1dc607e8317081e09140e782e5060e4c8416188030ffe2014935881710521f5c92b83cb07f23d740fd46b982023b3c20783f3048a073c1d38ee7055a4c4c76b8419062e3b5c14c8b151252091403492c91672093c183926929ce13e43278ee88b630aa420c40058b0200121a4c7711dd1040677383491dba16c476c81010fbe3b5a1a4c10b06923b4c1568dc9004201f21a4c10b23163b446b1828b0d723b64b0687e7103246bc15a8ed7081a05dc76583491dc63b640ed83d10b3a059a6b1c10b0306362c03e8ee31db6008423e8961a2fe3b82080cd671da604046b145b19aca3ba44b08ed31ac60ad476b85b10a06363c7704dd1ac3a3b424b0c10b12c2059403e496182ca007c19a82891dce19543278edd1aca3ba235ccdd10b610f9e2b78ede8693076c18b840d030638a407c92d7053e3b4c93c882f0f0e0fe41a3834f07aa0b94370868f1daa02143dc84e70d723ba419b865f0db90406085918b1da20a2cb06929f10061f9c8d782b51dae10341908d651dd2040476a808d06660d2407381e103c60f9c6ea8ecc86930ccc046810b00d63ddc7708d8f01d504066b2810b23163b446b982e706920d1c08095088b63042c8c58ed100d60794abb8ed51c120ad476b830705ce381c76e8d651dd20ce407585b112c1381e035810b2aee3b548c58ed11c120ad476b831b04520a2c0f282730fc64a54a4e8e071dd21a046d54e098216060c6c5807d1dc6008423389129ba3374476982ad0caa526a6e8c50509fe3b8428584e700d6042c0f28e071dd238246e88ed69c130c8c085918b1dbe021c7728ee105260404768822902ee3b2c13992332b25381e19c95fb0a1a00b4075427b83b60194006928302d24a7c008827a801b002c00690889c070214116932b2b5a3b441458295028238a2700c4831c5137fe37086e30a823b826f2c1cf03a2378676583af1db1238e23b8ee2845708ac18d829104e90c7608a8ee11bc603b40868e2902223b3c6f08ed3010a035c06a8d751bee3b746f282890516238c18e8ed91bfb0ea41d894329bef043471481151bcf11e47704de58066035c2374de389d213ac76f856f1db937860e792d89bbb11e47144ddb82ce3b2a6ecc64f1dcd3756aca8eca9b7b07cc34a8dbc9ba74b5c7694dd1a71a060c76d8dcf88fa3b8a1b4c28b021e05041b44dc98caa526c2374dc58c761b7437b8ee69b8701ac08680ea9b830ebc92b8eca8bcf11e423d8ee10c063b8a039cee50bce15fc771847508f201cc76d8ee10b5214d42294daf8f46003413948e787aa21260d381a480e73b942f3857f1dc605e47679251017e018c076847508f2118476d8ee11dce045476b8073053e104c76f88e7097e3b6420c853b1b5e24a433784b68bcf3b9405f806301da179c23c8ee1295e045476788491dae074c76f808729a236bc18a88779b363b622f3cee510ee17bc10f8ecf03a6179a424c849017e035c23a84791db63b84773842f022a12fc29d86f51dae12a43708ee90cfe1dc418c8ed90d8a0ebc31e8ed29b7304545768ee080e707d403980ed01ae35d476b81171b723b749b38467086e52946d983ad062a3b4a6dcc1f500e6045c76b829f031e018c04380ed09e23b9c6d6879124a236bc76c88e7875e239c7698f9304f136be0e883170f4536b676b829f03ea01cc08b818f01da2a448cb8037000e3b446a895ad1da608c415397229b4f021418e92828f5f19fc3f740bf9b4e38a405f8ee30f5e11ec76e47af89ce11b46d38daf1dc238a43d78ee909ea36b476f40bf9b4e38a427380bf1dc213ac76e8db7a6862bb623f8eda817f369c71480bf0196139c0b78db31dba13dc5768ee49b6735d49a1936708ce3b6c31d8753087200fc1d68ed3052e49da6d3c17b1b4d36b66d68ee51aae01cc273816f1b662bb40c74db382f211ec7714dad89ee355a473c3af1da605bc036817902f636c47678e291dca239c27b84f31b59239e77281d3052e03dc2818db511ce36cc76f4db5862a0c6c76b92f31da9239e04381d301ee019ca6887ab0f2248cc4734db38a060ce404780eb022a3b5c18a80030c763b9c37a86dc9b63140c5764da79aea05dc6d78ee11b4e3b641d583b31b623b7427c87e106723ba26d8c43922fd36be27584e91b5b3b746d5d1a31dbd369e6d38da9821e063a6d3c18f1d9e05bc03684e71dc6103c2ba8edd09e213dc27c8edf1dca3ba404780eb066e0ccc1968ed31daa3b5c14987e50f6115d6784917f2bfa4d9c010857500fa59645df904c9b4b4b84a534d9f80de35d48cb80771da200dc118803f006a4b8476d434d80d213a404380ff08e211dc76d8ee300a24e3476b8d991b3a1e8c3e887ff1b0a148c209834f069a0a4c14c82e51da615a47684d9d839e05ec7654d9b875e3b4a6c1cd831dc936460438ee708e23b6c9c68ed71b32357476780ff09d601a40e987a31b2136661888313062a0c6476a8ed31dd208e415692be9b23357476785f503a611c476d8ee7271a) (ReplayFast.packedGroup 6 0x1ae47148783062a3b5c8c68ed104523b340f08edd01ce495c14787bd246609dc402c63b08d91e0e766808329520d4477084ed01f6072c93d46b986a23b840f08edd01ce36da334c40f1f910f9e207820280eb004c76983511dc203ec1f381cb0642078476e8783051601d21f3c1e11dba039c0438edf086a119a07dc0fb01fe1ae20fdc23305ee0b720f0c3511dc207846ee41e78c761b720f0c1e11d9605ec1a888e31dc107861a88ee109d6004c76981cb03c23b3c07f81e70b0e3b940f981ed1db23b34a5483211c1d079e1a88ee103c23b3c07f84eb03ce3b640f58ecd2e3a004c76983151dae079c76c83511dc213ac23c8e2900263b4c8c68ed1051e20120f3c3511dc211e471483e71dc6034c773918b03f63b420f0c3511dc213ac0098ed3020207840f381e51c523b347728ed901f6161c46743e79ada0d4677383511c52040476780131da635d43348ed7062a03f41f3466981ce034c07282b50e020ddc2a0916920590f9e5418ee509e619a4041800b1d9a07a4765883f07cd2a0e54181f11d952a0e0f68ecd03e63b640098ed3247e20fe3dd883e89e713dc2798edc907f004c76983511c524c9c6e8466986a238a49938ed100263b4c03381cb0f5648cc009961d1da50f9e0e5923886a30d4476c81ef03d63b2c76683e7235e495a1f3cee706a23b640f98ee503d6079476780f707ce3b742798ecd0106004c769806703961e5c96a8ed1107e0332279c4fb09e63ba43348ede907f004c76980e506360c5454143e786a23b640f58ecd0106079476780f703e63b940f78ecb29523b9c0098ed30396039427b8587267a573c96f91af1dae0c6c3cb8ed525aa259476843519dce004c76981cb01ce034c19083511d9607a40f881e31d9a3b94767808301ee0f9c76b8701081e20fc3e882030bde150241fc0131da6019c0e594d10f463b7c27d84f71dd23b74334c4352bf50f9e1a88ecb03c63b3c07b81e91d9a020c0f88ee51dce004c76981cb01ce034c14a841107ce080c2f7854100263b4c190806703961b8437a88d91dd220fc3ff43e786a23b2c0f18ecf01ee07a4766808303e23b940098ed30642019c0e587d10fae1e8cb8f84f70c760f9c76e435180263b4c19081cb0cd20d4476780f725ad19a60098ed30f7a48cc14b80131da63b9c0e580e50cd2583497b80f91da22a0e76a8ed712cb0bdc4b2497b8df2150243dd4db05c50f9e27983e68ee303f407c86b99d9e0404714423b86260b9c77c40138476004c1538ee6802708ec768801312f50fc61558ee686a3078c0f083f080270d44714803d0026072c07c80770f2220a43da86b906ae3b6235cc1ef03d60fc66aa8eca86af03e4206831724aa0fe417282e707e10d4611d828302020aa4152816f1d9e3b4476583571dd206241a887bd24ae3b340f594c51db207ec76e435184760d5c7748ed7082603f4768828304fa004c417878706a23b643b893cb2c420fc676a83d50d1d0d4676b80e7080e4cecb5986e10cfe0d443f782e5239d0dce2368edc847705bc11d8ee707e23ba4765837301ca35c4212c65505110fc670380d3003e01f411dc23b1c123b2a11dcecf03ca3b640f38ee50476381c1a4423b9d9e079476c81e11d9a004c07380e501be03646b9823b04723b541f883d7276e532c541407581ce034caf8807c8027004c0b78eca80270a2c009807505163b9c32786551dd20dce76e84f901a6362c76d84711dc24c9c76884250d723b6203ac28b01a60394a4c401381ca38a4773801329ae359a009cee70c9e3ba40098ecb03de07c443d40139dce193c77486551dba13e432586531c52004c77281e71ba9004e76e85871dd218ec0e580e701a635d40b387bf108211e446384631dc23b7c03a84750846003c009927b1db60c9418c831f097e3b6476b8ed50952100c1b994c69c0f03946ec82889bab3824767435786ae07946ea8ece86af059476c8e091d9e079c1ab4dd582ca07cc77284fb03d63b34a5481cb1c5203dc7038dd49c1f020c93d4e0d89be49b4042800f1daa118c31d94e69c170bdc1bb4e0983ea057e0af81849c0f039c06980df063e0c9476a8ed92aee07bc0c24dd58106496a6e2c65f25b5363e1d781011b1e4c4c7704d8fa71a3b6c6c7865508e23b726c7c2a906524c2c1444d67853a3b423eec0fb0fb9359623c8edc9aa7104c97a497b9dce0aac76b480582023b3c07f806b100a18ec31e8ee91dce0d3476f897b021a3b5c18a84132c3a35943f3497b8a12023c19c919f01d63b940f585871d9a020c996897b1daa0c547c78ed6900b08a40808ecf01fe073c03582770fce46bc6b281672472354c209858729520c8c76b8ee501163ba4086919e8fbf1f840fd8ed902023b3c0e788051da6359c3f391af02ce48e42c387df2951359e11495a12c3a09dc7748311062a140c6e28ed6900b0594212c335021e040476781cf193a486c03e898b1db6007c77284250512161c31d88048fc307ec76c81011d9e073c145828f053232747738ed31dae4e3419a810d00fa3b6c3f0801f084a0a2431d87c71dc2262c7728587100b46c40b341fb900a3b840fd82991dce3b5c3e3d38d1ab107ee03481011d9e073c27580ff1ac63b4c2078d651ace1ef4935882f10361f546d383d10796080c0fd8ed50bea08e43e38083019a0c5c1928ed71dd20aa46ec96928f8f))) (q (ReplayFast.packedGroup 6 0x1431e828d00291f7e3c08ecd03b23b740b68ecb02320f541f28ed9267a20ac9e547bb8ee21eea3e2c69503460b8a3ddc16d1d9600140ee92d6802b4f8400a84628f0306440b6838f026519760ec8edd02da3b2c08c80230052004c07680fb01d63b8428084fd1dca3bd476f43f180ca001408c925c83b307642858ee502da3b2c27381dd09fe3b8407d8119000a141476f808724f50e4e3dd958c86430a5c71440c39dd202f628785090cb901d60118029002603b407d80eb0a063b82002c3931dd2030c6ec838f07263ba403a8edd064219fc06180cb017a0c44018801d004600a40178d7505120a2c1f88ed706260c5c76a8ed90d261a541d783b10e5e3b7c7658551026210ac76687811c520a947688dc1000a1edc771884b0fbe116424894b31dc11e06944803d1da2535c77343938642030c188802f0d620c9418f83191db23b5476b83930f021f0e1f882888f034f1c14186a30d4e4d7c1fd82da87270c8418f8ed50d2e0c9476c80c31aea0e3c1d885550e5d01d603a8edf0a0a0766018846680eb0c84061802f091a076476c807507263ba418f83191daa3b5c8e786a70d321fec7734393806237120ecc0c300620c943c0407587aa030c0638119075e3b2c1c98e2924721edc3e080750a1a142c7748ee5063e076476a83e51d9901d60618031005201d4774865f08dd0e4e018896101860ec41c783928f03371477443938f06030a190c0c306423ba418f8ed520e60c9476c83e5006200a4011801d07260ebc099c55502650c8619085030a1a143c2848ee11dba19767728edf08f2213a190c0c30622008c014802f002603ac19082e31daa0c4c76b8dd90db20dbc144432180520c4401180c3006200746ba83930aaa1b7c32c865c81870c440118029005e004c7698323062a0c6c7748ed71daa030c19082dd25de1b6a190ced306363b541908ed90f020f9406183231dd21f0c77285551b791f0e769831b1daa0c8c77486951dbe19fc1908ed90f020f9476683d50196046401881d90f8a214424a842b19aa3b723c0ced3062a3b5c00980290622030c1908ed9004603ac18d8ed5005e473c1b294268187008c769883f1dc20c6c76a83151dae0c8476c83231dd202f41888119005e004c6ba850f1dca030c9c8840905c60e3c767840b0d2617d409683b31f923b2a061c3231dd2142476f850d1dba10ac2878ee5004620fc770831b1daa0c5476b83211db2032c06280c3023200c400e802907aa0e4c1f28ecd03b21f0c3e28851092a19fc84d8ed104521e0401e884f9b2238a241fc3231dd2004c2818db4900b00cc23547dd80ca019c6cd8eca8f0735d423f8edb25c211e476e8ee70caa11aa35cc06701f60a5c97b929f1b4e07440ed86699d9e3b2c0bc84831dc5194e1938964886b1434009832d1b86006c4528ee687cf3b4c1148edd2b421fac94f923310820f9c6c18ed31dba08a4ad087e7235e4a7c27c832300ce040476781e91dc203ec21a8ee302f6367458a8eca886b11dc76e43e789f20c8c31e806702023b3c12a84631db6003c02883e71dca07a477080fb08ee1eac6ce8ee287cf040476781d3250603b407e807d1dae0ad47734369822a0ad40f48ee5002601ac64e83511dd24e3476d93271da20f9c769822906d23b74457832b05a90da60f48ee506d211ccad08ee30fd605ec4208ecb0b0e09521f3c01300d6045415a8c9d06a23ba40f48ee509f601f401093271da21c043298dc90cfa363c76e87610fbe3b2a1a8c32d25090b2620580fb082e3b3c0e992490fb908ee18f82c883e30404767834d1dbe141c047801303e23b5c08692ed0dee3b4c31e8ee883e318ec0f8823b04ef0a64768423ba3160354a6b82931da507c66cc86e102023b3c6ce863b09d603ec03481f11da2462c06a94d708263b4c1a788030ffe4a7c6d741f19b321b8431d81011d9e0d3476f84eb01f601a403581f104763b5413b8ee90c7a3b4c15694e684ef1a54acc41f18a0e023c27580fb00d2004c07581f11da618f4774919f06663b6476a84111f0d07c60098915066e3b54774808505ce54f20f4c0cd1dba04047678501021e07a47718d9d0c06150477393270e023b4476b829902023b3c3808ed701fa1bd4774831909f24c9c76886e1021e01a4035801303e23b4c48a8ed504770214173922483e31c0476b86f51dd20c649938ed1021e07c20f4cee7019a3b740f48ed7271a35820f4d3271da2043c28080cd1dba040476780fd1b3207a490d828b055a3b4c20981f11dd2213c37a8ed90a820744b0685ef21561f9a0f8c1011d9e104c11480fd00d6004cad087e7253e1f5c401823b069e3b546ff94ad0bde3b640e8820283d3244c066c1011d9e01ac009850b269e008421684351dce229476b81e1021e033477184130ae9078601088a51dae10d476f8087085a3b6c77084e91b9e36640808ecf01fa4d4c6ce864d0caa3ba476986e300ce1e8c209829325390336301890523061aa42e584e280eb004c18883191b863b5a009c1cb00263b4c1a88ee101f61ae471481011d9e01d477281f103e607b47658ed91d9a52a4190808324f61454334407586a23b8435c8e2902023b3c2fa84ed01f6004c7698067039601d476581ef03d23b647668321010603343eb83e680eb0d4477084ed0d7238a40f08edd01ce09dc0f58ed9100a01d213bc0131da6) (q (ReplayFast.packedGroup 6 0x3b940288ed703763b742c382b502620da43808ee9264e3b443f08b610d6e2d92028c1311dd209dc76581011d9e043c0f48ee509f64c9c76881cf00ca01ac00987711b32014412a82ad1da658746b1929f1db226049414255821e01f4010917e80a336643b881311dd209dc76581011d9e07a477284fb039e3b741a8858700a2137c76d82551da60ab470641bb89fe0da40dd88a487271dc46c2435182623ba49938ed1021e01f414582ad07cd0c76284832d1b8509de0bd8ee304ee0c746b68edc863b09dc76e817b1dc64c9c0988ed11dd20c7476b82991abe0f9a18ed38d122509de009817b1dc60404767806b019a3b940e982771dc2043c27f857526ce104c1b48ed684ef09dc76b938d08fa3b6a13bc2771b320cec0808ecf01f6144c18e8edd082605ec06682031dca184c3e891a31dbe53443ee841913750c7623b8d8084ef040476785f71b0105960b281011d9e0d3476f845f0f8e3b5c6ac806b000a01446c5907501ae08c413b80c39dba040476780c31da621f431e8ed12b464a7c401831c81873b9c0808ecf069a3b7c04786e3063201ac275806901f6004c0b280c30f0e05ec76581cf08261eac4a389991251030e0808350817b3b7476980c31da208a405e8ee908f25684714929f0202200c1a8cecf063b104c77d40c390fa030a16ac1dd03be378213dcee70556201421241e787aa4f2a0b4d4e31da200f40888ecf022a3b8403180ed1bca0a74773807705561e54a738de31daa369c18e8de0826304c476b8ee70dea140c289801302d2033c06880d5295e043c7678e2904f63b4c16a83511daa079c0e98db11dc9079e18a829f08261dc43588d7303ce3b6c01f8a910f321e1ca84834e83cf0c543b893891da208cc14f800500ba41d401a8edf085a3b7427881e700050d4609885131dce05a4a578ecf021e38a428186f504f63b4c0988ed708261ac42898d732a12239216ac1690a2652bc6d4427b81aa0b520b4ced70dea140c00981691dc60d448f180eb011a3b5413d8ed305ab193c36e427b85263b8c1a886f50a060e4c16a84131d9e040413d439383ce4a4216ac293062a1dc416a43518ee20c4419c8333066e3b6476a8ed3081a0a4c97b82d5a53e200c1a382e71da24c9c13dce29090211ec76d8edd085a57ea0b4c6f50a06150429f8ed70ee2004c301860b1dca3b3c27981d308260b547698067052609ec31d835102d20ce41998ed91daa0efc6d341698db205a4075435180d601b41a4c6411c510b5676b8771002601bc19b864f2b0a245415386d905161eba13dc77100260c541498e0300063b54714808d066601ac07541319dce1bd42818d75022a04c41b4864d1c523b740ec8475216e3b6a0ecc53f0ba215020b4c8ab0b4e19d2098cee70a061bd48c3412f875e0b5208cc57f1aed01d603a84751db901d619484251dcd0056195841723bd003608a8350800b076476e87811d9a001427b84f1025e3b92002c7811d9a05b476580050232008c0148013001a3b941a4827b002a3ba43e2850f01d601d477094af263e3b3caf18ed680eb09ec0068ee5002a3ba43e28075069205b47658005023204c476781cf02d100560068ee504f601d41a487811d9a076476e816d1d96001408c80230052004c00a8ed7263e3b841c98ecf039e11e47148dc30a0e4bfc76f439384f6003477280230f023b3400a8ed7263e3b84098c1d91aba3b7200ac1d91dba04c4769863d001a3b9413d8075069205b47658005004600a41468015039e1974767427b8692003477287811d9a05b47658005023216e476f8087072609ec77483391db2076c0b4427b87261e04766800d1dca16e476f834902623b4c0ec8edd02da3b2c002863d04f620e476c868106623b521c9c349001a3b940b68ecb023202ec3b88ed7065a0c9c0b18ee91daa1edc4258392869304c4769800d1dca076476e83490ee201d476b832d064e3ba476a863d2b1a38fc1c9434983b23b740b68ecb0b023b8c0068ee5004600a41a481cf1d9e0fc432ed3d31ad10fc607489728693003477287811d9a0d240b683f11d9504c60068ee502620cbc76a83371dd2021400283291dae1dc40b68ecb00ca0cd476c81db0f5a21441c9c7811d9a076476e85b911ae3b7a098c3931c521e047668131006200740118029005e35d40b282892d56192c773439383b23b7423c800d1dca01d43c08ecd02da3b2c0028119004600a40098ee127a6140476780eb039e043c71485b91dbe021c92d4349810e04be2dc8ede80eb008c014801301da03ec07585011dc100360068ed300ea0cd40b68ecb03ba076476e85870f023b34098812f000a04646ba834902d202140438ed51dbe0f94839869707621cba1a4c02f0ee219741a48ed680eb0034769802f00ea1dc476b83290cba0d2631d87c280eb3b640ec8edd023205b4765933d24d6003476981dd0b0e019400281691b4e3b5419787c5069100363dd8ed703b23b7403a8ee90c7a0e4c0b68ecb03ba161c00281190cba00340b4439383b23b740b68ecb02320c9c76a8393267901d63dd8ed702da3b2c0ee81d91dba161c0028119065a01d40b487c58f023b340178085010e3b543e28ede8f7705b476581dd03b23b742c3800502321dc43dd8e2902023b3c3fd8ee902d200bc04280871daa3b7c3ef86951e0d1fee3b8816d1d9607740ec8edd0b0e) (ReplayFast.packedGroup 6 0x43476f8087025e033401e8ed3062a1dc40868edf010e003c714806301f6040476e82950c76461476d803f24bd04be07d80cd007a3b4c18a800f1c520a543b892fc82333b6427f801303be074477292cf1d9d04366ab8101820203ee06480bf01f504060808ee1001e38a4086847b1dc6354476781791d960774772850112e5043601e8ed302023b8408680cd062a003c71482950ee2000a086c63d02623ba207dc0cd007a3b4c0078348807b003c71480fb1dc2359407d8ee1007a03a40078e291dce11a457640fb9dce03ec95b8edc81f700f41978ed5010a0cd476c83371dd20c440668771001e38a403184f9021a03ec76f8853085e12fc33f845703ae01743d58ed10fe6527207dc03d066a3b641978ed5066e3ba4066877106761a0407d828b054e10343f740fb807a0cbc76a83371dd21a0408684f9066a3b6407480cd0ee20cec0078e2900c603ec08c8ed10fde0fdc20886e104510466118805d2e450436007823d1c5103ee007829f1c5100f603780cd001e38a4009803d1dc249c476f810d1dba0a7c07d410d807a3b84037801309fe03ac0168ee70caa4e5207dc03d1dc201bc0668013091a03ec7728501122a03ac76a81311dd21a040868501001e38a42f38540821b04c47738ed50ee21b8437d834b0d3a3b44153894281f700f477080cd001e38a423d8ee702623b8c7748165063213c40438771001e38a40319283107604bc18c8771001e38a403193df0f2218eca6b91971da100f6773810d019a1dc40078e2900c61954ace93531da23b9401e829b09da03ec774831905aa15bc76f808724bd03ee32a80130a1a058a066ced71dce04640668ed30652195413d40cd801e38a414b81bb1dc23b5c08c8071019a003c714801301f63b441158ed525221f8c94a822d03b23b7c04780eb065a0cac7748ed909de1ae20ecc0fb1da208ac76a8ed7019a4a443f19295045a07640dd8ee1023201c4773800f1c52004c24684e90d723b6419580eb1282192432686a11dd21a044a1422d845a0c6c04281d903763b8476b8119001e38a403180e909ce142c282850d0d723b9476f8ee91db208ec16492ca845706ec7708ed71dce003c714895515d903ee0dd8ee11dae046403880cd001e38a400980fa83b306ec7708ed7023201c40668ee7001e38a4009828b05620aac7688ed301f703ec3c892510456568c76a8ee90a1a4bc207dc00f1c5203ec96a41bb9dae004c773811909fe07640dd8ed283b30aac19486552b0906ee7738701023213fc0988ee9002601c49788ed503b226cc25580cd0c0a130c2678edf1db613d43408427092207c442641199dce3b7408c81bb0e0214fc0ec800f1c521814267823c84ab14fc0ec9194847b11d476d42299d9e003c714847b0a82182c77141f1a53e56320f4c3271c1506ee0868ee082333b740668ee7001e38a407481bb023207a48148de683d307a41b381011dc2003c71484751db6133429d85cf08a507a606681bb01d23b9c0078e2906ee1c046f341e1801e0c8208cc0cd1dba06ec0748ee7001e38a408c81e106ee1bf4a21829d04ce3b420f0c00f1c5218141808d6682333b740078e291bce03340dd84e701d2038c06e8ee7001e38a400981310e024c1c27e8ee906ee3b9476f8119007a3b44180933f0cf90466172870102323b4c0f08ed10ca63b5434088a8823304643c88837025f231c0978eca823310ac08c8463107a46bc16a812f1bb504660078e290b0e3b2c08c8a911d9d078617295a304521f8c94a867d04764cfc17d8ed4837703a407180dd1dce003c714801305160ac41558ed11da600f40dd8ee92b461fac92888410f222a4476784791dc24c1c27e8ee51dbe231c6be94d28377003c0f08e28819b003c71480cd1da606ec76e81e78c7a3ba40f0c1311bcd06ee31d81bb26ce3b820ddc00f1c5218ec23f94b51db505960e981dd1d9e05e4765416380e203ac016846e819b18ec77382ab019a4c0477040cd8c760334086cedd0203003c6ee40cd865209ea061c23d051102f618c9282801f003c773405183ce0692007c1011d9e09dc7658065039e014477080fb001e0a2c15a82ad05663b5c7698ed11b32104cb0e87e7253e48cc8d787d7100648e41c9834f001614643d5400f80a23b8407d81011d9e09dc76581cf00ca043476b8d99017a3ba40078edd0c9a57ec2b781e11dbe3b94a6885f51b19003e0288ee102023b3c1a68edf04ee3b2c00785871dca030c04187b08187043476b8d9904ee3b2c03281011d9e073c0288ee101f613ac3d187d1001e161c77280bd1dd20d3476f8509002636142f785ec801f040476782771d96014477080fb021a3b5c6cc84eb24da043476b8d9904ee3b2c0288ee109d6040476781cf01f6137c23b8ee3017a3ba41a68edf0a120214005800f1daa058c23183330d2a49ac31d86d90faa07c46a98ee4817b043476b80511dc2033476e88e31dba014477081651da60a3405e80c2819b014477084ef021a3b5c6cc80fb02023b3c13b8ecb039e019420980cd1dca17d41c987d10f46002c7e4410d82023b3c64e80511dc203ec13b8ecb039e019408681bb1dd213bc8c6807d1da200840c481e91dba372476983231a9e58720f4c0511dc209dc765845f02ca1f841f341bb80a23b840808ecf002610d418e8edd069a3b7a028c2770202062413b8ecb03d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d461a87350d562e443548c090bb6308c3a5822117f6231494d87cd07e60fd45f5838b07d606440cf8aaf012a06ca0b2c16522511df65b683c91a711dc62a68a9323491b96229845900ae467236cd5ff167a2c8c1e48bfa8d731ae46a586bd1a991ae635a86b71a911ace281897a8d2f078454c469583a607444744685812a37b2334c6250c520b8a32fc61927ee226c782465d8d6a3124abe46538d3e1a6419986dc8c935484372415f8d6e057a320d4610e1518f62ea85708c0b02143f845e78c1649822dac2d9048516c61c0839c8aff0eec1de8335018515d6ab083a08a1b562495344f3a3fe04740a9931489db2c2c5e68c5b17950b2e127888910160b2a26fc59f0892589a261c6170e1a548c34d44af88922652234c0630cc510d66118bfb17d610ae1fa92a6884f175c0e44425a64a4d421fbc40f1cc1080610088d887e311242238cc087cf151c3a3943e87bf1bcc3b743bf8a9a127ca36857687273a942578ea286d30da41c98b44876b10e42334393888a2d021b9c05b26b90da62248b40820b041405a435780ae4d721a8d2992af90d3606780d904490d2e8a3911d08fe3b0a1a4c5b1076d0cde10e920e865f1a14a8283d886434c44b5983e8863b0e0c323960085df1aac55242e9820a0b9e02980b085ab10e423542c9a6c63072156ce83052e0a3c739429b8bd6010a146c6a513c909ee01982db05c20ccc540427789a64d1200ec02f003a09a213ac51f0dc908f6354916684771aac12f89fc8473153cb7f422d8d8e1dca115c6ab06ce1c2a114c6cb26d5079e22895ea83c323ac08e41df8d5a0c3a0ecc5cf0c29075e28986128027004c7a38f2105ce3ce20ddc24f28f50656392872d077505a6230864482cb027423f8eae82c71aac356853e82bf186417741318d46499c34c412f8a1603ea08cc381049e0f7c1629645035a0e72086c6b30dc904061c594352cae3d1491440fb83e617b2066c6a705a61a7a064ca73089e030601a862d05b202fe24f9382817b00d42a8844f1f0901d608480ae80e71ab4b4440638e561c8c1dc405189da077c3d1404b8672532201ec0fd0179004e00990c305d64202009c2ed05d241e2008c32d0df20de2007c0ff270d002e36a86dd0a121a7a003c499000b1a949e3400380063b2c007815f002252bc0078e2902223b5c6b28005062e3b6418c8ee9062a3b4c00880d71aea197c6fe400580063b2c00880ed001e38a400280c90016001ca57400b80063b2c0078dd4800f374c0038edd09da13bc7728ee90cbe4d4a003c0031d96004400784eb295e3752002c01101a2033c0078e29000a35d400580071da6004c14583a907620a7c14e8ed71da208c405f80751db5004e009800b000e3b4c01e80031d960044076800f1c52018c3be403d9aea021404380831daa3b7c766823907ca524c83986a70b6a1dba003c1e1007a001c009c01100063b2c0e78ecf295e0774772800f1c5211fc76d8d5d26aa3b72003c0131dae07840018ecb002203b406b800f1c52018c941925f2b9e4a7c003827508c218ec1b9403d80063b2c00880ed001e38a406087e88027000c765801101da003c71481111d9e073c96b400b9db200f4769804b00263b6c00280851daa08e40438edf002203445138ed10016000c76581db01da003c71480511dae48e4920919680a3000c008800f02220612009c011001e38a40098ed7022a11fc77040138096020c766800b00063b2c0ed8011001e38a4002801300e652bc767841124724b043de81a7105e0142039c00f08fe38a2025c0031d96076c00880ed001e38a403187a325061f44935807300063b2c0ed801101da003c7148063000a004c77094af022a3b3c76b925708224ed476688e7009501ce0018ecb03b6003c71480730f723b5a05fc2311b4901ce00880ed001e38a403180031d96076c941926b000a004c08881691d9e1d4c92b87831d9a0e2c424924a807b000c13883b68007004407680d1019e003c71480051aea00f476e80cd1dae000c76983af076a0eb476c829f1b3e1e444148073017e3b441188da5047902fe00880d7001e38a400983571bca3b3c10f85ec800700f476e800f1c52079c0668ed7062a003c7148295007a3b7405f801101da09e4001847924a2030477394af0f2236b476740cd807a3b746fb8010807b004406b800f1c5200f40bc9343019a36e408b40cd8026004407680d701a2003c71481151b663b5c6da831710ed00f6008800f007a52bc0c7403d9dc6003c7004011801e38a40808edd021a3b84008803d0a163b940e981dd0cd100f60868ee102023b740078db71c5100460868ee1001e38a457680fb02023b74066803d1da60c540078e290ee2018c21680112506021c6d5401182023b74233929f001e38a403180cd0ee203ec01e8ed3062a040476e85051dbe021c3d287c1052a142c77294d10ffe0434770850d1dd21b8c1a7840b02323b54009812f1db2509c1ea83e504e63b340088194825f033401e8ed3062a1dc40078e2900c6040476e85051dbe142c77294d10ffe0434770850d1dd21b8c77f411981f6033401e8ed3001e38a414a87712469043609881011dba043431d9366821b043476f8ee902023b7427f801300e204bc08c94ad1daa1a0401e8ed301f6033418a800f1c520a5494887e30fd6212c41886c50dc214fc2558492825f) (q (ReplayFast.packedGroup 6 0x448c82b831909ea073c9e14c49a2521b8c8744345867e0d145f240878e6a1cdc67f4085810a02040438f30988715442bb4c418ea60eee1c183ba8c8f023c323869698771cbc2aac5550aa600d261ac04f04d5191e21d8646985b1db43084c23a79e3e72604cf8919052b2e2cb85a116b919863a982310cc209ac313869689d313ac27784e9224d2b1623b90ec95872b0c2c0841121cd2b0e7f2858121fd2b065c08b1306862cfa55fc11f1f912a16088841706f112163a893d12e422b0c5608c17157e121456391e11596148c61193be890b2b0460b8abf0e9a11842428acb18b62a145628c090892211630c8867090f223442288990c6e121c1488642890b5c845618ac1182e2afc2308523090a308e2248ac4982f1d449094c09957e50ec5604509819a1424a044bfb80f6045e10f811697d714e43834a67a2ba34ec69485931a15075669785dd1a35073653381cd03aa3ef2533ca671f752f2ea0f8e59039e3932168c6a70c5a0b4434d4b91811a3c2a1f1c1eb07c64b925c2ccbd0892334a5a0c41b084208740254b3d8c32093431b4b318c5618b4488413b82760ba2596d12121921a0488841d383a607747e14b2980d60134a3b4b23849e2bf258bc62b094e1a82348c7290d22170a527c5c70bd217020f1c1ef03c610745274b15870647fc397856726b9052e02e823104d601bc046838323fe36940a5935c959b04542a04997a84a265a3e4c4e12be6136a242c59523861f242424235846a2b32578c2d10c5a5be2002c49f00092bb61da866a95ab0e3c98b4aaf8d620a3254ac2d10c5a090a543c51f0dd9042e08581409507006c9d54a6381120c1a3c7c40906561e3a518c339081127f6018802102b9279600c802300d628c24d9c6d3278d266e12b825f006903ce0798346930303bca85497b87ea236c94d92750e225b5247fc8ff180925ce5bc8cad078630e24b2cb31078a2c5a4b0c5330e152556661813d15a9251ea87839c925332ac5318c36922b0fd48da487b8e4e1c84396887a922729942e149118292055401a47bd82da2a52089c1130f7921d62ca8874920b1d2c651490389362a1a475c0f324dd239e110902291cb1a8c72448e389e2266a359c1150d6523663568fa291af0be488a4569809e15a2008c1150021233e2ea95d6919b171c48148c786ce2bc245bc32b272122a635596be85d31724a0e41bf837e0ba2452c6a31ef5228639b89108e331cdc38c487d8e72311a096c38f025921e6351969e90ef1d3ca08412b824a04aa103c5cd040d214e1c68b8490a31aa4596484f885a10dc2bb4849aba65b0241fd1a32bfa138241ec05923e11eae2e8861483b701940ed87aa82cb1c94b12409d82ca027423d847708e63a920b2c165107a120423e8eac907b441c2418ea082cb059488448058c323e0a3ffc44d0b42515a3ddc73311c24834442870d2af11ec62d2953b10fe220444488cd2b9a55e2100c2010f751ebe19d85130dd9197ea749152886b177493e4201900a10d46048201182e11143d8845c84031ebc10084350a7630b46048c410a3e201432f8bfb0b56384c92987fe8f5f1d442d5843518121ebc3b147fb8d564e7a21ac201186a1cd439d87fb107a47d44768201185a197c21a483d9e0602e23fdcc350e6a1fec620865f17f608046168aaf100a20ee29192528ff72abc3a88c23100a0804616865f17f617743af971311061fea41cc5dd0e96471a402c805184520ae23085dd2165197e1008c2d0cbe1774611465f984620ac1f98201185a197c953482b883a20140fa8201105630b241bc213281d20c635b8648905f15149fa81949057565c61a480584021664616465f8cbe23b23ffc8a7155d1fee44788d323e6310c3368673186a30ec5918619200e55e45c88c090d561fce2e5933e8fe30a1412147c18a463dfa100c2010f6e54dc621465fa92230d2100cc230f6e310c3e085db040231043a78c3b08c2197c61a47ef8d6e4ccc9fb47eb8e6e53ba3ccc79928751fa630b86328fc7174ca4494388fc3165c3c447df82a2063a3eec5a9282d1f5e8d192dc8f8f103445b47c58ba637ca3e0cc230b8e5c8462187c311961f043e2860c8f835c8462187c311961f043e2c5a90f891f0646585c70f821f166bc8c168f871d2cb3447c1922e214ca0e47bd8a06012a100c2010f77310c3dbd65b0f1108062d6820118121ebc3b247b18a8e308a3d7c66d187630d43d2c7350f491eb623591328f4b186445046c590f21b12100c2010f4a310a100c2010b5a024a3d2c2011556024a3ccd5c70c651e1e3a787608ebb173cb2346fb8ba235fa100c2010a66302437d8c170eba5c84621901918690806100875dae42596c621420184021d743819721188647cc46588890f0e19bc61a8c3b0c3218cc22486fb182d1e1eb908c4323e623248af85db11ba0fcca9886d88f031d4c594475d98461ac4b908c430bb64584b90859d18851bee1008aa485db186431f42018bb61db435486ab186a30245c8878118461d2c1008c43088e1e1c30a875d0dfe14e437d8c3b26a6118488590eb29c24d047ac8aa905da42323c3c4470b22169c60b90b308c237d2100cc230d52302461a82010b2240642d48c1684031d2c61a87350d562e443548c090eda17bc37086150a261bfc37d84470b3a55a448688e921ea418c12580fd04011e0e2d190188f03) (ReplayFast.packedGroup 6 0x3a22275c21d084113a62ce8bc4890f0a9cb8b44638d321a7c199936888230cc443d431f82ae47fa189c44712190a961528e6f247a3aca152cebf222e11d489641af8a36148c62841a9848a211a0b3c619090d052e2eb8578824f4f9c5e285971771047e5d68b1c818b03146f440cb8eda4a94afc40c59b9a06bc0d48ef081031ff4b6c400f809e08c415289a700fa03546b7800f0ea6033c0358c35070610e434b4069a31a042c2104065a23a44cc2389146808327d409e8946801f0a94027807d001e03546b786590462269c1358753019e01ac1c18c3a801f013c152807d01aa35bc3a9810f019e042c03586610c9601040a580691abe003c23b806508e64142032c63b01da01942c087930f7e210404084f9148e49b2040c473223101962398fea801f013c152807d00d2043c06b80d30216003c82b80650bde17cc2f6912a80cb0a94027807d021e003c897810b20ae4634873806b01aa35bc067866100d2357c7f785910c9603b403284fb09ea44ac89180c521fe10442dc8fc9023e4092032c06b009e0a9403e80d51ade033c118866100d2357c087800f1fde042c82b81cf0dde3d5404080650082192c3a980ed231a269c93687a301061f4481292e715860ea46a7400f80d6013c152807d01aa35bc067866100d21bbc3a9864b0296003c23e8f4c801f01ac02782a500fa03546b780cf0cc201a46af87530c96052c007847d1fd1003e034804f054a01f406a8d6f0ea601ac06786610c96052c085800f08fa413a007c065010201a402782a5231a01f402080ed039e17dc0658ac50826328c973811f0fa2409c3d1800f09d216e489c40cb854a013c03e80ed008201a42fb81cf00ca020427787a30f361f44973804f054a463403e80d51ade1d4c03580cf0cc2192c0a5856905ca4ea420990e080d30104152804f00fa043c076918d02161bbc03480650196059c18981811eae43a482c91350102073c2098c4909de049c9324313809e0a94118972282cf032c03482a5009e01f4087810b0dde3d54894905703023e9c09393ce81970a94027807d01aa35bc03580cf046219844d386ef021603b408787530c9601040a5806901965c8c0c0914920be3d9459484f9039e0204041926d2056161c8a285b90b6e10fa0a5c9a704622c5413540cb88e213ac0348041054a013c03e80d51ade01ac06782310cc2192c3a980ed0216269c1359723070606046a790532042073c0414069809e0a94118918d1abe355c035804f054a01f406a8d6f019e08c4330804101960c7c6af8069054a013c03e80d51ade192c1188753021e03b4067810b0dde269c7768fff1fee3f0404084f90dc60624594841302960ea497084711fd9052e6208fe704ca07441729264819746340658fdd02f643a2065c0cb024f0b942b440cb80820a94027807d021e03b408586ef01963fc47fa8fbf1dd63fbc0c086e31ee2258c20988070f41032e152918d02161bbc1d7817302f641247d48f57220241640d796f480830a948c6810b0dde01042b482e5024e052c06583af02f6440418b90e88297052c18c8f5b226a41749e781811f59052e87490471e7e06046114127a31a0104152804f00fa03546b7806b0ad2043c08586ef024e08c44d38d5505ca1d4c135814b0c8e059c897847d2219059e18c8c9d08fa4382093c041009e0a94118918d2e4605cc065cff506323f72062c231009e0a9403e80d51ade1d4c08589a7075e0ea46a88188808315a4035804f054a01f406a8d6f019e08c4330863b021e463408586ef05ca01040628313062e032c15286ef0216013c03e810f04620b940b380d51ade192c3a980cf134e01acb918181024e44141d48da508e2447a0b3d14920c23da40c093cf1f65032e06580c70b02059c3df884108c6108c34b826a862743cc23b8d62818b01ac02782a500fa03546b780cf0cc203143a9810f231a269c18c831308ee11cc0a590e286270104035804f054a01f406a8d6f019e08c433082e50c961d4c8c6810b0dde269c18983a918750c4e18c83251e7a411486e93cf03023e6a020d18d06260c9418c80411ab20ebc0bd90dc9ab30a940278231231a355e7f0831f83025c8a020c3130632013c152807d05ca043c8c6804108ee3f7a020c319064a031c152804f00fa043c8c6810b0dde0ebc0b98f3d21b641147cd85f7008206bc78f4313809e0a94118918d062635747f14313809e0a9411882e5018e042c3778317063e357418982a5009e01f408784771ff10c7e0bd81811f8a3bbc7b98041035e104c9eb43139ffe0ebc88240c585ca032c06380c5054a013c03e80d3231a042c37793d91aae0c4c6ac8d61075e05cc0bd83ad02da0fa47db80a120ca43dc86a81a51dfa4932189c313063e0c6481f8f2b21824f3c0c08f948627358c18990d51e76410c0c093cf1f31358e87b8f49209606049e78fa09ac346346ac8d609aaf0a94027807d01aa35bc32582310ea618ec067918d134e01ac6ab8d591abe35867ed83131fc5357e152804f046235760b997229ab34634192831f06323f5c1d790bc9aaf032c063858102ce1efc420846308465a5c61d4d559aaa43b418f90be9aab0c4c18c90cc9aa73d5489184b1220d020e041900c9aa3023c397843b1651353e0458c3a993b32748834cd3902e0f2a660c0d914ea1022651c4131f91327603290e71eaa))) (q (ReplayFast.packedGroup 6 0x4c8a037c6a9233101b6227863c80d70444193837a80c30a14a3a4027872638da00cc019108206e47608018804b11d485140238c42501a00cc0190f12008c4c988fa8047009410280230562047401280190e8216448f988cb040a037c011835f0ed604d440582212baa009c4c1895b059627ea013c8d10f16232c43185650892174c06f836d004e1dbc06f89d914aa1a9451b8a4c804f0cec03892c5175e2952011c1ff00321dac09a87410b22202c49883e712590066035806d01be008c00c8213030a04d450980272caa01842c880d08047009c03085a903710066013820501be01bc036806b004600640ae8185082e0eda013c0610b2208140ff894b004a0ac41d38be9026a009c50940d1a9de151c5154061840a07fc4a580250562478c3a0813504ca2fa450988fb004f1edc5154025804e081406f81ff12960d7c037806b057a00640128a5d04da01842c8873500da01ac0688185026a055c2578a1281a3081406f81ff12960db453d81f504421e4a030c0df03fe009c4a5806b040a0db407180710e822b3444b402780e201ac013801901a2038418f874100c2169422c970681c30994068c5910d82164406f80d103721dac11095d52af65cc4a1c40d181a2201c10280e310d619842f3876b0dfe4e842d740d1840a037c037806b0032009410987d10c1224d410280e301c203443c2876f26fe058c1bb47d181be081407180d1159a5b941b683670bb210743c293b284cb1d040dc4205840a099406f87d110d608840dc486b80da01ac0c28807abaa06e23e8c0df0426108406f420581be01b40358a19100e08143a087d0900f099403689e48fa33a049d096e484cb08141328e811f465b923dcc6a509f71744a214205840a202c3dc820509f6037a3dcc20502ae06e2102c07100d61ee406f820500d601b43b585af03151ee689b809c8ed7037c036806b04420612132d21501bd08160bf842083ff01c40358265040a01840ff87d10ed61ee428d89ed0baa44dc2d7809c8ed707fc3b582051d791f4614587d1100e1c044354807840a018413281ff100e146c2e589ec900f037c3e88367051601bc0358019004a201c73e828f04d239c2403c28b00de0064012829d052e09a483647d1840a0184132828b01c60344037854114f6148c3e882970cfa42d23e8c26514f60814030852305160344071854100d619f475f47b9900e01bc0359097052e3a4a0ffc28b00de01ac3dc94bd03fe261c33e47b9851601bc0358019004a1ee4a218e4112c60ab23dcc28b00de01ac3e882ad1c8223e2102c20501bd099606f87b9040b08843a0806b00da0614102828b023a5cbc4bf95bb0c120a2c038806b0cf60a92102c0df2baa1e142e9876f0842099435582048f73268406f806f00da01ac2d787b9031a247c14f82971e96105c84c49a19016264e18f81b8930f006401287d10bee09a24bfc0df00320094a21842112c70c04134491f80d601bc73f80df238a0a4c74a84171e9523eeb9395ee84cb0a2c07080d100de01ac00c802506ee099437e82ac91f31e143b747d180320094135478580de01b46fc42058f0a0a2c07180e100e201bc03586a706021b6c15697290ced07fe3e882971d3102ee10280bb03fd201e037806b053e201a46ac47520ad21ae06f806f00d6006401294bd2b720ab23ccc4490c321e62420c5ad0e81202e2d4874181be01b4035822103191ba62e49452873b1adc37442258cee3a5a0efc0ad03bd037e06f839d044a5a743a08a2b28a204d42c891e914261ede39b8da28e83514409a91ad2e5e16448f48741144229c45004741a2fa232c4448863048a520450e891d13f508961ce80df044a5a74a2881352b6e1d04036806f076e0fccb97807100d606348f481f5101628ac5358a1308c2151c2ca8eaf21523fc43db855e90171b043dcc5a30b3a27c2360d5b7098f1d04906439d898e0e74035806d01be26840c681f5044a23e403783b707e601c44c3859d2d3a364c4c995df22fa3abc7f8921d11d2235436186c10bca20cc3dc8414873b01ac263806d01be08941e2818d03ea062c09a83c3129601bc1db83f302ca009c01180192d3a06e46c982152c1629ac0ae8a39073a1ddc9a585db14f6024c22b439d888201bc03588ed11ea22244058833082a0cec15b8245073a279c52e47b790c221ac8af88330eee10542f28e7a898f01b403780df076e0fcc3c28165044a0094b4e8d9307160ef43a084c70f6e0f145358a2b0b52284c42088fb10c2457c3bb934b299a176c53d86b10d7a29dc2e386a3281216fca49869a91f7151ca0d47b78b2226844c9898722fa487446585a90d621af443189830f6e4aec146897e908301b40358135027a061410a891e844b037c4ea89b70b3a01b403783b707e608944e7969d2b5e364c4e540df81c2037c037806d076e05943c290d10811201e1498e7c8fa301ac74c828f0f7f0a4c73447a38cfa1e863c386788f275134030466181c6034496945f78d56510a22ac5cf0c19089622a82250ea6272a112c7270bee1d5433084c701be0344036806b28be089447d818c8cc326dc2fb871b00de01b42ce83b707e6487435e89cd0cb3171c8df45f793aa1d444ea95371fb117ce1468729286d15a639a94948233221c44892750ffa204408c44fb863e01ac47381b889f31d1c90644eb86d613aa27ad093052e) (q (ReplayFast.packedGroup 6 0x33066e28c61a862479251bd15d24191c463a9838305060ee41f989db023a181c18f82450e221d5451b8d1493b70e0c3a9828307720ef40f789db235a0e9c9618ab982e60ada4edc75305060e0c1dc89db1463036c66049db84b20e0c3a9828307720ef40f78b3115321cfc5a089191396276c21b8ab9146219aa51bca3723c91c463998847241a1c443a38c61178e4d6468c4dcf82ae5aecb0d4dcda1a64cc485c43898712373a13fc27f1b9916260a885d70385117e22f85889b9f260c01780e282230444a284dcd859e090a6dacdb50aa1372e110818e923b2b6c48e8ae29b932dbc2cd8b649b8b33f42cb8d1a9b83063c091818c9b6b0b3c6da4dbd8a061b6a11dc0a7047506860d08db90b821cb47a24db98342170a5a4c01f04ae5cca115c6ab0456231a546ca8d162202545a4495392a63bcc6e5900483d70f8c0f58db794460e8a6dac27f2b5536ce1c291ad27fa0fa26d8c22b061136be2ed89f09b5b3544a2e4dab8d5a4e826d4c5c71225369e184830b0e4257dc1664da58b3a168c672495b888a335a331c9cb0cc50ffe1ff895b043a24d26d1c41b083a082c47c4d9f820607226cec0a509c1366e4bf81c89b331cac2bf4d918aaa16f26c7c5511afd1836308817f0c1936363b68221242a23ee20e860f11f618526c5c17302c9361607280d306ed360e1e38c3c95972b2cb8a4d81a9463d7a6bfc9112c3535f62e7850f2c9535de10681849aeb14e429893849ae716842cb8cc49ae305bc20383b698cf100c63342098806082256cc13d183920964128ad884570b341854113ae6a08ac08990768a6f14dc29780ea995f0f1460a41b9837232ba6b7c5470bba4ab4a319473026a38226b6cc9d0f9135a61e28c209acf103c2fd4d658066008413441958e8653ea061c1950185141e43985071aa1358e0b883b69ac330a41e38b689abf2d7c1e38c1e8483090434e4d5d83120634026918083b316a411081d89ab306146c585769aaf1ba480b88729aab0e0c08e8f6b07710826104841c9aa315342e48913024a170a6a7c5510e5d328e2a28b36993b034ca00405780ae072264cc73d0a9a1cba638d45511d931a60bc83bc98cf05bc1db4c51880a101c0754c498baa310c2b98571089e2442621c5d50a9e154448884510af1208e31487290c4e24442b9409f8b96576c2de809f0aa9136e184882306150d5e26d835709c130ee3b686090e0530d63548c68984747742b9415982a2056258ac54d16291f7e10a87de978b561c64d4baf843e012a5d6c36b08312e46200828708d210625a0c75305062cc439f8a99063911a63a9832b065a11a2598c38f2e052ca61438376963b17a42de88cd2c8612842528c98826706740994b158e7a2a4c99b4aedadb250549a64acfa0e2307a562c245026a16c2561c5dd28e5251e2a3813d128e157a54cc261223529ee1c191ff11be0e8253bcca7078a30ca51bc221146d075e2ed81d694d7088c1b5842094bb1ad413a49618d52258252ac5330f5529362538698948f176c37d47e38586130a3e2c35f2429188635a86208437086ca8987e30f892906229843e94571744ac54a278da21b4c07545058da2566c28293c6904701541354821a9b60b82344c7352a0112c630d8821104622143fc88a30c6e5914258868894430b0c05f4a1d86d60d6407547e98fd21cba50cc1e7006912ce1a9836101d512b60b186a0804f009c75a84ad096638e2509c441029528061bd830693f705442eb82150b52072430a92e902951ebe3d788b882b3056405e49f1898a0ba211cc729047127b6394872d15d9279e0f5919a816b041c05a40198032310a4f2c0191721276e00c8d4e93b3006461d455580321552323c0190c8d275600c8b40939f0064598483d803220f24cdc0191335244600c89108f7b00643de41138032044a34bc0190d2d1f8e00c87e28c83006432049cd8032319a212c0190849272e00c8c70863b006418e4229803208a24dbc01924e1269e00c8a26801b0064006404b8032012a05ec0190179268600c96aa9333006497d499380325c6a4c7c01913b5261e00c8ace9307006454c497f80324eda4b1c01920e9256e00c9372871300641c4415b8032056a4a5c0192d2d24d600c89989233006448c4931803255da163c019058d24b600c91d2923f00648cf48fb80324dc247cc01923a9237e00c88de81d700640754035803200d22a8c0190aa121ae0b19408900b11344024841858a0cba405d3a70b81201e00c9643001a4a4a3ffd1f7082651a23e8c6ad267d1e4e39f838307691c3e22687ff0e1a1c3c4c786328d7f1afca1147858e7e08f23b5c6252e1900ee383803b047915ae2ec856a81030204a7c4741a3f650ac8ff46c18ff222348ab86350586185c34d46618d5a02b418646218f1629043734081810222422f3c25d06be0e9caa982c08183113c22880c08a931cf48df43e580322bbc0d19437093e1a8c1f284250d3a467c29b809f2bb512be16985490199032600c80c908a229ca1f3c10706f10e4e37291ca85970b2c1f28aee864f143c2f642cb8d4a127c05f869d0c4a4d5a132d43712ba1ca42e5849f017e4c142e042058032155472380348183006422b8aef034603020ffc1630e5d06e61e2820082c700649924111828e038e00c941281c3051c06fc01904b224643158c3a81a3524445940718b96) (ReplayFast.packedGroup 6 0x1992457c3590bde0a2c205873f072a189c63288af08a610b427d85d10cca133c84f8610915f1c9401683d310321e5c40b87d519f63a046de91a3115e39bc0e58e899302080c78743ed88160e54085828b07a620643cb88171006191c12e8261086234542d783ed043a02bc744817d231a5144b6288ea9d1316bc68a828b048d0fb6a7b83ec9d03189c3329567087d3196738866691d73db486988eb21e90fb632385af021610c40c683ed13ef3fcc15f43ed8c8e16bc68a840b072a042c14583d310321e5c21887a7048f3b0c4c08f6c821710c432382470416087408582211a2a16bc76183ed21ea0a7c5ad8b6713ee2de21f6c41703d2500c88190d31b6e40bcb4883ed18ca27dc63642478c8e10c4205839500d2091c74092152a62538c19581fb0d721b5486c90bb1d923a1614b93309d0310842058647086201a468a85af1d860e54a7190b9052e373417b92b0848f191c2188e81242a106468a85af1d5a3b0c87a8135053e2d6c1238b789d0310c432384689cef09a41bb803301ae528c8f34cfb854a468c32d8cfb1cdd11a639f91ff03c20e0c2348753028e4d7471a95311cee063471c83af00c239b43324e7787061cfc0f0875326ba47fc0a38175077a0a1498a8e6d060257941524e359a2a16bc88e8ec308fe451c71a864d89fe2b32218c11d0c8e39dc33a825d05660984158828b08160e5490a83d31a2a16bc40b881910061e5c7408421043a02bc3268459005a10c45a0464d9d0a193404e4e818c8e39dc15892150cea098439f853b1b021084ab680dd09fe13f41c48627090e1c9421f84cd273539f61d3804d02fa39e67e6807c9cef191c33e46518ca239c621c91ab076939b61c1873f0f2610e48d54e4d8ca210e227ac4f51cdd191e74489dd0c8e570267dc2a5234613d47508e9889eb0a5c27a90bb0d0242ba4eec0691d2521de14f829d052e41a2305ce4d0c1610823a0ce6d1ce211c473546eb8dd639f2323c11d1d4a1d3c3b08647120247fa323ce81082e3ab40a981471d4a3a2432380cf01ae0d944e5931504d200cca5188768dd739dc2388e788c8f3a041958e8906ee098c12d84171d5a3a943a7876102ea0e7c09a87a7048a0ef4201864b06765c843a787610b221cfc9ae86470e5e15147578cfb25da137475a86eb0a3a148c4ee46eb8e8222cc3754eb5941e091c52c4eaf8e7e03744ec46eb8d6a1baa3a0c88910c653e42af8cfd0e8233ba756c3a307560612740cea50e9e3a043b044d788a6562c26b93d89d4b3a2433c4ea3852e0096012847f08f24282012c025214d3a3e794847f1e493a368fd83830ea231a2743ce871d8a1a0475b4e199d1a11c47474e09ac664d9cb908a991c3214ec67d876101ba13f439287230712382421f420381ee080a750c79710320f4a02ec05b00ba0e9a744ce892b813a664c08f6708fe3d4274bc2b31d2715d40c083a69d1338648fd4e859cd23d0c4c080771d0700fc7a74e199c323a0653684209cf7260472384791ecd39be75c8e890d023b22734cebb1d2a3bec76248bb8a4622ea730ce352b69393608a93a49c93454486b86812281391e89d91250d02432a720c6b50c911b8e8a790f50dc6451a71fc72b087d224e4498860848f1124123957e9c73427c6de86129c6f0b145e14e298a363382704c4cf099a4cfa3a0c8bb0dda22cc444886329f21d047044cfb959a55b421048bb91761bb23f7ccf319d22d5c6808cfb0bba1fba711c31f0fd63422710c5951a4d3446710859f0b2a3442710d08319e5386e0be94f69c330ac408e4d2d916234446798d330f3234b270bcd371a4a518c6834e158a4646ca709c449285e50ea458c5230dda22cc458915f254e33a4ab98d189c231cdc461888d0892383e319871308b9227e44f8c889977331c2cb8cba913f165c64a46839112227cabe93e50d051f760a887dc9c1b52944e589a09c171d143a38c969c1317746724e078e8e380e2cd920c9c0310343734dff8c661c4c2b14dfd826a379a6fcc5970d7d37de0468089061936de9d78db69beb08440504df38b4616746074c558b3a31526f6c59d19d537a62d2859d1a1d379e22086e89bcb033c06d83789bc716746f0c7592922232a6eec61b09a1376e2178b368fbb08542e981c9014e52343ee85a92b02052a439c54d2d5e21ca2fbc5c70bed19868d69403048a54d2035c1df00d619826ecc30d2ca60c3a62ec6b518b92e0e45c896300e525b64b692c904962e0a3d7c7af03bd37566809635197d0436291810c9ba7148c6664dd18aa20b3cad54111870a0442234c32908d1160e39c85828fbf16a43ef470f8b421c3a3f7c7490fdd2a161b38dd080c318a4030406f8a6601ba481c32b15091a463b686908823172c48140878e66021a1f0c3e10821233e2a788ce863b1cfc18e43ed87e60fb24c3ca75130d228622288a08ee31cf43b843bf8b960efa6e8c2b11ed50326a8680c882d715340b54ab78b3a2ada56bc1272d35008e3a68022904b20942d0859b15ad330639289ec8e2350843884c4f8d5a0294a8f4507861e0c341a982e28953354425480e71446141a4edc35305711c46388866f13b646848ff4a378892111c62740a98152017a1d2c73f06e60e949ae4711872a0a2c388875307060a0c1de89db081604748ff8607063e5b140ba8a37242a0ac46e6811d048a330251bc743146d)))) (q (q (ReplayFast.packedGroup 6 0x10741f985c71a2a020c0788e87004e1d7c65f40839cfe429423f90b080cf468c042840b077a0edc3a9841708da063427385af0bde03bc078806717960c6c07f83231c9e396473280f5010503fe5e58e2f1c5a38ac71d80ff010503c614b9331079620643cb89811e5a11fc79940ef81de397c7198e511cb603c455f40ef839a3a3c077903908fe40f2077c0ef0072080c3ea87d924d6217c1f6925703563f2c7e88fd5106a3f3a1f6d013202a4044295434f80b2017407c834f0cf50c8e078924686370c6c1918e8a869f1c041b38753076a1f9404e40f9823a03e48fd42e185c20a4c14b8e9485c339fc14f90988217042c73f42958e461c9429b93471481012e355951b06ce24c4025830b1b6209dc50440f980ba19b43ad82e10fc901de07c8295069e4b4403b43a38b661cba170c05d06ce546ca07825b04c61aac83b821d02fe260c1d1872d0e560f84569822b09ae0c2c26984cb141203dea62843e80bb017407b9215231a047207bc05d07da03dc20583951a2216bc23480690516131c1d091ad074e0e1c0be85e705c210841548dcc898f03dc02e83ed08d213ec0438d451a4e3424a32943a80d301a473e446980ba11a415982b52aa911a602e8e7d00d201721f6c9dd1d2e292202ec05d2e4254c41108ead026a03dc32385ac80bb03dc02e80871a221e244628d271a1221d469c43d384ba2a64145840b072a47fc1e588190f2e091c05792210f4e27dc19b405d80ba5702012c0250dd5017608e83ed048a03dc3a7846900ba0a2c205839501ee0fb41e988190f2e205c40182b1242a344412e8261048a38243b0878709d6106c39386d5015e0fcc1d18e69026a260470b8e151ec911a602e82b1242a0a9c2d781e19d1a108202ec05d08d2131c0f0811c8b5b1e246938d090a8e388a263d2152a6208841958377019e171c47d41e181ee131c02e91ff026a16b407b87a100ba34442348753070607842058395262a35541de81e983d23b0a3d0c67d098f0174263475fa21e333ca318cc888d30474234805d098e03dc33e80c7031e04d42d68a2b08a6180c323d1e51c4234222d6c6d50cfa34448a786b90e861d6446588630c0611042b287ef1a0d11a602e84c704c6096c02e867d018e063c1cf8dc10e7e1d4c73683732e0e34542349214898f1e843b2405d80ba04721dad5a908b101761da805d08a6116401988d904d10ed639f86470b5a1d542d792152a6208841958ead073e131c1bb80d7022a0a9423687530769131e2d687550b5e54c41108ead028e01641cf92150c8e164439f825b0602579439f82a5098e39c22d6c24501ee16b43a7cd271a12384c6a245ad8c8e03dc2d695430ebe1c9c1d1813502fe240421083f3067634b470b46478c8e19f433c874f0fcb47fc1c18f6b02ea0ef2323c67d0cf216b43a7826304b603dc8ff8383026a05d40bf8901077a0fcc3258e1708420cec1c180f70e9e1cfc4588a3f13b1180e88e8ec32e0e11fc9b39146865311fc8bf91468217429423a90a881ef03dc0858329023a13ee3aa918d001e485468a85af217243d4149806904ba003c205839523fe37340b991b9076d133e15980688217042c08e432987da03da17bc3cb2662204c72993291cb907a68dc83af0c8d042e07b875508160e541f6810b043a088468a85af018e0a2c130825d015e091c9978796818f08842d78d151d8607a487a829f018e102c1ca81e11ed6581c6e640c7a1ea0b9407c829f08160e548ff83cb02e2205c40d8ffd100649e4063834683d308842d78d151d860874105840b082e07a4a01910321a636dc81782f706ee0ca485c82970fc90bde2d7873f04c60c0471a876f08b2114c26681fb885a225a085c0f707da0914399839505ee042c0c689f703f6555c6d241fb8516102c151835903f63732085c2f704ba098407b871105160fb43aa840b072a16bc90a95310f4e46e4085845326da52d427d85d1099e184484f8e6f079620643cb8e7a82171d542d7921506b229ac388828b021510c6af2815b0d5d074e7378b2d08ea391a085c7550b5e54c4756817507da102c1ca84030daa042c15283cb2346206473787971d31042e1e588190f2e205c3ea85ef0c0626dc72481d302150bde21882f7242a54c419588af06ee0454632c5c7256922be90a83010d03171ca2142f78862063c02c80f707da1d5420583951a2a3b0c17b9607262a191e8698e8521710bde07b83ed0eaa3454761818f031a102c1ca825b05ee106487a829f1fe60fec20082e31b990bde07b83ed0eaa345402c839f0e7e0bdc8698e3508b24d749b6842d227e1d4c34088972776453a218c0f707da1d542d792152a620cac7568059028e10c41348377262a00cc08a8e7708b213d623582a488631d542d792150e7e096c51583012bca4854a98832b03f60fb421894e308a61b5415291a309ea0da4596443188a61d4c73682a487db1d5433a87110cf903de07b811c82173a2473740f78862191c205873f02160a2c130825904ba0fb453592152a6208840578359231a0a8c75691b9073e051c07b818d12720ecc71c93b9115e1ae48338f6f1d924d6c81848af99f6189c63240f788160884a988ead0bde0e5414583d3102e1f54218864702ea22bc35c86d520ce400476480f725cd22be11095311d5a051c90a8a6b015e10c467d8431115d33ee8d584672762) (q (ReplayFast.packedGroup 6 0x3df401a431b9a66168468042958eda0a5217bd07f142e29142c98a2c85c3129c6d4429791d6334c4014295962e4d5c10242918e9220c213bc62b01ea46ac36e425d893a4e0a12ad6b50b7d07a62268d0a829f07a40a742318a4617fa101c95b19f907ee2238449175507ae2238449197107a60fd845883c703a406b837681e303c44a241e19cc25c1a077c1e101de11d423f90fe83c343f474d847921f5073623f847921c106ae284933a829f0d2c0a7848108fa3afa0a7ceab0906445a03bc0770a36148c5a5407796de14745a14027829e01dc01383a7231a49620a7c14f004d044e22493be8217175c2ec845280ef009c109814f00ed03fe363876a81f34474b8383291d8503c6062829112a503be74e84711d3d009e18f8026818f1a34335406780ce503a026cea30e81009e08e804d004d01a6047849d07110176353963e804f047402e80270e7e01a435191bf28520db4a9984eb01f2031c8ff944f2d321c2cae0817f298a133407840c7a8520db480e825d04b22a6415391ff028e0e7c0b886a307f60ef48e7872301ea45b447289d480d3017403480c7242a57042d7810a818f01a402e80c701de03fc110810b9a2a0f4a07fc05d01de37040c6835906d6097412c8a99004e10740f78939239e03fc3dc8c650a7e140c4db80dd095903fe02e80ef031e0e7c39f818d083a0ecc1b982591532370473680c700d203c668a970681df017406380270b5e4a8c3dc953100ee114c1cf817506b20a8c1b5825d04b22a6449c8c67077a059456491cf0e462cd41c480eb094610fca6286a0818f5704034c05d054e0ac40348675084247fc1cf8171159101a602e82b1054e078202ec069023a017407791ff028e054c01386a301e208741058067018e08a4015826881e3017407791ff028e054c01386a3281e108420e80c70d921be4363846d021603c407f410b811a0ffca6040ffa6a218b413440f1a6da0a92077c02700ba0474078873f237e03bc10e822123fe01640a380ff0cf603e635186c701f2229207fc6a306ce1bdc06340f18d4603c41d083a7235a15d4395838702fe1084a0786f7258e1a6a078d7210e7e46fc35180ef043a082c8ff817f0ec21c8caa782290d361a643b480f081f3020c38340f18106530438340ef8d46108403b940f0dee01640a380c7ac0e03d202ec05d0239002e005869a80bb01740138769291d021619982da80bb017404295c1018d017621080ef010a570401394c1031e01646e0805d262a0ed4134802b006618b407880f92d8e002c07a40f98d4a363429d8d1506950176a6080590d4e096c1aa836500ba03d48c3800b0c5646aa02ec0590d4e03d41cf873f00ba1b4432b8255112d03be04295c10b5e01dc0a38059242a530401387b90e7e114c07780f904d2182c01984f481f3114c2d786a72bca03d4a6282a481eb1a6c34e808f02c503be03b8059242a530431280ef262a09a401980f18ea6365a077c39f0e7e1a9caae805d2bca195c15240858e7e463c53684210f4619f4a6080270e7e1d6c03b8679073e189439787e500bb18943538f7511be10ec34f404b80b61162013c05d004e012c026ce1b23fd009e08e805d004e47fc0a38059073e0134a99901d28520db412c817f057e1d9468a83b11cda0e94b8340779d5a1072026c02700ba0164026817100ce01dc20d94e5076d01de02e8027009a05fc3b2822100b20e5403391b9082e34542059315297a3732033d51b022501361cf814700b2009c02e840b0e7e503c210841d23720dc41ae804d0eca06340f1806700ee345404293bb2d66143c30940858eca34540779367010903be39892b4810b191c4db8e4708f639ba03bc39503d1019e1d983af00ce1be407a889680cf19940308e70809b017421080772e4205d402686f300cd013639f805d084201dc013940f010a03bc02c8c3b0c224d4c02640ef80ba009ca07842100ee52c41cf80590e7e021407780f101eb335432d843881e30174210940f00ee009c02c873f010a0132077c6651876184428582690066119a042c6ff2bc901de03b85ae8107130429e4077804e5702026c3b50549009e02e8027099e012e1d3804d02fa50a473c4027a3fe047402e8027203a012c1fd81ea80970174013942902e20e7c54c84eb04ba02bc80e91b9054e19cca9985af1a2a19bc1b683952376012c03b94c5013a1164208845280ef0a2c2058ca90d52114c04180f105ed012e205873f268a03bc2668452804f04748ff80f9004e48542d78d1500ba106c210821d0416102c39f839500b20214170804b244246e41da80f503d6261c1fe8077013a468c26e83691d4e03c485240778dc21bd44c784ff0a5e042c03b8e87151a38f207ac05900ba03e401392150b5e345439f841b08420874042804b076a46e49108171073e0b8420580ef013a468c26e83692042431c7f6932d214903be17086e10e7e0e5407793671c9a45fa077c10b05ee01de872831500ee00e4741404b873e051c02c8421043a082c20d92150e7e546c12d86ab0096237c33d80e90d9a25e4313865114120a54335408584620cd4b5b83fb05c6193c1348a090d560c2c13b822a804f47fc02e836700b20ed454287010dee1bf407c834f004e510a033c18d0d0216ba013c7a7234613741cf813500ba0d9c1ae93fd0dc2102c1ca8c67291e36dc033817502e2) (ReplayFast.packedGroup 6 0x10ec6d485530aaa170c8d580db14f20a9c36f8b2c8877021c1f68d150876116a096d1ff028e0044a10831f1532009c08e824504b211e435181270d621b2ca5f812d145a29bc530860d8e96182e230852e8c1305cc1db45c38aaa28c478643ff8ade0ffc66c8afb17b634746a082c5012a118479745bf8856349a278d4c309971d441c183bd02ea47ea23cc08723ea230c26588ed111a1f6ca4084788983348c6828cdd1b1234d2248cd1d19fe51f469841e983d2338223bc8c5118621a444686370e2618642b18d0488b7336457d8bdb16020b161628d44884b348c68285931a69000e4b5895f00050ffe8d383fe884732d4656865b196100c65f18a9f17b50046a108031002219bc38887530506290a1eac5c30b790f2e1db81732ccd045e8dd85c70c1a4d4c2dc85e9087e0c844e687230e122e6c159811718a10dbe3a187551a2a48321a7c01b07a90c6e153811c85af174416b860b05b70dbc34542d7815e041c3454011863e004408e824507961e220a7c3bd02e60af204fc6a30b92049c10284a71b721b242f64011863e0044904811d04c2096401886a30cfe1d5414b8a7502221e14034862b15020b5c364814f1ae214dc07585ed013d053e21184ab05160a9c00794c51a2a16bc89f913309e212444268795048e01d40a7429784c20964013829723fe051c034831b069e28c403142a384521a6a14bd20904c20964013828b072a0a8c153868f12c247fc0a3806906360d3c0448a3105ee0d34b7d817520920a5a008c31f023a098412c803123fe051c0088a750222058c26086a3024d00460138031084a047412c826108b616fc23b86cb05b61ac48ff81470e861ccc48480650dea00443048173076e0fcca7d45bf804e47fc0a3811d0e86098412280310d461ccc07a82c3241a36942df9658884b47fc08e826104b21a44212814714ea058c08884c1a98a114c2aa84c0880f101c837442580621a8c2124691823a003c15382a323fe051c130825900621a8c22d868f01ea11dc304c6a30e7e46fc38586910c12078223bd2db0ade11da348c6a30e1604b406c96d11ff519860bc83b688b7470422d89a708ed16fe46d8387235249d438a9683146d165e222844915a1109615182a70e090f5601684592e150c6e0b1827b006906d6b2896ef0b7d06c6349916c825b00d42538424824f03d40468163149a00d2018c31f0062009c38882830ea61cfc312812d07060ee456481ef153228c406f83830772009c1d391ad25861be2018c03107060f548d6825905ba2a64904945114ea15548dd8191026a09140888789004e049c2e381b1093616f46d291e507f2176c3bc94f883631d0c399831b113e371465d91f511c21d9c47688650f9e24740d881b5081e02545018bd886371ccc17041278e8646b4122917322ba049c18d849b0b960fcc2de91ef1b650f56013878900620f5408e824518c10fe62d18dec87ab1ccc44f8dc523ea22cc47686f30dba165c68b43cb98c23692018c03114ea044431591ad04b209842aa84a707961a94a1b86eb15010f2e0188a75235a0984a28814704b2009c3c482452412044409385c7040a176c2aa84a71b76064409a83d50e660a2c1ca8661113e524447683cb102620a450688dd0ece0e1c19283f90f9e18640e881b1158d19868d68245024e29d4a2881470b8e08142ed873323ea1d9c47687fd11ba0fcc2068661176d049e399917324c620948ae8127068615f43428d73197900c654c87890eaa047412c91ff028e00c4045808d011e036c06e8b350d224dbc07a4031953248240188d148dff1d5468a46f995720ef2379d67d0d6e4ddc5cb46f1917e19aa375c50f0ca51b762849377172a59f45de469d8a261a0a349c7292e111a362628dac8d1756645f5468199662bfc4cb8d388ce715bc9a982e88cdb398c8ed847f11a919962e78a3918464be216ec0e505ba0f7232dccb30fea2ea20cec19d02c5195e2ed86b10be5194622694948c7f18a413f4611853603aa2b9c5730e4a3c9a305c53323324db43e445ffa98a4d9c38145e7a6da467213bc62d04ed12fe25f84c4858b31b41628bda8b875b446b645adacca138a13bc16304ee023407a45a180f20ada2bac439235650ca29ec19f0b9a154c25385c28a5f186431f94790c6914ae6848e3718bd142683e90c489f71c94391843e89af1cb471f44d39186265422e888d2add133e315827b84f60972266c0d501ae1b7213bc6d502c61a4c34580db04ed132e8fa91a911da11e223ec1032dbd11de315834e813b0cb41bc4065813a0acc03242d785ae0972239c59519fd01960328473222e11dc885447388fa11cc89644c7822a0de2260c4a7087d12b68d48d468947060415244818cea1ae436a912087fb22f418443ed87da0ff467f443b91c2597421d447998da351c656967d1a8111d639a82e191c250c48d4888508923752018c3890aaa00c4170446987da46a221dcd0919be50f4693432386461044014898287ff5204a5b8d48810b1a949c180850d310ff6222844919b10fb6223844919850f4e46785c9066a244c25086f0876b1a8c07a43b39a6a177469143a5898a35421cfc619070f1cd494b43738cde402445286c72d850d3e35188790d310cd601885c9094e244a069c0e501a60de2199d055239a0afa194cd390bba349a18dcafd245a0c6a191c4110b96))) (q (ReplayFast.packedGroup 6 0x403a1ecc617041f1a9c25a41bd888e2e12087c22112721314087811d0dba0f1c0de8b5f0fc22d4a0dec10f023a083c36e83c7044224e43aa87330cfa114c0de836921162a7c3c488db11c210741cb86470a72457c93a888507e60f6435387e30d15083e08786f50a020f1c1078b5f15162d4c09e8a70841f043c37a8501078e083c0dec3690e8625a40de46f5844224e4262c5a9098a0f2a280c11d0db90e966d2878883af1ac4485410faa66043c11087330e8654c41f9920d0b220fe490a928d0676075ca34410f844224e40ec875d0b52140408783a511cd1bce6f995508aff11242bf46dd9be61e22111c61915cd083ea8d88c71152503c83b820f04460fec20080eb016214c400f8a0904525af2087c10f0a7d1a7e14783688d370e044a3463f84ae18fa2dac62d0b690cd62a683348c571724439427f8c5209fa1f4c62907d10976315825c80db153c03644d18e9635ba243c4870cf912c639a84d0872342146cd422b86ce08aa13fc39104fd0f9612784b08597544c403426587ca0b2c132469392ca302221ac74b0869004e33e80128d2316445094611aa26174c58e86108d170f1c1b486328cb72d8c5388b56844b539c11245f58d4e0b4ca0483dd144e002a2e1cc07089a30522d3c341150d15fe2d192bc8a73168c62a4503aa1a15344d044fb81ae528c4f644f1ab1e3052265c9631b21130600d897f2e21015e0a68056896b551c25a86b11ca912f659d83c717f1108e211840d1405129e8ac83c50639035606a83c9244503564be83c71255014e02980d489232444374448184fa16d223ecfaf040111e63a387451ad2382a23bd26307922b2a22dd22b257a5a9a21dc7291b3110e67dc839b212110be6d6945d122e10bc25444238d6a20720b5c54d0b9205aa203c5a516d90ffe2a685c9064632621fec5d71f210fa61c687f085bf1d4c8e682df22ea208407489ec87ab17b4b68850f0e0d0f2e2d48dac8747060423e439587f65af21c4cfa5056d0e169dc857e86fb0adc7f98184832b1ccc0ca416b82d609521adc38b07462ad21a2c59d169d0cce28e84bc86474b9412a431d8b4a57d218dc49f051a172c06686530a1e039c40542e786b6260216ed659078a37ca16bc49f051a194c26685030f9103561fe82e701aa0b8a14bc16f284d03fe35180fe83bb07744244127824e2b0214ac1790df509ee1de817523fd09de3a38d7a84c3155418e42598bea51a210fc08d0112033c06d8a00824f0d1465a8345024d07360a38153006904965bb8125169506f65878b07161237e458540979d86025c7b6412786822ea2092cb5916ca20145bd41239a4e34e42c98d0882231544b0d4011804e00440888a75070a0a0c56491ff023a048c12c82610b860c7208bccf7089a3342088c011004e1cfc1c1875305062b24ad8816f146210245a080e9067227b2071c0af082619b205bc5a723f5004600891ff2b820c6c2658010815f5ac40e68e1880d3056c8ce4011816e1cfc008952f024e508400880b70d521e1408e826104b247fc1c28a7500d246ec16e85cb0aaa0494071849b07a901a60938011016e1e1408e826104b229d40888a810d92101c2aa85ed286d0046093838528be00440939421023a09148ff8135070a009c03491bb032247a40578117084502be093811d04b247fca10838500d202dc53a82610aaa0b7400886b90daa0e5446680af080a31440ad821f037a05d43d541bd843e01ec076828b0cea419c8008ec9079e073c40d9278815f049c8ff9421023a01a412c8db328060a041db81730cea0cca034c127284204741308a75016e1a9408880690c562a0432984cd0a0602bcaed4117810e23144708869110a124408b8997290234d2093d209024d04a62ec855509364f6c59b8129037a5b44a934127863e049ca1080b704ee047412c826106461aa416b4277863e049ca1080b7052e0472093c11d048a004413b86b90daa009ca1086751c4a1ae421188e1110a049cb058f0084ef02dc352942123fe051c0a98277166a09ec1c4420595ae2f0c7088bda824f31bca408c6c822f2b7c574947d15e502de90480b681c359449c781c481bf14746e940b7816e514409a91ad070a5c64008802701be46ec0c883ff01c2045c62d80870d0247d446288db11da21a444e8fc70982124208bc3ff01c202dc8d683852e32037c8dd945114ea068c48c8135048a004439f81170ea24e5c21c845b0a76019208bc0870d7247d421d960b11da0df2070c0b7235a0e14b8c80df23760984a2883ff14ea068c48c840704b215543e5873f0b8e03842298117268a14e429880eb18a20a041e540e18022037c1ff972108a60fb424040df816e46b4130825928a20e1453a873f07fe03843518111028e129c06f81270d92114c23684fa81c302dc8d6826114ea51441c2873f040a1d440704205840a0ffc05b9451026a46b41308259048a0e14b8c8a75002204440a38295058610ea14ac4a70c560fa414a869e840b0ffc05b91ad04c229d412c838528a21cfc2e38111028e129c06f820508a64d4c27d445b8a7606040ba83bd054e0a9221dc0870876230c46287db111a21a4a4084908877021c23b8cd915f62c045ed43ffa3d202de05b875123fe13c408e412d8e961d2468b40b7802250840138a99016e0c7c22983ed010e47fc0a3812d023a091412c96c507fe) (q (ReplayFast.packedGroup 6 0x1d4c598835f1cae1f1439e83370eda1a9c20d84eb08420fcc2008465005a037454184670db6121c660872b18d215c2232c33304be272c4cd80eb08ca1c8437843378f8a0cdc1998245108e1c8619982450e3750c44c643378e7a1d4c199825f04ae0d7c72b8f751216266c2a886b1144e529410e8bad07560fcc19b859124391b4e1af8e5720821aac80e951b09d636c420080eb2d7a23943918b3102c5032600880c909670b74aa843058d5a242c36986d102b603ac25980a517f50b6e0088333048a1e8a14acd812ace13720c6cd7102de0edc9c7818c83130a0c3a98b31002201ec03c8a2702ba0622073c5d10d5612bc16d80e7052a1c6caa54295860a0e2c4f483bd123e0a5404943058a660d8c35583050f1e0adc1db817b02ee2952073c0e501ce1b7a182cb310ba214cc3558011056654444cd87bb0f1e0ee4390830527aa46723ddc16f1aed06260b7818903ca0eda3dcc08d003600b4044808f27b254723d1c2dd108d032600880c90ea619bc14184550d5a1c0c2d4806d04fe023404780d901b60374631936f0812119c031866a84ff16a403685d505061d4c598873d1046266c3d187b10f720e2c13f8c430e5d1ee6204938f02de1eaa3d8c0e9067250423d5c2831592063403c894a8f470a0c7c68f0d071a35fa37ac73d0a9a104442989111431115614180110b86173c2d486f501b2036c6318a830812115237ac33304be095c122849d8aa253ac2b840c98eaa19d435586f50f463e04299876b0b521eac6be8baf01921b7cab182811ac502ae055815508a2017a07bc44f1502127407b438f8aa2135c1c7816d02925c1456a44d78aa21cf401a81ff089e2a0424e94c509ad1e8e00887a1894e11e490642fd8baa0974227849d05fa138a37ac7550cea004419982450b861c7437a83c50eb91bd619982450dea211a38ec5cf0a911bd637a859d18ed170e25384e583520cca231cc8b12b2321216cc5d12e122334075419580220ccc1228195070e46a430c85c3089a563a0d8c08d14c5066e39287230ae2090c22091d880b7215c10a96d71f021a942ec963903360c9c02d87210e3a0b6405184e4833b03f439e86a50bb206c424f854d2bd2118c0ce825489831764045802d01b60374260970a89cb3d141144007944e001a02dc6a50bb24674272805b27811e56352919d0d324e0c05189e48727127c35283928a7b14f426746eb846609b2260c4c108b1091e3758698834306040c1948c81fb068439480fc81f3225c07c92e9048d1a7635a8a031c821a744764787a7da47ca0cdc19b028a070a384c46722fe142cb2145e182a20ff426c854d2bd512561af9258801b5c3c006956700e50b6654094ab05b200d21a3c1e3230d0c9e0a694fe8097012c513431995960f1c917404b814656940258a728343127cb2b40fd8bb2127c146895d03420c9a02dc05b093a1162004c0332c810006b268f79150e4fe452e82750bc203f418c8347244e2004000800910963c6c24a93f0834716a43c341098e125512064c73d0ba246fa060c54d2a1a217439e86a5286e2bbc7b080c10346464408480c885270a4ca3d47879b5a59ac0ec4657a43a195c47447798e6a093c8b745838c32160a3b5c5332cc230d201dc5330d4a1b1c01d44af9f0212ba060c54d0182472a257c6ad0b96127c038871f0e3a16f49ed828d03da1b2c11485371b3909965d9843e819b127c06684af0e5209923b4c387235218642268b5482330464a7c475fa6822aa23aed43104011d3e33780668e67177450345e38e86111c2d2890c874f3704a8843338bc61ccc008833307920e9c5af813517d21d165388b528e670ccc2f183c50e62307a2f1c05d06661cc464a405380a63762206c7471bf10cce08e8332832b11e44b2828b0bc60f146038c0b0d6e0654206881c8bc71ccc4d889af17de31dc63e8c810d6e25640ca927f2a12207412785e30bca55aa199c3330e8a0f143988c008e8b01741998c770e6316743c447278e220f1463a857f18ed1c465ff857f18011c261cb838686670474199805d0e07129c3c446f997ea381c5f946dd904619bc33382390cc911567868a388667047439988e1110a115402e83332c5e11f222ac05d0e061b7437c805d08aa1c2437a44558f12164439e838b0ea61894141854b0e5e0fcc2a78195251a1ac42ed866b22fe1152384c3c50f4a0ccc610470386665a9a37cc7890b221a3436e46f58f4a0ccc64b46dd80ba1a2e16e878889d301ec07544c98c4a2682262c3f50fc511c61619682866716743dd43079b4211c478241bf8bba1ec2087c59b140d017602e83c7023a043c18e878880bb2ec4087805d0f1216745ae418b8c32221444595cb29010176087805d0f121694264405d8f1216940df835f060e043c3a1818b0f121ccc46d915f06660a0c15b8389277a0fcc02e8a0313190cce2ce8d12860f06fc3aa818b0cea08fe1af84c505820ae420d93bd060e0fec83941bf8f1216943c4810f0dba1ccc4708885021e06fc3c494d909d106fe0c587890b4a00440878733118a216c145840b180608fc5c58c2f012a300c223833283171e242c8868b11524ef41b6940f20ee0adc0df83af03151a2e3c485a50d161e2408786dd8b3a3312345c7890b4a043c3458ba70f4a2f42345c73311862234a6c8789021e004418e4501849e211a262c35f0d4e) (ReplayFast.packedGroup 6 0x19c1998743032e0cec0ef82250eb22344464889922be21b4132861905b60f1c6128461042e059c10084411ab60efa16dcb6516de118495385dd0c860fcc2c782a984e2560a132cd8316f5089618e83c71b91077e3a181df0eb223443c586e70d6e09941e38b61044a2daa132cc21185608962ee88ba83bf1d0c39a8591063a37a435b857d0c321b9c1cb88b3118222242a295c5088218f20cbc03b00ca044405583330d5a0c3c37783090eaa019c1128df70f12539c16183330b2237a4624838d152a101c35e89ea8223065caa840ab80ca0d7c01d80ab1bde0a0c7d283f300f62acc122875300ce395c0c481110e861c6c3ac9171119234948058d368223211c3ab922d131902ae01d80650eaa1d0c0558d151bc102ae03381110d5a175490b874306be01a462485910eb2232c444835f00d231242ea873d03be02ac15c82c10aa205ec0c081830aee0d2422083b107521fa20efc35f00d2312439e824504be18d431c85510c2e1104af5817f2de20524488841907620ea42ba826482230d7c034811104260ff420f81510bae40ec05383f3003251747e989630b2226f417441118e86019c19982450222077c3ac88cb111252041898cda83bf0ccc0cbc245073e37a2088c333048a1d0c1af8735241637a4a3d8afd04e20fcc7d282be80d309f412b82b880cb01a4b5380d500ca00ec08881970afe06e62e887530b5201b40d0c8231b2e0a1462441978b3a1d1c3aa8693081a0c4c91582450fba0cca088c069012f5a9c3a387551c0623da034c7030e4e1c0c03284b300d20a0c01d85a900da09fcb7f80d901b6318c204806280d3115416d406580d20b9cb53861500ca1aac01d85ff0b3a118489985a92456112422d40698c2a019401d836312c201a410a96d72bee114c6e38e051be2104c39040698c2a00ec032836312c20ccc12287a30c2a00ec032836312c20ccc12f82570d561c2c29887050e3a1b7cb5980db2cce0a04304811080cb185403280692d4e1f742bf40698c2a0194a7882150ba6069c01d82e505161f7416e81b90d5a02b4a468327038a05148f988cb11a2222444c878b08c609140ef86d3060e025c0d09613246211644b18b83086601a42968653032e141a04bc215064e0a2ca7885d3034e447404b92310552258c07080688373185403287dd05ba11e42b891f311962224ae285e30d7e13c2032c4790c2a00ec03296a70b3a1d64465886303720b9c2308669069f16a403687ac85cf12f41e283c9164106e6199824509ad019623c861500760b94145806509561ab42e881b90112023c1a7970b09c216a4220851308fa16747b6875905ce3aa223ecae5137106e6032847903720b7490643078c621124278830728b5118e23c8e1d28b652046578462814b14d4052836117f506e60dc846f84be02aa0dcc03b0c2a16a4036846b0ba2363c4a5827d04ae2bc415c82bd0daa0cec0ca844108de167455b94bb037111be23e957d111222ccb1b8bc4832b18f46c5857880cb1854199825704be06542d4849d005a033c06e8a8308de14fc032449d8666091430a85a90b9e1272369c28113b519a6a1d922a89af1d64465888929020c4c2f1438f871e135c1408b30815701e405545e39ec6301a1d0c70f1bed03d60758993134900ee01d80f50bee1f62064cc8d07922d5a01dc0f501921d5401d921506ce19f201dc0f501921d54b538747074248ac3ed87d924761b6401d87830d250e8606480f50e7a173caa587ca8433487c1de40f5843247fc0a3815707060e841228059026a1f6435585e3011a37ac37b943101ea282c5388a248bc708648ff814707060e8412d80590e7e1f6c3a989cb13b1086606487d90fc21aac2f186690fb61b4c1b3940f20ee395c200821d0a6e086407546d3ad4e15fe2bf922a8cd303243ec87e10eaa1b4c1b38f23281e41dc72b8401043a49640758333045619a433d45e381921f643ed8dab0bc60ccc41b81bf8eaa1a4cb5381bf11ed178e3f086ab048a178c1b38f23281e41dc72b8401043a03ac33492591b6119a611996bd0cd223922f1c7550d26178c47b47e1aa3603523edc755019219ea115d40f043a08aa3ecc0c90f971d5433e47bb86321e22186c08b011a0224a0c830c8e1f00ac00d826a8da71d5434988f70e1e48aa275c4eb255e1aac1af83331692097c15386d28f7318ccae287130aba32f2094c12900690ace3c782b3015a12ac14582e50b5e3c0c6c382e71ad50ace15a82b303bd03860728d7102de03841db478f8d5a176490840c98192125406486f10e4f00443ee868a8e4311242238c748de3004430ac4a72aa115c62238726890f0a0cb74873d0ea62cc403c8487071636d47064487add20544a2e817b15920edc0b2894b23fa376c54e43e18bae05440b789e7076d0e262eb81511be90cde6ba861483131a9c7ba8a2712150326064835f0eaa1f1419b86ad090e15c43dc81890de20d7c14186ad056e0c241c483e1250e2b22378c7551a2a06a20c4c5af05061d4c5988e570022242c0c48a27056e087436dd5112ab515c60648337090e0a0c3a98b310c0e1d3c35687c50baa485c37a42fd8d5a242c5138c4f05fa266a243c6ad06be395c3e287550cea4074a8d83f3080214dc65484658d6236ac68a921c866f03243e287550666091419b8d15108d0cde19982a70eaa095c12f86d30cea))))) (q (q (q (ReplayFast.packedGroup 6 0xb74006808504ce0ccc110893903461e246f983c705b5021601d82dd018205dc11085c70f12164430792b50bd217ac50e92eb0802056c4c58333074e372a03ac49f239629cc042801f00e90be650e921482ef07642d482211272245c25f8dac818303043dd800d05ba030413383330f121d5c18e83c702ee2c342cd8b0a82ef093c0bb813505e105ae12782f081831e2437f82dd00760034aa88591122e11040b58607291e0b0c17c8333018237a44c686bd2a9105aea2e81490a9a1724611891702d636b4633827d12c50be654986ea85cf2f745e9939917910b7601d800d05ba0b9c90a821b28720cac2c883f308060be408ac11501d614c41bb42e785ba00ec3c4859105ce0c62178c73505e10b9e10981512c5a0ff216ec03b042600343aa82dd287224e420182e685f326f4b2142e7a42a0d6453580eb0436174ca1c821328522c742f4871f0e4a1ca42a9964305961c2429684fd08620e8c350868f239e08ccb8b82bc85bb0b741b742df864a3e5a16ecaab02a25172112c01109e5068644488632c4d00ee01d81a10e860b74b2c8011001a1d6446582251af22cca16ec03b002206843c483c905b7168c1a24225844a092c4234225aae22e720d0c31f007505de90691a90b22110477b40fd84021a94485403b80761a2a065c0fd038d025e3ac88cb1112262449f8200807700ecb5387471bc500ee04b803b019603e639e823c8197032c04b803b0e6a19bc34381a0812f025cb538747007600343aa867d0b3a03e40dc834f08c20b9a07cc75911a21e2c3aa88f7044a25b442340978516003404b803b0baa1d540bb85a9189201b413e81e70cea11ac16c8245046603e48d48441032a398207cc06d08d61d5433a8479001a17543ac90b921a6232c97b888924a218e43c88441032a03e216cc2b9057a0b2403d9349273a3c32164c2b9057a05cc03d939d076d079e2d48c49005e02aa0bbc4a7001a05dc0f385010df1079e5cf8e07174105de253800d0e6a230c906878b0e8e05da055c73d0a9a1bd40558a3d10a62442055c73d0a9a1bd40f3838b1c19025e055809684cb118484640ff914a468c07f4097adae025a055c03b01560564b6b87a082b305444678753050619bc11c96ff166218a40ac40ab82a200340558265042a1f7c37793c084cb5a9c2ce87470eb223443c588cb11121d540a888f7044a25b46f38638844b0f141e48b2520d62c0a055d6d7094e211cb6b81511bce02aa0dfca27295505de5e283c50592456c5c440ab80760034122805708f21d6446588d111121e2cae280ab174a093c5fc40ab878a30ac5c7906b1879015e0a888cf0e7a1d4c02b828308a22cc405e89cb12960fa47c683bd02de02ac0e382de81570fa41988481081100ee01d8177241200441998245015613920d4c66f148505de345803b801a00ec2d485cf02ee00445f481572ba215e20bbc03b001a032419985a90ebe245a0a5c7b1081103262e7821502a2367c3ef403b863e00ec06480cb88f2129c6f040c9894e06a40068333037e01962eb81510cde0a0c15e83a30ae5015e141875302a22a740a587290e5a153c8b28f0d18d205ec3d8842707ce0ada01dc00d0f42129c2e1803b00ae13e4b5340578bae1d4c1418b3101920adc03280cb02ee015c0bc8903076d05de9a085d702a21d4c4e58457109e19ac265809d065a143c083839081970544a0b818f12063c32064c5d702a2040c1d181c9282e05dc8b240658bae054454e814b0e5a3c346349631273900ee00687531629003601d800d0e7e032c11e8027001a04743a1873f0076032c008819700ca091406487550d5a1d5cb2c83f90c8e18844788422819345c470e80c8832f17449f140cb801a009c006811d00ca09140088847015759641e483692351019601d8dcf001900ee00680270075018e7ba916d29c6018a01dc00d002247fc0ab811d08ee06a2006c065001a1f1490a8221083a0d941aa8403015600ec0cb83332a26049418182fb01960fa4308814d0aa9065e90a835506ca45ac16c403b81561d4c032800d0f8a00ec110841d08064854122870f06020b1c4c985050de60f1c3c4943123522d5c2ad865a8157019400687c50076019c110841d0806485419d80ab032e0ccc10d95130fba16444c987430eb2232c46888890f1617a4b2185130dda09941f895c4832f02ac032800d0442107420183f3242a0d5435685d11bee23ec0ad85911bbd02ae032800d04421074201921506aa0cec3e2803b00ce0914004870f06020bfc1638111015504962e9876f0e3e1842088c15b1e6e4662055c6f3078e04942be8769168d003600680ab00760194033819702221d5402583190b5e089435685d9028108963aa85af0632114c29d911d228e0da41f883c70a3a1c420a0ce1f0edd012e109830d0e7a241c1fe81510712175c053925905f20fa42a880191ab23f4c22b8e0d109e0eb46df400d80ca02ac088819703be1c3c004803b04262e440338319044a0d940a0832704d60184142800d18ce012a0a0c1df0076019c3aa93650a7605042d7834a844b019492c819683bf1cf41fe8151014e5c8c2a68852832f02ac39a819706323d4a0cbc1971b560cca0d0c06d0baa1d4c0d041978156044439e854d1526214c135416788922d62088c0ab0f761cf4032811107fa175c9bd92588223044405580650076) (q (ReplayFast.packedGroup 6 0x50dc24f8c9d23221f22007c043002602c41af82e5182e0034145840b07a220643cb8817100614ec13780e50cea3ec411f90f127163afc00793bd216a3d9c18a80f281cb0d7c72b8d5b0ea618941ff40b18086305c009800d0022035404fc7530506181c312808598ce0ffa029c1551222252c13e814e8087010c6d5805280af273c11c854f01ed014e07280850086004c0d5809f0022003462d836302aa04d4029813b0d56327405880b3061d014e39a8011118a220c46d915f11c220343558149026a015c2e4854d085e244c2548591091a00cc11d8f1d2cfe16c41228052813f08e40a481550a9e00cc04f8334835700340098043010a03940d58c1705031b5429d86750d724534137d1551c5234ea0d5c14902aa273c11c8335071650140d5886a847305240aa89111336252c57840e5802602140a480ab0026010c04281550292272c128823901c909463a9873d071618fc6a740e585061d4c09885c9085e0ffc0ba80e5036a0eda0a1c25704fa37440a1424784ae2bc2042c0431b560212054c735235252541cd8c3e810b02140068c171bce1cd4a2e8591118a525444180a91a69021600680850022010c39a945d0dd216442208239118a220c54f823b99be0ca4100953b115908e62e4873d27c5035e122943105e20802060c1550e7a113c2b3894b0f7a0302059c2450165010e06b885d008507b6a1b828d017e2bbc64e81ed13c9035e021800d0026035a099d28b0265035e60b80d68267080412782e717c1035e0638133026a004433a80cb01661104122891701ae0b240c08281098e0b020e4c5d5139e066635282d682671534008945d2bd616ac09940c78ea60a0c59880aa810b16ac5df4031953e02140184043982e010a059c73511862234a4082f1187d010e009800d0022010c059819900cb032c0638064833305240aa873d050619bc4e582392dfe5bac51e91a31aa102ce021800d002202cc06a40c78e6a230c44680cb2902031c2238bb48267110406540b38ea60a0c598866f0e7a00442e48b15057a0ae403c83df0cc5010e009800d0166010c33a81550a76004406b875f04da2c5448b80332c32128a06bc67500220b2414080cb0882245c0c082c106f2035c23682a48087052414185c9008504c62a7819c8167003400880b301ab379c065c735012e52545ef40b38026172405940c7849e18c4abc8c0c81671d4c1418b310085015e6188bfd184e10ac5f640438ea61cf42a68aa50d5e1894397838b1226468c063403b8a9a0952009c013092a004c3c780130076095c12f8151048a175ca7580188077229c009838902a2175c39e8011001a1cd4a2e86e90a9a081c7e99341020209540c8803b01661b4c0da805701aa032c02140d58d560d8c11d83090996258c83989e50261032e9f186d50d7210e2059c6e926823f4c2eb86750d560d8c11d83090a92132c8f782e28087010c618403b8a9a04040a8820728ba175c39e8283090e0adc961876f076e05e418181c8802700ec00985d70e7a17843b7403b802200ec009815104260ff4081837d06d602cca70801f00421242054ccdd076654ea02bc1990579010e5fe8c2717da17744bd40138026003402b8043048a0544a2e86e9019616ac2208b9917522f545e68639253210aa021c00d01aa2f345ea85dd02a2233c054894b0e7a15340658133008638345f287c117bd067639687290e4a0a0c8b28f8d02b31ec4b7b40a982a201e422880a8828709f4ad58f0d052e059206ac5ab28de3124394872d04fa56ac1f08f0d284e12040e3405782a2004c008800d28ba1ba42d5844100ae056404b40bd996616fc639404382a21ba422888cf129604cc05e827d02b21534a2e85d701aa1c8c0a1804323fa090c1db96cb2cc504ce0b681328087054446786e908a2252c2a6945d2cee0ba402180bd092e09f44e68243056e09bc0ccc17b076d050e1468aef286e1b243658199193a266206ac1510dd211442a6945d119e175c39e819d0e5e18bc13e83b9077a06d40bd8bba80af054400980cb0dd21104a9581510dd21144a2e85ab0a9a069c2ab828b001a015c33a80d50e46091c36a86b921223ee4127825102860f3c40d87b2848f1a94a1b849f048d03560a888cf12961cf4008872f01aa208436a86b921b24244b508fb881ab18b41c740978e6a25a4a4a8c3e8027003439a8097002603520e0c52302bd03560a8945d0b2216ac5ea8bcd2dc62ed204bc011007705443af86e88027003401d801280cb111c66e403b98b600440a887350dd21104a4a896900ca30fa009c01102a21cd4a2e86e90b5611044b48c4517fa0d0c8aa9468801b00ec06d80cf0112006c046802b001a1d5404b826905b6047406a81c12a260ccc7c083770025070649283c712a1025e16d800d0076006c015801104da025ca89833301162ad43aa81c105ba22ac32389771be614e490a824f067602020e0c01b00560044136951306663e04110808b156a00a416e815d115638c40e08513242a0cec3c342dd81162ad4a89808f07950b6e01d82db20fe1e2216dd50d0075025e006803b003600ac008826d0de20b6c4ba85a312ea255c00d802b04da53c419988ab08fa1d1c224809685b702242d4801112ae0234a7883331f02379479a859d08f9068e127896918f20bc2060c283159102164b48200807700ec01380c10076) (ReplayFast.packedGroup 6 0x340a077d6330085031e3a585dd27ba26a2021c00f0022003406380ef0202010c2b48d348087167c0214101801a33dc0e08d0481df031c009800f001a03bc00787351186223468a8e0e81df00446488c1b19ee148c58280ef178503de41d8ade81df2a7c6848625019a07b42a9819c81af1184a5a913281a7167c05440c7801a34ec0078d0b0b3e004462280a98e6a26541cd84d2810b1cd4462838728d2220c1cb84130bfa45dc2bd91f68027003c054801307e258cc0424023a63a008a060c5232ce502ce28d93be807f167c2a39482802702a400780132c6602cc8d480110e6a238443288c30f1621644468569153e18cc30b87130182344435380c70ac60e6c01f40c7896a32f2060c6330e26185c2ae87b9041e3402059c7351186238444688652b8a34848e18d02816338049a540a98a76003c229800d013f0fb413785af1a2a444a021c7351186238444688652b8a3414b138c3e80431cd4010844d0a3e52846488ced081e10d2010ccc31906332c268840f1351004e006800f00260084021809d87e202160de8449088e07ac65b85230bba3dfa021c01100861d940654043a3f619d201fd68d1855008629d8453177e0fb468a826f2225004e0078013050609c42c8801100420fc40de81fb0892111c0dd8bfe80431cd4a4a88c31c22223460a893f1779004e00785af2b82003c009801108a61cd42d7875b0ce200840c0924f030605ec1db83bd07e60f8c042803e8043003c2d7867100420adc12280368043003c2d7875b166219c439d8011002602d41588043071627a41de83f302ea0084042c1bd07e21cd44f0402188a6017c01085b502c62762021c0d3016a0cec59892c3034a0edc0ba817900860fc40de93fb0f1651fa021c01108a61cd401fc0032352525455640138026060408181832b49004e00780132b8216ba009c00d001e004c15b824508d219c401bd1a9073e06f2009c00f01a60ac42d7875b0ce2004c39681651e1a31a40ba95bf2585004e01f800f01a60034008810125860edc1dc817502f20dfc1c692c70026252c01b81bd0c322c5c0fd87210892111c51b8509197e0fd4420403f899a027201bc03f013a00da01fc4cd006f2c5c010c73508ea2a7c099401381a64b0c0d3853b08a6008401b805f08d6041c1bc831100261c84336840f01dd004e229828b0e6a525429d80250cda03bc13c86d707ee55043f3400f801e16a4009821b02ed004e007801301f2003c00985cf0e7a552c006800f002600fc1418042807f010c2d485cf0ea61b72009c00f001a00fc009846f0b5201b44a58c49048e09f412b97210b9e09fc36a86b90cea11ac89d914f057a050cb0d805302e6066c80085811a4d004e006800f007e004cb9085a90b9e1cd433a808502aa027c48885511472110421988c523ea525454f885b116633746a5820f1a91027e0198257268258ec02940858b52173c008961b0af2153c22094b508ae02a47d580791f6a11ec72540138b52173c3a9828310462cc43ee8085013e0554009409f8b52173cb0d85790a9e266c2d08456810b5c842e785a910460a0c3a9873506760d4c1b0808502aa094409888c314721994446878b08825bac335938d0d6255f40c686e703123532042c36106a60cecb9080110b9e16a441182832c3615e42b9872d1e1a04c4220938d0bea0fcc54f818f040232cc0fa887c807f003c006803f2dae079cb9085a9189209f4ab18135002219d405982d8807f0034007803f00875c84058403faac605540a489cb2dae16a4009c73d0a9a140c51e868c801f004c021800f007e0db472b9041144600ee2e4803a807f003c0218c17001a0a2c20583d110321e5c009808506be027c06080570daa1ae433a8069189206042b6817f1d924484833803f152103061af8e57029204d43a9828305fa035c0c0817d02e601b43d5409f982e027c140835f1cae05240aa87530c0e272c1ff409f8472356c19a4085801e0034145804308160f444099251102a212c009809f010a305c06086d50d7212ac60b828b0cea19cc89d88e32286126c24b8911044e09f463390bb143a09cc18a90f8818305240aa8c171396030420082830ea6175409a80f7018e035c0c0819481af0a0c00880d7056d031e56e80c681ef00442208030818f0a5433591a30c9a1372060c2830ab23c340ba80c10c790216009800f013e010c60b800d050205240aa87530506181c4e58084813f003c009809f03920524055409f8026010c60b800d013e02c60088064801f010c009800f018e217405840f38d5214dc07588510f9102c61b68e57208202c43b6854d0dd2355c01d8fd31e32299206ac283174e19bc59882bf00f209b44e580332dfd031e0078043182e0034145840b07a220643cb88130f6a004c06a835f01e6233c23780c70cea1b5435c80691f7243e46248035271605b476490010306058483340f39cae305c14087530506181c59881a50a9a0f4c31540d5801a305c009801101e6031c06a40f3801e010c009800d182e0a043a982830c0e2cc463380e58b92069401d400f8086004c00786a310ba02c61b68e5720820f546ab400f8cfe010c60b800d0516102c1e8881710062054425873d001e12ac46780b106be11bc72b894b048e15442648675286e127cb6885ed09ce143c249914321de3bec89e40b1801e004c35285d50a9a))) (q (ReplayFast.packedGroup 6 0xfcc3a9828300265c840078011001a025c07e801681df158c38b85472a71005eb908011188a005c5c940979922342c60d8bc319da1d2c127811b245a1ac4684890b0d4a03ba039c215015a01ccb4285b903890016006800f0026001404b819d0446089a0b0c59502c1089eb9086ab0e6a32446828c5f07ea1d243d28cc329fa1daa0cec097033a00340098223ae420044106c44903e71cd4a4a80d7187d072e5fe81c1187d06760099721001e0034083cc911a0a342c0e08cec812f00140098283012e1aac1b1866f0352053c382810700d21b343678f0700f603ac0b78da71591025e006800f0026001404b9721002206740ddc163184d0676006800f0026001404b80fd8892035e39a91a911c20e6c44288651bfd025eb9082830ea61cd46488d0b18be33b4b52874b012e0fb435685d10d3a035ca7d409799da1d2c04b8d0906a2280a04bcced0e96004460d838114220b9433f86a712161ac432487750a3a149c28b88ed11e2330c444881f0f160c1431996830dce072c30f833d0c09001600280132e42003c008800d01fa025c03c8c1a812f00340078013000a03f40ce97210dc2004414584490376025c27641bb8892151c3a5896928762f7c5cc858310c10676b908d0500872f0c30c804281fb5c84008814f07da03f460d8c270b2a481a0a7c66f050630d44b086cd139a05bc10683b703e61bea09fc5470b2a10f207ec3730cde03f42248373002200c207ecc911786317c2958d0907ea0e0430d832f269a1ac41f28c35198503be1f68cc30a3a2c12002c0132e42003c008800d000a2ff46228c1b17262fb41fa8017187e1adc3a4811a802f0044b908bfd0ea60a0c61385470e96165408d89230d621ad407e8c0c800b00340099721001e00440028079192234146858bc318be0fd45914005801a004cb90800f0ea60a0c0a780052cda2f32002c00d001e004c07797210ea60a0c0a785ef0516001409f83810e96151c22485950962248c966861d0c3e005c55040058a8e31345cc84490b2a0d0c127961112461ac435a8c53000a31ca09fc381001a003c00997210a8e1d2c2f7828b0e6a11242ca8ddd0962248c30e861f002e2f8c5da849f0a7a1a944d98393033a0a6c0ad40178e96151c127893f110e223c448915f24ea21a441987fd1d22158409f8139002e0fd41a18777082a0bd42f28f12802f0f444e9801681df5c843a98283029e004439a80ef1a524f342ca84d2829f32446858ced1786317cb52874b049e0d0c63f8d0902361ac448586a507da330c28e9448823754849bb40cb87160fec08d893880f31124065403d86da00443a78ba7020e01e41364013801a003c01e8c5b00264abc1b690411cae03540dd8d150b5e34146768cf70f4a11842ee8cc30d5210441ea846b226103561b680110ea61d3c06a40d184260c9a01ec00d001e053c06891fb0b22384401e421b8a8e4b320ebc449015100f60078013007a00340a780d106be10840fa93f307e647ec2c8873503ae236c107915f269633c2107c7352899075e6818ceb19ea1d3456140d19a2a3844068414f807a00340078753050658cc68a809f0d5a38446858ced19ee1d2c2ee85232cde472406bc1d71a1100f6006800f002200f406b81fb0892053a0fdc449027506ee68a8e1081af004406891fb0b22035a0cdc24f0c19035e39a80d7182a304460c84bb181d035e06b8735033618640dd80431781066e39a8ce71a06052629196e081af066c67a40d18b5e345433a8d0b19da341406b80d0807b003c009809d001a0a2c20583d1102e004439a8753050658cc5988d15007a2384432943b089202a4613403d9a2a1cd46858ced183633dc5088a151786148c127814915be5134a48950928d207dc43f8eb1007905261098327139617743a5848923922abc684409d8e6a02742249495001a027cb198449002204ec0a4409d801a027cb198011013a07ec60a87a517fd07ee006809f2c661cd4a4a89691779027e29d8453013d07266388904820f19bc6f7401380261124083418f8bb202b415981332265004e0078013020e316c008800d031d06a63a982830351063e68a8735015223146188875184d041e007801318b60034648800d19ee33b468a8735018d010e12783868027004c021800f031e112408341098a8e1d340844107820e321c6788ce30383088c44c888b11e222d405841078e6a041c0ddc52301ed063e0218449031d06ae43f88ed02a9063e007818e833733c45dc8ce308c2093c3a686b70a5d06560638c0e8047008c086418f8e6a33ac647810319e9042630c8108831b151c25c87b682fb1d2435b88c30f8e53ea07bc6b72a11034668a85af19ee33b468284610a46180c8999183228d004eb1980430882004c007800d01de112468a8735192233dc0688bc301ee172c3a9828316623294159849b0263266c09840d199ee148c068915a81df11246854043808603bcb19813b0ad2343c0b1c5951c2105862a3874d0e31057e2cf8749105505562ee8d67254d053e39a9495029330ac6878bd1049e384a09dc73511c22194461888d0c661c4c48d4133a34620fc271413185720af403c89cb0cc6365c33386b3085a1f5a080c625099e365a077c00f01de04040988c8719e25714443888922be22cc058c6b7016104c639a852302be041e6458ce70207166406341018ad2) (q (ReplayFast.packedGroup 6 0x1d842c88005020a091c06983c30e6a08ea069c1cb0892384c0698bf283970e7c6454105841e1cd408281cb04a31cd40638b4e82cf00143a8876102ce093e1078247848e0f0c60e8e131821091e6438e131925083e5a88e1316b9059e2c881670e6a083c1e1823ba92221fc47688e1070e055443287131236303a107c20f191e384c64d420f841e0d0411cc73528d5083e5ce8e13173d059e1079491116646a40b3906b08922cca113c751182e01e43b0420f8e6a072c58441c787e60aa2082ce11166503ee2d6853a800f1d4439d80052b8247ec2c89213000e084c92c94f31272041407d81bd8dfa56f207dc3f30676009c13381e3159a03ec0de8e1118ae33d45dc808119e615ac22981eb210e32e20dec735070e46a48fa94310e1a23b4a7d92a7037904168fd80270ea2484c03cc591000a01e204bc7490e96339a003c005000e025c49c91fb0ea2484c2c895c1038e0412106c4492876159456c8ae0838f47848fd89390ea2484c2c88075a86200dc1c391a90c2e18642208e1100ea3402082c679038e041431281052352110403a81ea8397112426941c78e6a50c41c3949123521c34476841d07e64a6ca7d92a70bb606f63588e11088e32dc2f98ce8812f47ec01387512426164403cc079049609347088b8680f3071c708820c800f00148fd802704ce1d44909873b041608740bc8183000e478421d809700f2030c1fd8401082e01dc075813b0512007c0198459057611d429b885109b901e608f824b049a2e3c5c380791711025e002875123f6001c0c1802704ce484c205800d07a220643cb8097044e1aa43f940c3a3c2368c07480c2833b2d445b6813f16b9025e3a8921323f6009c0bc873b23c210ec10e820b03ea164408f8083039646fc1ad807681071cd43d489a9169d01de8df82290d461a6415180830d1e1c1c00a83b6800f47ec0c1817f043a082c0fa8005004e099c3a892130b225704205873b001a19e411183fb0802105c075800702760a1432786550c961a3c1d481bd00ee276404b8105a86245ea04bc1f50e6a46a48fc91f70882176c289805f0a22125c082407783ea52ac229819d07e2083c0f5400783ea099c1e888190f2e01dc0e38227000e172c24b880b0bb6565c04b422788a604141b48f15130239aa03bc735023e01dc2e584972296202a03bc07723ed088e8fd8179043a0edc594841a812f2cac5448b0d012e2db2106c24f1611072e100824f1621030e3a8873b01860eda0e3ce11163107167c5829f1c8506f639a811f049609344d48b8883630a3c012419da0f60a7c735416185320a74722413b827621dc3df8e6682770a64147829d1ce9000e2298a7f00061a7c4a9411bab82001433c41198d7a182a06ac6a701aa16c4122830f0612024416181b728164d3206ac809101e49d43e6934d036e0b0c04892e281830c2c1878233072902c61c68246813b1a94949820923a20d6450e815b09321e54b214085916623b405840798892057a01ec5992409004e39a8650801f111c32f9634800b001404780890052006c015808b002200340098ab5001e5c84a8987c5044224844b7826d018a35440ae400f800a004c06e80cf011e0224016801b011a1cd4007807918b61d44909854108b2137404e835f25c606c412282e0801f0014009802b001a58cc01e800e8027004c002800d2e4228b400889a30112022ca868a170a8e16549668923124227bc10a94190981004e0028c63000a033c06e807918b615040068013011e0224016801b0022030406a845909ba046404289f90f32286a042c1fb0c3226144da89f30e9a148c0424119940a28ec0de813a81ab305c03c40c1933e29a451489ab0c320e04a868a0f0892058203cc005001a004c5378011134628b43a686190e6a543450b82f70319004eb19800f0cde0a0c3a980dd01b2023c016808b1b2e17b439485c4801f29f452280dd019e00b400d85412a1a285c22c85af08920302002c013000a54cc006800f0026001406a87c52e4200340088079002f341468586b7002d035606a811b0231066e2c88e108237088449c828318ce1d4c598819b034a046c17c419b84424a4ca1c832706b228744e5815b0336590c84f930e82331d4c141972104421f1400883ed020e0464018819b8c4a1b44335890b0a1613fc616411b8b8e17a49d68a4e8233319c50e92eb056e1004274410787da54aa04bc24f0231005e6828c1b1786066c6764005801a003c0098005002e025c083819d2e4207148b5811a838b0fb400880d7187e1e94606419d8d565c846828ced2c161e942308cc30ba214cc052876b01de1ac468482ed0d06225208dc6ab07165c84052876b01de2334190410780265c8400b800f0022003408380fd188a072c61340ef8d5a17441c582d3280a0f7412e840518a2056c24c86e525b9025e00b80132e42003c008800d0087083468280431835016e299805b038d005e00280130506152c6c98405002e025c35583630cde35d43854097800a005c2a583f300265c840078011001a1cd404b88e110ca03f4a1d8c26815308541938b82812f1cd46858ced0e9653ec35886b50ee6342200bc0132e42003c008800d002e06a40a783ed012e02a46138c0d0b2a50f2054c73511862384054888d101a219432394b7073603ba04bc73518362f0c68488c3049e54b200bc0050a96) (ReplayFast.packedGroup 6 0x65647b8dab23ea1a4c4598275150e2974358833b0db20b4435382d309b5064e39a91f511da064c126811a8327001c002800d167e2cbc2158ec682470e1ca18871315fe048c9668d088137001c006809b0e6a238443288c3111a064c57984df15bd064e003800d0e6a230c44691f5026e09349d1899d05e246a430b813d19ee342467688ed120a1ac414683ec826f001c006873511c22194461888d000a2dc4089c4df16b5026e024811b000e102c002800d0e6a09341cd8b8107a22a3c4618815102e228c94a884b0f3a026c597948f1ab60b0ca4f8b7e8137200c39a8767104e1f3c46188a323ea22cc1268b71129a252412982e5022651a43738a870a3214a435d9283013607dc0c981b2822709340898b7f18ba2a7a089c33b048a0b9433f86a7293a0c3c9a68091264206da024c007001a01246188005164e2e4c1258c4506821cd4a189491040222cc37385a70d623034352811317fa1b044614113800e00340028195164d0126003800d000a099cac8804902cd011e17880472d020f0c09e8a8e809304dc089800d000e084c20580052b22066ca489431034e1cd417888c3070e46a409a80490ff2185c30e861f0c3206840d58d4d03d257b40488a212c8906ae45987ed068249cc37682f5008a11fc3cf81f1054106861e88949129a2d6c40a81390efd066e003800d0409044e09b800d000e102c0028113291e0b0cac8813f0e6a0bc4461890f0ff249cc547813d16b504fe0cd82f08227564439a82f1022650c446183870ff2185c0cd890f24e604fc867852a827f230c3c587f924e60d0409f82c30dce1ac4a55895483372f0c09e8aa0826f001c006800504ce04dc6228b2717260d04125819b033b0dd40b1419b801a001c0028137164e31140cac40b079a204c0c592511726092c1a0873523ea46a4a34916f0fda11fcac682a082cf0dd409381638cfa420209bc00d000e001409b413f8682169c3428af2826f564408dc2f11bfa46a2089d59107a225244a68b13151e20544b482f1070e012409b861d0c3e1dfa084c6ab06ce25e4452867a81071d4c07f4079851a3032003c7510ec201e400380270ea247fc0ba8a31077501e600380db019e006c01580050e1e020c084807923c201f4144813b20065b3a03cc7510ec2001404180070e1e087c60b972100f2059a084c007000a24cc0038005182e24bc493811323c204244a041138106305c00280070e1e5c8406d80cf06f6087c4d6951502cd020e60b8005000e1c3c06e80db019e00b400d802b2b8201f423384590106044c8f08289023304ec380804d83620132089d7210335020e493892f126604fc224943b1286219c446893f124a1a9c1d04007ae42001a007c75123c21d840ba8082800f1d443b08007001e047453d803323fe054c0a38751000a05d41308082819b020c0ba86790ec5025ea31840f23d9020e1c18219077501062c980c68027113406b400f800e1d440028c17023647843b08591001e004c02080830892025c60e8c2b287611843a68844812f11241e18ca119262cf4ae3943a81072dac3cc8b5c808309745a840138ea21d842c891e10e760d9c83b940f1cae4964200821d02f203ac21d88e5033a004c224820d10ce2234abf8d33167a0802009cc1119e2338c6798097049a0462007c00f02c6020c08d87510ec2164400391e10e7601040898bf3032a30843d4801304020334600419598421d245f383f50f52004c1008c011e062a9c0fc94730bb6127c2e594370b82458c4054113a8762184431886d007e06ac5fc404188921d443b085910d5647841e18041192e2cf4447886913ea1fdc242404188920684476887f07860934a1d8867111a2cf431b84b713921c542ee81c902264a9c02085fb09de0b7a007c1630106046c60b80070ea21d842c8800f17e21cd40ca400f83f6478439d83c31916003c63a85cb2a95058e041875102361d842c8800723c2305c39d800506ce41dca078e5707e610040fa821d02f203ac21d88e502c6075c3d4820083af1124a0781f520ee0fcc0d0887f0c02144c50486b1089206844768279299a1ea468f4163812e51cc2ee8c0f19d2057e12694308107001c60b811b23c21d443b085910106058c002844903ae2c6c0af8b2082c700141288b3281071d443b0859123c21cec002836720ee503c72b83f3080207d410e8179030603ac21d88e502c6020c2688b1a810709e40418b6282c7020c5ab411b982e001408d819b03b607ac12e824f049a058c60e41eb96a2058c5ae41db8c7607ac123859f04e6076c64d83c31849076e2248547287604fc43a811303921d2c2ee886110c623cc292851510da06ac953858b13a20c9436281da84e7167c107424783d607ec12385990e6a05220fdcc0f078632120f5c1fb000a1cd45998103169d066e60b800523f61644139827b03d6066c8fd41eb8e7630441269431235233cc03881ea84f738445a84273a3f61644708827284f317742248875034223cc43f850c84e747ec2c8873504e6072c67542738e6a041212ecc110786321a123cc190786323a11dc7512abd062e3a486b7031622d437382990525089e22e87130d11083e22495730a46210ca25848a839717743a589a925664a6a082c523289a58f4a344007800e1d443b083830ea2089413d40d389860e1a003c007044e305c0b391e10ea2)))) (q (q (ReplayFast.packedGroup 6 0x8d400b800d000a001c00480d30082173c2d481a280cb16a4354853314aa31240498641005e02ac33d4047ab22099c0b3401781365a2a004c041000e001400682211272005ca0782c7242a0d541b280090cfa011c03283010249011ea07824d03262e02004c0410442005c20e8403000e0034002921506aa0b1c110940f0cfa011c03280090f4e0c04088846880cb375c8b48048808f09341cd8b6716b6151c2ca87ea802f0104110840b0bde001c002800d04ce564400b929328720824b6b832b022a55ec01c85e9126900e60d3867d03c60ddc81b80491b8603b405180bb095639cc79087d30072587a00bc041000e001400680172b22099c110893902ee011c3a980ff00c9005e002800d000e56440208267044224e40bb80170ea601e4032d43100c902066c28e5680f3564433e80490c4a040434780be802f03f400b40658c8e31cc57f8d270d363422023c67b008e01261f684532115011e6eb823c80830194003804700f2001447b800d009202041c58bfd0e6a309c04886d90172010460d40b982a2186c39a80c70d221a22024c065000a001c0068047009201e43558ab101020e2c5fe88f70e6a309c05c86d9153e031c2208591122e490a05cc2d3280a40cc1f988f5254d0206006800700ca001447b804717fa2fb41fa873501e9011e002800700ca23dc0238081026e00140038ec7001a001c00288f70e6a1d2c2ee80b907865bf459740b9800a001c00686d902be2cfa040c04700f202041c58091833e5102040c04700ca001400388f70092003439a8ec70e9602041e18b2f02460e041fa88ed103e46d4b418191058640245be86191182151c5ad8151040e00ea040c065000e0014763800d008e2cfc126800700ca00340408e131921020603c87fb0091011e0328005000e012403c86ab11ee003439a8235008e0e2c04086d928621d9c122824d07361f3c59f899729aa07e40c8809107d60c3c1f9833b10f902061c58005000e08b4a0283f30e6a3b1cb058f40808f0014003806511ee003411a804900f21aac39a80470db250c43b38245049a0e6c1cb87cf104e2cfc59794d505e65a0a023c00d000a001c03280790102011c0068005000e019403c811b010323dc11a8735049a0e6c59f8b2f03f20fd406a833b188d01e6002800700ca012400680d7164e2e4c1258bfd067e1cd403c808101720e1c8b786190586402461f41138e6a0e1c8b7927f0c2e5ae2040c24b17fa0cfc39a8bed07ea020410086a329220e1c8b788ed0fc5035e0328005000e23dc08980d7000e001409bd49111da3b1c95383f313bd035e0328005000e003406980d715461b62091cb3f08562cba06bc0650092048c351800d000a001c06995910e6a52440b589690ece0e1c4768399104e035c1e184491921048e0328005000e23dc089800d01a6054476385dd0e96175c39a949112d2068c94d886f088216441f9882f1f09044e0068005000e0194069959102d625a46fe804681a72c4c1e18ba880cb01240038005001a1cd40328c3101a641dc1f980f5a3ea23b454b40d3964e2e4c125807904264964104807512720d741b888f901a61d7203ccb930e6a2ac4a1883870402185c30c8c3f20121b1c1618b0100f101960248007000a0034032821324b20824a07893906760d741b888f92b2201d4069873528621d9c1788be30ffa04d417a80912b49034e3518229048212642344075a4b20dc4109940f07fa2a94354854d29c22a72032c049000e0014006806506ce503c79186ab20ee019c72b81f5043a03d408480c101220bbc09b824d286231cc57f80750b62475c0db409b827a05aa032d59100ca01aca4783fb0586106c19d8779027d01d657f813d1a1101aeac881231a2a020c03a4065ab221cd4018948f07f60b0c20d8aa528620cec351916f17c500c639e95910a9a01940188dfd05e10196035808300c901ae24f81ed15de2294395872307090126003800d00d630c402480052ce208e46224049800e00340358005009231146188b27031630fc04d804b18364914107404b83be19f4025409b801a001c0358c451862012420583cd102a212c04d948f1ab6309c16182010e96177430d86b52cde55d424795488137001c006806b188a001459387350136306c06982992971034ea358c30813700340358007188a30c40028b27031630fc3a9873528d60cec14c8e57070e185c1ff406b8092044c035838b000e001404d824d292250c447686d90d4e501416983f301a5026e04d8007000a003407e8b5a8137001c002800d2c9e1cd40ca406b800e044c002809b009200340cd873523ea1d9c476882700d650c4178838723521b641cc84410d4e035c1e18c91089a1a4c0568a7281af2cfc59784c52d0501aeb278245049a2d6c0c980d700d61134349419b8226012404d8007000a3b1c2eb873d001a593c47b87350e9617749f1930d0db1044e04d82131272012404d8113001a001c109800503362e0412691a905e258240f4419b801a00140038213032609348d482f1026a52341f641938e6a2d6c59791f50ece035c4598811088211345a687af158a5232089c3fd120e029c2a68151000e00140068f850cfa4d04137853b2e463ec41cd908e8137026c0c98005000e23dc0068735008e230c470824d111a21940894193800a001c04d88f7001a593c02487350326) (q (ReplayFast.packedGroup 6 0x316c2c8873b03ea082c10e817f02f2060c21d804f00ee0fcc00a8025002e04ec00683a905aa015428991f72d0e33ba02ac0af05320a7c3a0402f8042316c39d8055083a10841b885cb2765007eb5b83af003e00bc4b840558042316c8fd820b043a05e40278401002a172c079404f98b6030a012caf529ba2bda010c23b23f61644ae08751000a484c0658007009e0cec15582b518ce287402a83f3116e00842e68025030a05941de8585026a053412a837f129606442508b37025e10fc2208767132a209c1ed8c58804b1cec00291fb0b221d449098007019601541f995bd0b9a069c3aa828b08160f4440b87d5102649441d5817505aa56940e1819100b215ac24b84d509b21b5428885db0ece00dc41380bb004a22ec97b8c37269a31aa02cc0070ece231401b8827110602ec02f85f9035e46d42918c368043570402782ab18ce47ec3a880cb16620694909800500aa0fcc19d80070b22231446d80371106457c010805902ca09542e5805f0bf222ec28d8cd680bf09640ea4059800a570402782ab00aa0fcc8fd87512426001c46d915f00422cc415a85910e760eac0ba8059025a072c3ba8d1b0d6a346202cc07108a602d402f81ff03961514672937d198d01568fd86610839013e00291fb0ea2484c00385910836010e21083f303ea00de46d915f004247e4a2681d4804334bc9a58d2a803b000c0628adb15a22b8c2cb80b2802f2c7c5458b6916be585c5a9400d82c20712004c72d0645001e39b8739182500160068005000e002400b802b00360474122826900423dd400e4021800a005c0158007001a29bc004801b023a09a4122894f031629f4a8d8deb1462018c00ed43114f1005e0038009002e0074006802123fe055c083811c804347fc0ab811d0e7e065c12294311a12191c708401d8042005c0048007000a003400e804280631d4c3d8401d803a359412280270ea60e0c39f8dcf23fe089434b883d08d22b240ba816f02e208dc3a983b9029608cc8de8abd0b6e056c30940218012005c0218245004247fc0ab8a2b006d00860218245006200249048017000e1cfc002800d1aca01ac0ab81cd046e013c010823d006d013e1228659009e17440cc404fa3520e1c30c9614808319ec03e82ac804319dc09383750081005e004804f000a010c6b28245000e00c400680092412008439a9431002e0154a288697026a08cc8de900903221a0202ac753000e0034002949111da03fc0374017800e0024904800d000a00c4010804300b2091402a801728a10156a18805500ca52441c391a911da1c3430c961500de32c41d986a9067e044a032cba915422f545e68bc3288a2e6202cc24523d201643a9877080b352441c388ed0c3232c469a8d23085631ba02ac39f16f90086004920900120084027d1ff023a098c12d804f028e0982027c009023a09148ff8007001a055c00bc135002d010636a80408043001c004803107061cfc002800d0e6a049c02182451aca00740328753009e04d402c8157044a581c4e583b9159250c40b981ef107a00841f788fd032216cc340949111664c8c35086b10dce07a42564021a92223b41f994310e6a5a8c1c391a90e1a01bc0df81e9022e51a494d85f10041013e0188007000a010c0328d6500120e0ca28805500f2013c0418ac903de102407483390cfa479a041c287075e5bb203cc753003a359498a89cb02b22b2202ac009070651440188007001a00140938375008601943a98c4107724ee498a868f00aa19f47a38f9f2186437c80f83d7035a2aea037c0bd0efa32ca035d1ff00110196021824500620034003873511860e1c3c58619196234d46a5906b17bd010e08e800880831ae487c4031804e002200bc735070e2384389861910ca3414212855e8013001c002800d0012022c00d80290112253c4d1870f049a0f0c4eb80172a26088449080c52a1a057200bc00d000a001c00489a3129e0f0c4eb870f1346253c12680170116037406d80d9011200c410983fd1a2a24b450b83ed044d00c6a8d89a301162ad4018806a802f291406e80cf14fa19f42a08523211d004e33b90808013004c00680070012010439a804317fa005c0328c1b08922a7c10087670d1207cc4138715045a40242388bec80cb004c04d8016808f1cf42e7954a802f001c0068005008200240218b270e6a19f46229671031630fcb3d8c0d0372005a021c2c7002f06ec60d4013801a001c0028009164e01045c9824b002e5b5c0094017801a001c0028009164e2e4c125826700821cd4558801717fa0cfc3428c0d033a01940094017801a001c0048005164e2e4c125804102ee004ea5c8c1a8013010400b8005000e002402396d70086016c349800d000a001c009968a80b71aacb6b8215015a14cc19385e700dd010e0068005000e002400b80412dae5a2c02180130d25010e0208009002e011cb6b805b001a001400380d31546010c04186d8808f003400280070012005c02080470fba024200bc00d000a001c0048091002e01e404dc6ab00821cf42e7876e80f3005c0068005000e0024b27867d00f2024607e968a80f301040038005001a01e412683c3031632c40dc928f0d2501e60208007000a1cd403c86930a3a111c46288c30cba1a2442d878b07b21b6203cc007000a003459f81b916fa07047634017801a0014003800901a6) (ReplayFast.packedGroup 6 0x33f461b8af9002a086a012c0050eaa008a010ccf90042329a011c0250046325460f802f1a2d009601b8d2a804717742918015004a016467c802195ea5034619400980061ab4002835f1cae012401180570042181c3a98283166206942e5825500121c7c8b28f0d09f610049c284972da60d5a02bc04906be395c00280210ea60a0c5988189189e087403d86da804300846978d1b19fa295c5298c3700aa34fa010cd150f1234546988d1d19fe2bec6a085dd00424e62011c0030092015c01187530506181c59886f480471754002835f0cea01a4624801d03aa346c69f80711a85007601185910daa19d41e0875911a223243c5915f003a56bc1f98419011605e40bf8078803b34ac68b85dd003901e635b93f7227640047dc84f70b0e07740868d18804734c468e8d410046351202bc35f1cae015c3a9828316620bf202bc0b11892164423785510d5a001402b88cf08d600d40b6831b286e5bec2ed96d10bda143c1f9807911d2351a03cc6571a62347481a8d4080930d7c0028751242647ecb1993f3000e010e2c8804280730f0466c8d1d1a82147c2ee948480271d1c2ce8759119221b4468889908c256bc35b858d038e1912001c0050026000c3988ace80070014009800300f20e92010c54711da23bc43188710abe537cb3c401380261d4c00180210092099c002809918722f6c68e8b790492088449c8c6d007203fc6a282c501024a4ca1c833b07e62bb2040c005044224e463683811a3a05dc57d8cff0b2a251a01cc005044224e4636838116f22f6c124840b0bde19f46a3808117220d040b181e31b86045473981d9211e120c67f8039128e2bea009c0030042004c024c0052e4225ca009c0030042099c0028013013230e45ed8b790cf6092402480c902ed004e010801304ce0014354809918722f6c68e8b790cf6350412485ff04c9004e00286792b8219e41338c3917b62de46a08d4704920d0435b8013068e4242045d3530ade11ac21b85bc8043001404580030122025400380991872001468e8cff0a8e1654010809b1a82053c1f6845c8137085467f85950a8e236c22e886d07da291ca6f4021800a34745ed8d47000a32b452d8a5f004101ae002806a812b000c4fd8091800a024462d8c391a3a2bec04a8cff0b2a086a04ac00518b6022c57d8d1d17b6270c65680030b9e16a407c8cd90e9602543b387cf01362a6c0db409b83ea103ca76860e812300140458091000e02646568c3914be296c5ed8d1d1a8e008467f4099ae42000a048c0050116000c05b8cad13862f6c6a383430122079c04c40918006001405b808b0b52351c5ed8cad068634744e18d410cea11840488099acf63362048c28b00da3124235827d21d642b416c82af0f4e08cc7598f5921964cd44c0408b80065c84145840b07a2205400289c31872297c52d8d1d0e962314434807919fe16542a3818d23861edc966842907da112c09c8afb0efe02743118d4480f35b5c0bb406b87e6152c04c400380f201ac001408596a60f1c6094083830e0f241e38bf680f32ec4001406f96ee0f1c61b4003800600140378d3080e31d2c416889b042d01be00180051872000c002806f00e101de43a88c480e3000c39c8071000600140e58d1c80e3001465680c71a3901be2cc8d1c80d700143988d0c80cb559464440638a461ffa00ec5a523e6234c44188e920b608c2006cc1307863222001c01d000600140278003001a007460b806280ab167c02a40638ea2001402891e10ec216440228007007f031c02c401f982630cc43a801f007d01665fb89c1138a329c64480558bba21d401f95b311e621bc43885250a2a2414953886311021b0ca3e85fb027a492a028cc4b186d003600e8003000a0034027cc292a52327a006c005000600740228599001a305c00380c725522ce2026c0c71911011660f8c9507862d7a01bc6b70e9200dc39b80f724fe53ec46191f50a4e1e2c04286e7137626fc1e8831700a2204a01bcc11190e00be39c817c804b17e4a3893f6803b00140018c5b182e001c00e8c29193e34bc5178a33179e343467780218b2a151c966874b06861174461818d0f6e112c22187f902720e6c8ab82f5045e1dec3cd804528d1007662d8005002a58cc00e8d3f1a3632ac0ea8cfd10ea537c00fc8f310e222040aa401d800a00540068015000e148c90185dd192a0e7468b40158b3e4252006cba3171a2f1c39c80c68007001400191fb0ea2484c003963323c218ec2c8873b002a069ca7983f3001a33bc6868d2f023e2da45e7854723ea1d9c22e87fd03550036003801d001900568fd8751000a000c8f09213000e58cc2c88015003e00841f9801c80434784b1982230839007e6778c2915d6086c686401da3ea23b49538d1b25522f1a00acb1f16d22a2c5af8b53027a4faa006cb1f16ee2d7c39c85230bba1d2ca9f966f168a01c45ba40038006003462d8266801b000c13387512426570400282a70562001c21091fb0b2200140fa8179076e0fcc01b4003ab821cec0108003037a4962001c7510042316c8fd95c1000a484c065802f08a6003420e84210802100c37e87010dee23e405a8015030205eca4d83bd07c6000c00e80c515d5005600283f3002e001c3a88015004a007c59881a501e227f4235804c802b1294120400d80421d44909802f08a600148fd80cb000e))) (q (q (ReplayFast.packedGroup 6 0xf0c49d893700aa2dca000c013034e002400182e5000a102c00b867b042600042d78d150046418c0058603223a1bbc2258f6d27ae1a540e781d11a3a4fbc698400b88a6042c3568140800300240018013002e19ec033890707fa000429d86ef00664d0427a4001800a00240098213000616241fe86ef2d1e16440a8812b014e0e242eb89070cf6019c20581a705ca09ac00c803524b210cc1aa88d706060a24005804105022da45bb80011689005eae088370cf1005620e84210806264a009c009000a0054009808312e61d448f08c170ec201142c8800d009e016400f83c30041004e00a800320ee0fec201840107e60d9c033940f0d56002400283d5005e005c009821d01d604244bc80c11016172c11593bd059a41cc09d4013a0ee0fec201840106ce503c39d875123c247ec00981790456087421d94e701d60ef4472887a805f00541778002804b35846984023810a33fa00ac009000a00546b0806f1072357a00ac015000a34740028d310bba351c4e1803c80432ce4545813d012d00560028009002a013c0228599182e001c010400d801a2d4a010c077009900563a88003000a47ec2c89213000e004c4628869002a008c6864015a3ea23b400a81f50842107419d83f300be480c06f92a71a3500568fc91f701be0752009c5cb0fa1000628f87430eb2281c46588d111a6177c42a878b11060002004c003001200540098c5b000a0084024802511fe16748f988cb10c64aec0238064804b004c002800918b600840248003002a16743a386ab06c6053c4b0876b00b601c4358846123e6458446885db1132024c32285a904e2039a010c0030f8a005600980050012316c00a80491c0e00da00ac0130012000c00a84eb00cd0056004800320ee10041f9940f03ca004c62d853708ca2822009c00918b6001461c80150006004c68e80391a8a011c01780210a8e00942a3874b18b6001402d814f15f6350409e82171126157a01cc0050012316c68e800300261aac0d48d4108c2011c2e384af01160fb42298dfb1ec1005600187c50027002462d8005000634744e18c5b000a34c400981031959004ea0790770e9607d41f985dd0b3251ca004c00300261f14b90801500120014024802f0a8e008401291f30f1a23fa012d37d19b10056009800300120014b9087c5125216a402489c3002a167466c80250a3a03dc0384015800a01244e180151ea600963a589c300d636bc94d4015809224a433a807108c21adc89994c5229d004e0048005002600540128d2f1a36295c66b8d4714ce33f43a187590a8e07545eb88e91196281c2a18277064a13bc43185210d2a048493d4025802a004c0048024805f019467f4025800a14ec68a809f0b5e00942298d0d19ca59d46634025a3e6232c431801d0047333495d8cee803b037c3994015801200140098023000a00740048013000e00546868ce5198e037c2cf88a124064df424685db1945005600280090026001c00a8ccd19de238443292ba802b000c00e84950026002400a8671177e164401240158006007424a8013002900760098009000a0074011cd2f1a36335c10180b319f900760098009003a1d5400280070516008c3388bbf0b2200bc6868c9515c6037c929402f800a00946148aeb043633ba012c74b000a177406f84350bf20fcc440854b0f0221c422f807e803b0014009800700060d7c8fd963300864fca009c0090006001460b8013003a34bc68d8cd71252351c2cc851b06be107c3a381d507e649f200ec0090006004c29d8c17000a1254024803701be015c0124013800a002460b80131252012400e8036804b012433a807108c219cc896401d800a1d2c02b85dd238e00e2009c0050012305c0098d2f1a36335c6a381d50a36043a009c005182e004c68e8bb11a19004e001835f1cae002460b80130ea60a0c3038b3101c9004e1af80050cea08fc034825f003a164401289f10bb6004a00ec6751cae14ec00285c9007600bc00e86d50dc500be2e48d5b03fa0cd422b8018804b166469540138d6e4fdc478878b0b32551c6664009804a000c0048215291a04d42e880ad000a5c843e280490fba0084052828b00261d4c14180e1031200bc5388064805f00143e297210e960854a468145125217446a2806b1c82144c0548073117200cc99c4025800a000c00487c52e42012401280210f1230e457d821b19fd00866d284728027001449480710d6e012423086750ba2000c356801301de1b548a78e27227657942b794b525b9004e002802100ca151c0094021987232b467f8c6d0a8e0082012c00300121f1413f8003001216a4624825704fa0e34036846f0f8a5c842e886750da60af40a1961b00a605cc39183b704860b3c0da4009800a000c004802f0d5a17640568133004a00dc0248599056600fc2d780790ea60a0c3338b310c4e04c203cc005009200dc2cc86ad031e1184038ca771a8100fe3c78002805f02b4356821301a258fca468257028a04a2012c00300121cec781402188c21adc3a5967d07ea23b4477881f10e2222c48a934d0b1a4cb40b44015800a001c00a803e801300140048025006e01244948523005e16bc01080578a4616643a585dd086a471c03540218b3219d4010914708c24d9c8994049959e347201bcd951a6100be6d58002804b0014004828b182e58cc0128d2f1a36) (ReplayFast.packedGroup 5 0x52452c4009ab0a046433c40038002000cb198005138629848fa88cb0f86287a001c0090f8a0004a898003005a00a400d802b000a292c530826d12ce01747c0959f0cea002c2308a1e8017022404690cb1eb20bac8464009800600040028a4b14c200040028a35143e166c8be88c922be00a400d808d120a1af49cc86b114a20ed452c400380020374067808f011200b4014801b005600143a89537182e316c51a8a4b2b3e287c22c8a590a82148c23084dd1aa6278a000c00b00120004008800323c21d4c1c18017026a054c0a381570032272c0068033050a171c56483b902ea05c40188336801b000400880030012002c8f08157026a00640e6811d0bee3592005c0090002005c0a38153001629ec0198260801700140008011002e055c09a800b001e000c1ba8009070619f4112800d1591002e000801700121d4c1c1801300162b22009c225000100260009209001100360b994bc801705d43b040098002004400180090026002c00691ff026a17dc00c400d8016000400480030022001400b8135001e00540028001002200240058017026a003c0098003003200340438afb195a0cfc00e82450d0a1e1466c401d823a000200cc0050032005468e8cad19fe025c698401996722d7c5b4809716a5005e8ff8000802700040048003002200148ff813502ae003c0098015879232545388c88802700048ff8157010e00146a08cad02fa351a007cb5f0e8a2de2006cba3161e0f245ed400b863e0002004c001001200448ff800f023900260008751002247fc066811c8007009c000c00500025c840048003010625ca001c0050012000c0008221281e5c840068939058e002c20e840307e648541b28355002a19f400b876d0d4e1ab418182fb11f6114c00996f3283217a4308814d0302590c16585530b761554289917f03a601841488d3c80271d2c9b080132535005e0028023083a100c1f9836506aa04943a594f50027176c2e393ad101500360378d468017357c68e40018002004c0048003000a002c041804f008a25cc8f08c17001a006400b8445016500662a3804f00a2148c2cc86ad015a17642ee93bf0bf2110443f88b910c603ec2af8211026a0282005c0010026002400180050032007c2d78d1500460094109940f0cfa002c88e84450042027c101801d198d008635680ad0bb2523445c81331aba05cc0f0401f800a1cec8f091fb0b2253cc1f98f03003e343467791791999007e003801f020a346a00fd2a7086a23b406f886319ae4aec67e40198002004c0048003182e01d4025401798f62d141e18c048003002400280010106013c02289730b32305c0068059003e)) (q (ReplayFast.packedGroup 3 0xc00280010022001c004800b0ea6001c000800324120d341c180110e7e037406d80cf0036001418f91e106f6150403e87930036271c9ae80e28017000406e80d90006001c51883830022036c06780052b0a0ee43a88011001324f44e383c914c1001e01380038006000400280072e42002a003c0030002001400380090002001462d800a800f000c0034009932224f41e189c6800f00040048005138e287c51a8a5913fe001c2c98062801726444e383c514c10026a8680008007000c00080dd01b60364067802d003600144c8893d0e1e1ce41e38a610ea254dcae091fb182e28d42c88a1f08b201f4233800923c2) (ReplayFast.packedGroup 0 0x2000c008800700165c8400280088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42371 : (runProg 6 (evenMask 217) (s42371,get4 s42371 0) p42371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h91 h94 h100 h107 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s42371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7292 u52 52),(R u1 Z3 1)⟩,⟨Z782,Z4570,Z782,Z782⟩,⟨(R u91 Z1584 91),(R Z5364 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6614,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R Z7520 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z948 91),Z4905,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u36 Z1833 36),Z5605,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6815,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z3959,Z7778,(R u7 Z344 7)⟩,⟨Z1115,Z5054,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5779,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2923,Z6932,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z587 76),Z4271,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z1242 57),Z5190,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3593,Z7373,(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z4602 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5385 u107 107),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6698,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3805,Z7605,Z287⟩,⟨(R Z993 u52 52),Z4935,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u109 Z1908 109),Z5633,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2771 u125 125),Z6856,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4116,(R Z7817 u52 52),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5083,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2045,(R Z5808 u107 107),Z2045,Z2045⟩,⟨(R u121 Z2953 121),(R Z6957 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4306,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5240,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2254,Z6158,Z2254,Z2254⟩,⟨Z3378,Z7127,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7428,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4662,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6733,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3835,Z7639,(R u7 Z308 7)⟩,⟨(R Z1022 u92 92),(R Z4982 u107 107),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1952,Z5714,Z1952,Z1952⟩,⟨(R u63 Z2842 63),Z6878,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z461 u12 12),Z4172,(R Z7840 u52 52),(R Z461 u12 12)⟩,⟨Z1195,Z5138,Z1195,Z1195⟩,⟨(R Z2081 u100 100),(R Z5855 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨(R Z699 u94 94),(R Z4445 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1393 91),Z5274,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6330,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3443,Z7198,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7482,Z88⟩,⟨Z904,(R Z4688 u114 114),Z904,Z904⟩,⟨(R u36 Z1773 36),(R (R Z5553 u107 107) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z3876,Z7705,(R u71 Z328 71)⟩,⟨Z1074,(R Z5022 u107 107),Z1074,Z1074⟩,⟨Z1974,Z5750,Z1974,Z1974⟩,⟨Z2878,Z6896,Z2878,Z2878⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4220 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1220,(R Z5160 u107 107),Z1220,Z1220⟩,⟨Z2160,Z5994,Z2160,Z2160⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7025 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4531 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,Z5307,Z1484,Z1484⟩,⟨(R u63 Z2411 63),Z6462,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7299,(R u1 Z11 1)⟩,⟨Z787,Z4575,Z787,Z787⟩,⟨(R Z1603 u127 127),Z5369,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,Z6634,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,Z7543,(R u71 (R u65 Z221 65) 71)⟩,⟨Z966,Z4914,Z966,Z966⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5611 u114 114),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6827 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4094,Z7799,(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),Z5063,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2929 u128 128),Z6939,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4280 u107 107),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u121 Z1271 121),(R Z5199 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨Z3331,Z7079,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,Z7387,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4612 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1669 1),(R Z5397 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3818,Z7614,Z291⟩,⟨Z1002,Z4945,Z1002,Z1002⟩,⟨Z1920,(R Z5639 u114 114),Z1920,Z1920⟩,⟨(R u126 Z2812 126),Z6860,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4139,Z7823,(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R Z5106 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,(R Z5814 u107 107),Z2050,Z2050⟩,⟨(R u121 Z2961 121),Z6966,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4407,Z653,Z653⟩,⟨(R u91 Z1378 91),Z5245,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u76 Z2281 76),Z6202,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7440,(R u1 Z44 1)⟩,⟨Z875,(R Z4675 u114 114),Z875,Z875⟩,⟨(R u36 Z1726 36),(R Z5515 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2642,Z6741,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R Z7665 u52 52),(R u7 Z315 7)⟩,⟨Z1046,Z4987,Z1046,Z1046⟩,⟨Z1957,(R Z5721 u107 107),Z1957,Z1957⟩,⟨Z2854,(R Z6883 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z470 76),Z4181,Z7845,(R u76 Z470 76)⟩,⟨Z1204,Z5144,Z1204,Z1204⟩,⟨(R u57 Z2091 57),Z5864,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6991,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z704 u94 94),Z4449,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1412 28),(R Z5281 u107 107),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6350,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,Z7490,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u114 114),Z4700,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1814 u100 100),Z5568,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2664,Z6795,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z3880,Z7714,(R u71 Z332 71)⟩,⟨Z1079,(R Z5027 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5757 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6900,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),Z4233,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1224,(R Z5172 u114 114),Z1224,Z1224⟩,⟨Z2173,Z6010,Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z7030,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4539,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5334 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2429 109),Z6502,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7324,(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4581,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,Z5375,Z1614,Z1614⟩,⟨(R Z2504 u128 128),(R Z6666 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z247,Z3783,(R Z7566 u52 52),Z247⟩,⟨Z973,Z4921,Z973,Z973⟩,⟨Z1894,Z5615,Z1894,Z1894⟩,⟨Z2751,Z6833,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z368 71),(R Z4099 u114 114),(R Z7806 u52 52),(R u71 Z368 71)⟩,⟨Z1129,Z5069,Z1129,Z1129⟩,⟨Z2024,(R Z5798 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2941 57),Z6947,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,(R Z4292 u114 114),Z599,Z599⟩,⟨(R u121 Z1279 121),Z5204,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7397 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4650 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5401,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z6717,Z2570,Z2570⟩⟩,⟨⟨Z295,Z3826,Z7623,Z295⟩,⟨Z1009,Z4950,Z1009,Z1009⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨Z2825,Z6866,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z4154 u107 107),Z7827,(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5116,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,(R Z5841 u114 114),Z2064,Z2064⟩,⟨Z2965,Z6976,Z2965,Z2965⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4427,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1385 91),Z5263,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u109 Z2326 109),Z6234,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7165 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z7463,(R u65 Z65 65)⟩,⟨Z883,(R Z4680 u114 114),Z883,Z883⟩,⟨Z1756,Z5539,Z1756,Z1756⟩,⟨Z2647,Z6751,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7675,(R u71 Z319 71)⟩,⟨Z1056,(R Z5006 u114 114),Z1056,Z1056⟩,⟨Z1963,Z5736,Z1963,Z1963⟩,⟨Z2863,Z6887,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z479 76),Z4192,(R Z7852 u52 52),(R u76 Z479 76)⟩,⟨Z1208,Z5150,Z1208,Z1208⟩,⟨(R u121 Z2119 121),Z5958,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7014 u52 52),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4459,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5293,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7222,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,Z7506,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4710,Z917,Z917⟩,⟨(R u36 Z1819 36),Z5581,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2701,Z6801,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z336 7),Z3884,(R Z7725 u52 52),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5039,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2907,Z6918,Z2907,Z2907⟩⟩,⟨⟨(R u76 Z573 76),Z4242,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1228,Z5176,Z1228,Z1228⟩,⟨Z2183,Z6026,Z2183,Z2183⟩,⟨(R u63 Z3231 63),Z7046,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4554 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1499 u125 125),Z5342,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,(R Z6526 u52 52),Z2459,Z2459⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,Z7336,(R u65 Z19 65)⟩,⟨Z799,(R Z4594 u107 107),Z799,Z799⟩,⟨(R (R Z1653 u92 92) u94 94),Z5379,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6682 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3789,Z7584,Z269⟩,⟨(R u28 Z981 28),Z4930,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1900,(R Z5621 u107 107),Z1900,Z1900⟩,⟨(R Z2766 u125 125),Z6838,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z387,Z4106,Z7811,Z387⟩,⟨(R u7 Z1139 7),Z5078,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R (R Z5803 u107 107) u114 114),Z2038,Z2038⟩,⟨(R (R u57 Z2948 57) u61 61),Z6953,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u109 Z629 109),Z4299,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1291 28),Z5233,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2247 36),Z6138,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3357,Z7117,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7415,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z5406 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6725,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z302 7),Z3830,(R Z7628 u52 52),(R u7 Z302 7)⟩,⟨(R Z1018 u92 92),Z4976,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5710,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2833 63),(R Z6872 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z450,(R Z4166 u114 114),Z7831,Z450⟩,⟨(R u71 Z1175 71),(R Z5121 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z5848,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6980 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z679,(R Z4436 u107 107),Z679,Z679⟩,⟨(R (R u91 Z1389 91) u92 92),Z5270,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u109 Z2336 109),Z6294,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3425,(R Z7172 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7470,(R u65 Z69 65)⟩,⟨Z892,(R Z4684 u114 114),Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5545 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2652,Z6764,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R Z7687 u52 52),(R u71 Z324 71)⟩,⟨Z1067,Z5014,Z1067,Z1067⟩,⟨Z1969,(R Z5741 u114 114),Z1969,Z1969⟩,⟨Z2874,Z6892,Z2874,Z2874⟩⟩,⟨⟨Z484,Z4211,Z484,Z484⟩,⟨Z1213,Z5154,Z1213,Z1213⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7020 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4514,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5299 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6398,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,Z7231,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3756,(R Z7510 u52 52),(R u76 Z181 76)⟩,⟨(R Z942 u27 27),Z4716,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z1825 36),Z5601,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6811,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z3911,(R Z7732 u52 52),(R u7 Z340 7)⟩,⟨Z1105,(R Z5044 u114 114),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5774 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z6925,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z579 76),Z4261,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1232,(R Z5181 u114 114),Z1232,Z1232⟩,⟨Z2188,Z6042,Z2188,Z2188⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7056,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z774,Z4564,Z774,Z774⟩,⟨(R Z1574 u27 27),Z5347,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6594 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,Z7286,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7293,(R u1 Z4 1)⟩,⟨(R Z783 u12 12),Z4571,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u91 Z1585 91),Z5366,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2485,Z6618,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,Z7533,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z952 91),Z4907,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u36 Z1836 36),Z5606,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4060,(R Z7792 u52 52),(R u71 Z361 71)⟩,⟨Z1118,Z5057,Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2925 u128 128),Z6933,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z4274,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5195,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2200,Z6074,Z2200,Z2200⟩,⟨Z3322,Z7073,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7377,(R u65 Z25 65)⟩,⟨Z804,(R Z4603 u107 107),Z804,Z804⟩,⟨Z1659,(R Z5386 u107 107),Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z6702 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z288,Z3806,Z7607,Z288⟩,⟨Z997,Z4941,Z997,Z997⟩,⟨Z1909,Z5634,Z1909,Z1909⟩,⟨(R u126 Z2800 126),Z6857,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4123,Z7818,(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5084,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2047 36),(R Z5809 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),Z6958,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4308,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5241 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),Z6166,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7433,(R u1 Z41 1)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨(R u36 Z1714 36),Z5413,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2637 u52 52),Z6734,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3839,(R Z7641 u52 52),(R u7 Z309 7)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨(R u63 Z2843 63),(R Z6879 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z466 u12 12),Z4176,(R Z7842 u52 52),(R Z466 u12 12)⟩,⟨Z1197,Z5141,Z1197,Z1197⟩,⟨(R Z2082 u100 100),(R Z5857 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6987,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4446 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1405 28),Z5275,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6334,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3445,(R Z7200 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7484 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z4694,Z907,Z907⟩,⟨Z1791,(R Z5556 u107 107),Z1791,Z1791⟩,⟨Z2661,Z6786,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z3877,Z7707,(R u71 Z329 71)⟩,⟨Z1075,(R (R Z5023 u107 107) u114 114),Z1075,Z1075⟩,⟨Z1975,(R Z5754 u107 107),Z1975,Z1975⟩,⟨Z2888,Z6897,Z2888,Z2888⟩⟩,⟨⟨(R Z515 u12 12),Z4227,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1221,(R Z5161 u107 107),Z1221,Z1221⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3121 u92 92),Z7026,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4532 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,Z5308,Z1485,Z1485⟩,⟨(R u63 Z2418 63),Z6474,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3500,Z7247,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7303,(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4576,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨Z2498,Z6638,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R Z7544 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z970,(R Z4915 u114 114),Z970,Z970⟩,⟨(R (R u36 Z1844 36) u52 52),Z5612,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2746,Z6828,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z365 71),Z4095,(R Z7801 u52 52),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),(R Z5064 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z5786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2930 u128 128),Z6940,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4286,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5201,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,(R Z6094 u52 52),Z2212,Z2212⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,Z7388,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4614 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6714,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z3823,Z7615,Z292⟩,⟨Z1003,(R Z4946 u114 114),Z1003,Z1003⟩,⟨Z1924,(R Z5640 u114 114),Z1924,Z1924⟩,⟨(R u126 Z2813 126),(R Z6861 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4140,Z7824,(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5108,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z5838 u114 114),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6971,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4412,Z654,Z654⟩,⟨(R u91 Z1379 91),Z5258,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u76 Z2284 76),Z6214,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,(R Z7156 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,Z7443,(R u65 Z62 65)⟩,⟨Z877,(R Z4676 u114 114),Z877,Z877⟩,⟨(R u36 Z1727 36),Z5517,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2643,(R Z6746 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R Z7671 u52 52),(R u7 Z316 7)⟩,⟨Z1050,Z4988,Z1050,Z1050⟩,⟨Z1959,(R Z5723 u107 107),Z1959,Z1959⟩,⟨Z2855,Z6884,Z2855,Z2855⟩⟩,⟨⟨Z476,Z4182,Z7847,Z476⟩,⟨Z1205,Z5145,Z1205,Z1205⟩,⟨(R u57 Z2093 57),Z5866,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7003,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z705,Z4450,Z705,Z705⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5282 u107 107),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6358,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3454,Z7215,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,Z7495,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u114 114),Z4702,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5574 u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2665,Z6798,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3881,(R Z7716 u52 52),(R u71 Z333 71)⟩,⟨Z1082,(R Z5036 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5758 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6910,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4235,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1225,Z5173,Z1225,Z1225⟩,⟨Z2175,Z6014,Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z7031,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4542,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5336,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z6506,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3506,Z7267,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,Z7326,(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4582,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u28 Z1623 28),(R Z5376 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2505 u128 128),Z6673,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z265,Z3784,(R Z7576 u52 52),Z265⟩,⟨(R u28 Z975 28),Z4924,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1895 u45 45),(R Z5618 u107 107),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2758,Z6834,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),(R Z4100 u114 114),Z7808,(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5071,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5799 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6950,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z602,Z4294,Z602,Z602⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7399,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4651 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5403 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6718,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z296,Z3827,Z7624,Z296⟩,⟨Z1012,Z4972,Z1012,Z1012⟩,⟨Z1937,Z5648,Z1937,Z1937⟩,⟨Z2826,(R Z6867 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z436,(R Z4156 u107 107),(R Z7828 u52 52),Z436⟩,⟨(R u71 Z1171 71),Z5117,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z5843,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6977,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4430,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1386 91),Z5264,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 Z2328 109),Z6262,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,Z7166,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,Z7464,(R u65 Z66 65)⟩,⟨Z884,(R Z4681 u114 114),Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z5540,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2648,Z6752,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R Z7683 u52 52),(R u71 Z320 71)⟩,⟨Z1058,Z5008,Z1058,Z1058⟩,⟨Z1965,(R Z5738 u114 114),Z1965,Z1965⟩,⟨Z2864,Z6888,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z480 76),Z4199,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1209,(R Z5151 u114 114),Z1209,Z1209⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5962,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7016,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4461,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5294,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2390 126),Z6382,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R Z7225 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7507,Z141⟩,⟨(R Z938 u27 27),Z4711,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u36 Z1820 36),Z5582,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2710,(R Z6804 u52 52),Z2710,Z2710⟩⟩,⟨⟨(R u7 Z337 7),Z3885,Z7726,(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5040,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5770,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,Z6919,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z574 76),Z4243,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1229,(R Z5178 u114 114),Z1229,Z1229⟩,⟨Z2185,Z6029,Z2185,Z2185⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7052,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4556 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5343 u107 107),Z1553,Z1553⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,⟨Z3524,Z7275,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,Z7337,(R u65 Z20 65)⟩,⟨Z800,(R Z4596 u107 107),Z800,Z800⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5380,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6686,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3791,Z7585,Z270⟩,⟨Z982,(R Z4931 u114 114),Z982,Z982⟩,⟨(R u109 Z1902 109),(R Z5622 u107 107),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2767 u125 125),Z6848,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4107,Z7812,(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5079 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2041 36),(R (R Z5804 u107 107) u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2949 121),Z6954,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,Z4302,Z631,Z631⟩,⟨(R u28 Z1302 28),Z5236,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z6142,Z2248,Z2248⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7417,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5408,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6726,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3831,(R Z7632 u52 52),(R u7 Z304 7)⟩,⟨Z1019,Z4977,Z1019,Z1019⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5711 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2834 63),Z6874,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z457,(R Z4167 u114 114),(R Z7832 u52 52),Z457⟩,⟨Z1182,Z5122,Z1182,Z1182⟩,⟨(R Z2077 u100 100),Z5850,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6981,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,Z4441,Z680,Z680⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5271 u114 114),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u109 Z2339 109),Z6306,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3427,Z7175,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7471,(R u65 Z70 65)⟩,⟨Z895,(R Z4685 u114 114),Z895,Z895⟩,⟨(R Z1763 u114 114),Z5547,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2656,Z6766,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z3873,Z7700,(R u71 Z325 71)⟩,⟨Z1070,(R Z5015 u114 114),Z1070,Z1070⟩,⟨Z1971,Z5744,Z1971,Z1971⟩,⟨(R Z2875 u127 127),Z6893,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z485,Z4214,Z485,Z485⟩,⟨Z1215,Z5155,Z1215,Z1215⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨Z3105,Z7021,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z722 7),(R Z4518 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5301 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3488,Z7237,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3757,Z7514,(R u76 Z184 76)⟩,⟨(R Z943 u27 27),Z4722,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z1827 36),(R Z5602 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6812,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z341 7),Z3947,Z7769,(R u7 Z341 7)⟩,⟨Z1106,(R Z5045 u114 114),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5775 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2916,Z6926,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z581 76),Z4262,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1233,Z5184,Z1233,Z1233⟩,⟨Z2190,Z6046,Z2190,Z2190⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R Z779 u12 12),(R Z4566 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u91 Z1580 91),Z5348,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6602,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3533,Z7287,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7294,(R u1 Z5 1)⟩,⟨(R Z784 u12 12),Z4572,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u91 Z1590 91),(R Z5367 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2487,(R Z6622 u52 52),Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,Z7539,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z958 91),Z4908,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5608 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6823,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4086 u107 107),Z7793,(R u71 Z362 71)⟩,⟨Z1121,Z5060,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u128 128),Z6934,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4276,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1268 121),Z5197,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2202,Z6082,Z2202,Z2202⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7378,(R u65 Z26 65)⟩,⟨Z808,(R Z4608 u107 107),Z808,Z808⟩,⟨(R u1 Z1663 1),(R Z5387 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z6709 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z3808,Z7608,Z289⟩,⟨Z999,Z4942,Z999,Z999⟩,⟨(R u109 Z1911 109),Z5636,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2806 126),Z6858,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4124,(R Z7821 u52 52),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5085,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2048 36),(R Z5811 u107 107),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2956 121),Z6963,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,Z4394,Z646,Z646⟩,⟨(R Z1339 u94 94),Z5242,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2259 36),Z6174,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7435,(R u1 Z42 1)⟩,⟨Z864,Z4668,Z864,Z864⟩,⟨(R u36 Z1723 36),Z5415,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2638 u52 52),Z6737,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3840,Z7661,(R u7 Z312 7)⟩,⟨Z1032,(R Z4985 u114 114),Z1032,Z1032⟩,⟨Z1954,(R Z5718 u107 107),Z1954,Z1954⟩,⟨Z2848,Z6880,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z467 76),Z4178,Z7843,(R u76 Z467 76)⟩,⟨Z1200,(R Z5142 u114 114),Z1200,Z1200⟩,⟨Z2083,(R Z5858 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6988,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4447 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1407 28),(R Z5278 u107 107),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6338,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3449,Z7201,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,Z7485,(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4695,Z911,Z911⟩,⟨Z1803,(R Z5557 u107 107),Z1803,Z1803⟩,⟨Z2662,Z6788,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z3878,Z7708,(R u71 Z330 71)⟩,⟨Z1076,(R Z5024 u107 107),Z1076,Z1076⟩,⟨Z1976,(R (R Z5755 u107 107) u114 114),Z1976,Z1976⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6898,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4231 u114 114),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1222,(R Z5162 u107 107),Z1222,Z1222⟩,⟨(R Z2162 u46 46),Z6002,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7027,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4534,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,Z5310,Z1487,Z1487⟩,⟨(R u63 Z2420 63),Z6478,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3501,Z7260,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,Z7308,(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z4578,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u28 Z1611 28),Z5371,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2501 u128 128),(R Z6646 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R Z7550 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,Z4917,Z971,Z971⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨Z2748,Z6831,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z366 71),Z4096,Z7802,(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),Z5066,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5796 u107 107) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6942,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4290 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5202 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2213,Z6098,Z2213,Z2213⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,Z7392,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4616 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3824,(R Z7616 u52 52),Z293⟩,⟨Z1006,Z4947,Z1006,Z1006⟩,⟨Z1925,(R Z5641 u114 114),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6864,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4150,(R Z7825 u52 52),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5111,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z5839 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4414,Z657,Z657⟩,⟨(R u91 Z1381 91),Z5261,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u76 Z2287 76),Z6218,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3390,Z7157,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7457,(R u65 Z63 65)⟩,⟨Z879,(R Z4678 u114 114),Z879,Z879⟩,⟨Z1729,Z5519,Z1729,Z1729⟩,⟨Z2645,Z6748,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3860,Z7672,(R u7 Z317 7)⟩,⟨Z1051,Z4989,Z1051,Z1051⟩,⟨Z1961,(R Z5732 u114 114),Z1961,Z1961⟩,⟨Z2857,Z6885,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z477 76),Z4183,(R Z7848 u52 52),(R u76 Z477 76)⟩,⟨Z1206,Z5146,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5869,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4454,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5283 u107 107),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6366,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,Z7496,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u114 114),Z4703,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5575 u114 114),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2697,Z6799,Z2697,Z2697⟩⟩,⟨⟨Z334,Z3882,Z7717,Z334⟩,⟨Z1088,Z5037,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5759 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6913,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4239,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1226,Z5174,Z1226,Z1226⟩,⟨Z2177,Z6018,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z7032 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4546,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5338,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6514,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3509,Z7268,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,Z7327,(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4583,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5377,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u128 128),Z6674,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z267,Z3786,Z7582,Z267⟩,⟨Z976,Z4926,Z976,Z976⟩,⟨(R Z1897 u45 45),(R (R Z5619 u107 107) u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2761,Z6835,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4102,Z7809,(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5075,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2035 36),(R Z5800 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2946 57),Z6951,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4295,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1288,Z5225,Z1288,Z1288⟩,⟨(R u36 Z2244 36),Z6126,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7405,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4652 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5404 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6719,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z297,Z3828,(R Z7625 u52 52),Z297⟩,⟨Z1015,(R Z4973 u114 114),Z1015,Z1015⟩,⟨(R (R Z1945 u46 46) u54 54),Z5650,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2827 63),Z6869,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z440,Z4162,Z7829,Z440⟩,⟨(R u71 Z1172 71),(R Z5118 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5845,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6978,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4432,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1387 91),Z5266,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2330 109),Z6278,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3422,(R Z7168 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7465,(R u65 Z67 65)⟩,⟨Z885,(R Z4682 u114 114),Z885,Z885⟩,⟨(R Z1760 u100 100),(R Z5542 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,Z6757,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3864,Z7684,(R u71 Z321 71)⟩,⟨Z1060,Z5010,Z1060,Z1060⟩,⟨Z1966,(R Z5739 u114 114),Z1966,Z1966⟩,⟨(R Z2872 u127 127),Z6889,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4203,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1210,Z5152,Z1210,Z1210⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5966,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6386,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z7226,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3722,Z7508,(R u36 Z160 36)⟩,⟨Z940,Z4712,Z940,Z940⟩,⟨(R u36 Z1822 36),Z5598,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6807,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z338 7),Z3886,(R Z7728 u52 52),(R u7 Z338 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5042 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2910,Z6920,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z576 76),Z4244,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1230,(R Z5179 u114 114),Z1230,Z1230⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7054,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨(R u63 Z1557 63),Z5345,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2463,Z6582,Z2463,Z2463⟩,⟨Z3527,Z7277,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7338,(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R (R Z4598 u107 107) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5383 u107 107),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6690,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z284,Z3801,(R Z7586 u52 52),Z284⟩,⟨(R u28 Z984 28),Z4932,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,(R Z5623 u107 107),Z1903,Z1903⟩,⟨(R Z2769 u125 125),Z6849,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4112,(R Z7813 u52 52),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5081,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2042 36),(R (R Z5805 u107 107) u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2951 121),Z6955,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4303,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1313 u30 30),Z5237,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u36 Z2250 36),Z6150,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3373,Z7121,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7418,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4659,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5409,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6727,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3832,Z7634,(R u7 Z305 7)⟩,⟨(R Z1020 u92 92),Z4980,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5712,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 Z2836 63),Z6875,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z459,(R Z4168 u114 114),(R Z7835 u52 52),Z459⟩,⟨Z1191,Z5123,Z1191,Z1191⟩,⟨(R Z2078 u100 100),(R Z5853 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6983,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z683,Z4442,Z683,Z683⟩,⟨(R (R u91 Z1391 91) u92 92),Z5272,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6318,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3428,Z7189,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,Z7473,(R u65 Z71 65)⟩,⟨Z901,(R Z4686 u114 114),Z901,Z901⟩,⟨(R (R Z1764 u100 100) u114 114),Z5548,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2657,Z6767,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z3874,Z7701,(R u71 Z326 71)⟩,⟨Z1072,Z5017,Z1072,Z1072⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨(R Z2876 u127 127),Z6894,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨Z1217,(R Z5158 u107 107),Z1217,Z1217⟩,⟨(R Z2157 u46 46),Z5982,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3118 u128 128),Z7022,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4528,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5303,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),Z6430,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3758,Z7516,(R Z190 u100 100)⟩,⟨(R u91 Z945 91),Z4724,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u36 Z1829 36),Z5603,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6813,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3951 u114 114),Z7771,(R u7 Z342 7)⟩,⟨Z1108,Z5047,Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5776 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2917,Z6928,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z583 76),Z4264,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1234,Z5185,Z1234,Z1234⟩,⟨Z2191,Z6050,Z2191,Z2191⟩,⟨Z3318,Z7068,Z3318,Z3318⟩⟩,⟨⟨(R Z780 u12 12),(R Z4567 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,Z5350,Z1581,Z1581⟩,⟨(R (R Z2478 u46 46) u64 64),Z6606,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,(R Z7288 u52 52),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7295,(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z4574,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u91 Z1591 91),Z5368,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2489,Z6626,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,Z7541,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z961 91),(R Z4912 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5610,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6825,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4093,Z7798,(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),Z5062,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z5783,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u128 128),Z6938,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4278 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1270 121),Z5198,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6086,Z2207,Z2207⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7382,(R u65 Z27 65)⟩,⟨Z811,(R Z4610 u107 107),Z811,Z811⟩,⟨(R u1 Z1666 1),(R Z5388 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6710 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3809,Z7613,Z290⟩,⟨Z1000,(R Z4943 u107 107),Z1000,Z1000⟩,⟨(R u109 Z1914 109),(R Z5638 u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2807 126),Z6859,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4128,Z7822,(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5086,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2049 36),(R Z5812 u107 107),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R Z4399 u114 114),Z652,Z652⟩,⟨(R (R Z1340 u92 92) u94 94),Z5243,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2280,Z6178,Z2280,Z2280⟩,⟨Z3385,Z7153,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,Z7437,(R u1 Z43 1)⟩,⟨Z873,(R Z4674 u114 114),Z873,Z873⟩,⟨(R u36 Z1724 36),Z5511,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2639,Z6740,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z314 7),Z3854,Z7663,(R u7 Z314 7)⟩,⟨Z1044,Z4986,Z1044,Z1044⟩,⟨Z1956,(R (R Z5719 u107 107) u114 114),Z1956,Z1956⟩,⟨Z2852,(R Z6881 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z469 76),Z4179,(R Z7844 u52 52),(R u76 Z469 76)⟩,⟨Z1203,Z5143,Z1203,Z1203⟩,⟨(R u57 Z2086 57),(R Z5860 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6990 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4448 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1409 28),(R (R Z5279 u107 107) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6342 u52 52),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3451,Z7207,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R Z7488 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z912 u114 114),Z4698,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5566 u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2663,Z6793,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),Z3879,Z7713,(R u71 Z331 71)⟩,⟨Z1077,(R Z5025 u107 107),Z1077,Z1077⟩,⟨Z1977,(R Z5756 u107 107),Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6899 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4232 u114 114),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1223,(R Z5163 u107 107),Z1223,Z1223⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7029 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4535,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,(R Z5331 u107 107),Z1490,Z1490⟩,⟨(R Z2423 u45 45),(R Z6486 u52 52),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z7314,(R u1 Z14 1)⟩,⟨Z794,Z4580,Z794,Z794⟩,⟨(R u28 Z1612 28),(R Z5373 u107 107),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2503 u128 128),Z6654,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R Z7559 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z972 28),Z4919,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1893 u45 45),Z5614,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2749,Z6832,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z367 71),(R Z4098 u114 114),Z7804,(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),(R Z5067 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5797 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z6944 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4291 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5203,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2214,Z6110,Z2214,Z2214⟩,⟨Z3341,(R Z7093 u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R Z7393 u52 52),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R Z4649 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u114 114),Z6716,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z294,Z3825,(R Z7621 u52 52),Z294⟩,⟨Z1008,Z4948,Z1008,Z1008⟩,⟨Z1928,Z5643,Z1928,Z1928⟩,⟨(R Z2821 u114 114),Z6865,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4152,Z7826,(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5113,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R Z5840 u114 114),Z2059,Z2059⟩,⟨(R (R u121 Z2964 121) u125 125),Z6975,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,Z4425,Z663,Z663⟩,⟨(R u91 Z1384 91),(R Z5262 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6226 u52 52),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3412,Z7164,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z7461,(R u65 Z64 65)⟩,⟨Z882,(R Z4679 u114 114),Z882,Z882⟩,⟨Z1743,Z5532,Z1743,Z1743⟩,⟨Z2646,Z6749,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7673,(R u71 Z318 71)⟩,⟨Z1054,Z5005,Z1054,Z1054⟩,⟨Z1962,Z5734,Z1962,Z1962⟩,⟨Z2858,Z6886,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z478 76),Z4184,(R Z7851 u52 52),(R u76 Z478 76)⟩,⟨Z1207,(R Z5148 u107 107),Z1207,Z1207⟩,⟨(R u121 Z2117 121),Z5954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7012,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4458,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5292 u114 114),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R Z7499 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z916 u114 114),Z4704,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1817 u107 107),Z5579,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2699,Z6800,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z335 7),Z3883,(R Z7721 u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5038,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5768 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2905,Z6916,Z2905,Z2905⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4240,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1227,Z5175,Z1227,Z1227⟩,⟨Z2180,(R Z6022 u52 52),Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7036 u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4548,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5341,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z6518,Z2454,Z2454⟩,⟨Z3517,Z7273,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,Z7335,(R u1 Z18 1)⟩,⟨Z798,Z4584,Z798,Z798⟩,⟨Z1640,Z5378,Z1640,Z1640⟩,⟨Z2507,Z6678,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3787,Z7583,Z268⟩,⟨(R u28 Z978 28),Z4927,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u109 Z1899 109),(R Z5620 u107 107),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2764,(R Z6837 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z386,Z4103,(R Z7810 u52 52),Z386⟩,⟨(R u7 Z1137 7),Z5077,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2036 36),(R (R Z5802 u107 107) u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2947 57),Z6952,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,Z4298,Z628,Z628⟩,⟨(R u28 Z1290 28),(R Z5229 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6134,Z2245,Z2245⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7409 u52 52),Z35⟩,⟨(R u65 Z847 65),Z4654,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5405 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z6723,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z298,Z3829,Z7627,Z298⟩,⟨(R Z1017 u92 92),Z4975,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1946 u46 46),(R Z5708 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 Z2830 63),Z6870,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z446,(R Z4165 u114 114),(R Z7830 u52 52),Z446⟩,⟨(R u71 Z1174 71),Z5120,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z5847,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6979,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4434 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5268 u107 107),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R u109 Z2334 109),(R Z6286 u52 52),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3424,Z7169,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,Z7469,(R u65 Z68 65)⟩,⟨Z891,(R Z4683 u114 114),Z891,Z891⟩,⟨(R (R Z1761 u100 100) u114 114),Z5544,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2651,Z6761,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R Z7685 u52 52),(R u71 Z322 71)⟩,⟨Z1064,(R Z5012 u107 107),Z1064,Z1064⟩,⟨Z1968,(R Z5740 u114 114),Z1968,Z1968⟩,⟨(R Z2873 u127 127),Z6890,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4204,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1212,Z5153,Z1212,Z1212⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R u28 Z3081 28),Z7018,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z719 7),Z4464,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,(R Z5298 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z6394 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z7227,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3750,Z7509,(R Z162 u12 12)⟩,⟨(R Z941 u27 27),Z4714,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u36 Z1823 36),(R Z5599 u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2714 u114 114),Z6810,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u7 Z339 7),Z3899,Z7729,(R u7 Z339 7)⟩,⟨Z1103,(R Z5043 u114 114),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2911,Z6924,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z577 76),Z4248,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1231,(R Z5180 u114 114),Z1231,Z1231⟩,⟨Z2187,Z6038,Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7055,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z762,Z4563,Z762,Z762⟩,⟨(R u63 Z1563 63),(R Z5346 u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2472,Z6586,Z2472,Z2472⟩,⟨Z3530,Z7283,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7351 u52 52),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R (R Z4600 u107 107) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5384 u107 107) u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),(R Z6694 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z286,Z3803,Z7599,Z286⟩,⟨(R u28 Z987 28),Z4933,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1905 109),(R Z5632 u114 114),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2770 u125 125),Z6851,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4114,Z7814,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z5082 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,(R Z5807 u107 107),Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z6956,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z635 109),Z4304,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1322,(R Z5238 u107 107),Z1322,Z1322⟩,⟨(R u36 Z2253 36),Z6154,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3375,(R Z7126 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7423,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4660,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5410,Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6732,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3833,Z7636,(R u7 Z306 7)⟩,⟨(R Z1021 u92 92),Z4981,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨(R u63 Z2840 63),(R Z6876 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z460,Z4170,(R Z7838 u52 52),Z460⟩,⟨Z1193,Z5125,Z1193,Z1193⟩,⟨(R Z2079 u100 100),(R Z5854 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6985,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z689,Z4443,Z689,Z689⟩,⟨(R (R u91 Z1392 91) u92 92),Z5273,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6322,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z7479,Z87⟩,⟨Z902,(R Z4687 u114 114),Z902,Z902⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨Z2658,Z6780,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R Z7703 u52 52),(R u71 Z327 71)⟩,⟨Z1073,Z5019,Z1073,Z1073⟩,⟨Z1973,Z5748,Z1973,Z1973⟩,⟨(R Z2877 u127 127),Z6895,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z493,Z4216,Z493,Z493⟩,⟨Z1219,(R (R Z5159 u107 107) u114 114),Z1219,Z1219⟩,⟨(R Z2159 u46 46),Z5986,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7024,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4530 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5305,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2409 63),Z6434,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3493,Z7243,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z7518,Z194⟩,⟨Z947,Z4904,Z947,Z947⟩,⟨(R u36 Z1831 36),Z5604,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z6814,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z3955,Z7777,(R u7 Z343 7)⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5777 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2920,Z6931,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z585 76),Z4270,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1235,Z5188,Z1235,Z1235⟩,⟨Z2194,Z6066,Z2194,Z2194⟩,⟨Z3319,Z7069,Z3319,Z3319⟩⟩,⟨⟨(R Z781 u12 12),(R Z4568 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1582,Z5363,Z1582,Z1582⟩,⟨(R Z2479 u64 64),Z6610,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42371 ok42371)
