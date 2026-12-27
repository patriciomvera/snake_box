import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837761898996252712) (lf 6125012663782550487052) (lf 155653)) (node (lf 8412526037914533249156) (lf 8412526031313100505116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829174317131) (lf 7896071256936496496698) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 1103496267310956556) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 1080962874132037643) (lf 936830093333495828) (lf 1400971)) (node (lf 1351106279510458380) (lf 85770363551772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 963875881829974080) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 138002265882656) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 1035940071326973963) (lf 747687705076613156) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 9150593959243499175976) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087627) (lf 1026937269984641108) (lf 6376087627) (lf 6376087627)) (node (lf 3162411) (lf 1130511271360757822) (lf 3162411) (lf 3162411))) (node (node (lf 10537304204) (lf 1035951066443415563) (lf 7674737355146901635140) (lf 10537304204)) (node (lf 4765294659) (lf 94566456573996) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 123153758896224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391851) (lf 693629111553441800) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1116985074618007563) (lf 7453223273088327909388) (lf 1204363)) (node (lf 57727112241189) (lf 7896071240443822080028) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 8855392020763685584954) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 1130525562193559572) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7527046286980775231620) (lf 102260621656071) (lf 7010528442413815775254) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 8412526037910170271784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070629994644) (lf 1026926276613275712) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1720444884026638398) (lf 1130514568150859812) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670533) (lf 1035944469373550603) (lf 7305766428382346068006) (lf 117108525670533)) (node (lf 991297) (lf 810742496966901804) (lf 991297) (lf 991297)) (node (lf 630813) (lf 1026937271729553492) (lf 630813) (lf 630813)) (node (lf 3391797) (lf 134703328591940) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 1117018061242564708) (lf 8191291228506517274698) (lf 14966579351)) (node (lf 6778626117) (lf 864790092957876276) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941383) (lf 1103458883646619656) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473779) (lf 7453232278088559411208) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 7969849200743446724620) (lf 9463472261)) (node (lf 7046766601) (lf 954848888949997596) (lf 7046766601) (lf 7046766601)) (node (lf 1062963875027697860) (lf 1026922978078392378) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023669) (lf 1130512368188047382) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 102263910547514) (lf 6272640667264605274138) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 8265006128515753967656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118211661586583) (lf 8855392030659290234956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 14496743572) (lf 1035945568885194763) (lf 792726999885283370) (lf 14496743572)) (node (lf 105015911211163) (lf 918828888023990316) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340830) (lf 9150611998930776129622) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 134703731245130) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1117024657037197323) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 1103490769484300296) (lf 8121032807) (lf 8121032807)) (node (lf 3539327) (lf 882780300735184904) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1071933684510949388) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8486511165991677591580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 918839885556187200) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 1130514567479771162) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1080969473014235200) (lf 972867685371379744) (lf 1204243)) (node (lf 1080969475564863656) (lf 954855487093506088) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510288981) (lf 1008918475173527628) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 1130517867088445482) (lf 3244315) (lf 3244315))) (node (node (lf 6862900449933387776138) (lf 126453166162010) (lf 7305793463174249873470) (lf 6862900449933387776138)) (node (lf 105565935583390) (lf 963864885371519020) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 131948912394330) (lf 6913040483) (lf 6913040483)) (node (lf 3178845) (lf 6124949611188743929864) (lf 3178845) (lf 3178845))) (node (node (lf 125905424130211) (lf 9150341751067296202780) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973270537) (lf 8855446060660679245876) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 1130485979237498892) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1008892087498440732) (lf 6124985642184786214924) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 548883) (lf 963862688562855976) (lf 747674506507845644) (lf 548883)) (node (lf 2751782947) (lf 9150395794262824747036) (lf 2751782947) (lf 2751782947)) (node (lf 58829979639883) (lf 8486367067296275890234) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 137998105378828) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 1116991672963498036) (lf 6125012669280108625942) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 7084324435803647606824) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1080969471202115648) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 16442523680) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12147925139) (lf 1117004866834595916) (lf 792723701350400036) (lf 12147925139)) (node (lf 1098977826827436180) (lf 9150611973642008690728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905947) (lf 1117009263874228308) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 1130522266477199422) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 7969930296323065118788) (lf 4228128799)) (node (lf 13624713411) (lf 837768493851426868) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8855473108646722584676) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 765686706262507528) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 810742500255236140) (lf 7453232280287582666764) (lf 1597587)) (node (lf 2751782921) (lf 8486367050803601473564) (lf 2751782921) (lf 2751782921)) (node (lf 5436448837) (lf 8265105217603160948794) (lf 5436448837) (lf 5436448837)) (node (lf 132507192107185) (lf 1130488178931875862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385035) (lf 1008908577555300359) (lf 855766399552307222) (lf 385035)) (node (lf 4228259887) (lf 9150395800859894513704) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1035933475868033088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1130525563267301412) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 1080980468130512980) (lf 7305793449980110340134) (lf 1237015)) (node (lf 8120606761) (lf 837764095804915756) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 1035944470984310868) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 1103496271203270726) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 1080990361923141643) (lf 8781650092559614853200) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 918833287144243252) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 1130488177992351752) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 7010528434717234380808) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 8781532961585907662860) (lf 10000375941)) (node (lf 97318121808009) (lf 8855392004271011168284) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027648652) (lf 1035930177333149754) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 134700241584150) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 963875879145439243) (lf 7010528444612839030810) (lf 3288473609)) (node (lf 91882494649641645356941328) (lf 8855301938875533361192) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8191327264458147414166) (lf 9150548943038434689100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 1130525563401519142) (lf 3162383) (lf 3162383))) (node (node (lf 50029859676187) (lf 1117010364392734806) (lf 7969849217236121141290) (lf 50029859676187)) (node (lf 1126002723126591642) (lf 918828889097732140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338081) (lf 1035951066443415642) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 134704133898320) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 136348502573176) (lf 15235080355) (lf 15235080355)) (node (lf 117661100425350) (lf 9150548929844295155764) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584161893) (lf 1103496267042521096) (lf 7584161893) (lf 7584161893)) (node (lf 774704907143184412) (lf 891787499989942280) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2751602697) (lf 963869285632622644) (lf 6272586620770541846548) (lf 2751602697)) (node (lf 102815948431523) (lf 1008892086894460956) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298487312) (lf 8412670166292385923136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 137999044902938) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570256915) (lf 105561572507659) (lf 855777391849848864) (lf 5570256915)) (node (lf 1466419) (lf 963862685274521640) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 1026932873683042380) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244321) (lf 138000118644778) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 9329000538) (lf 8781532989073698357310) (lf 837756402512576650)) (node (lf 12819316894) (lf 94565114265644) (lf 12819316894) (lf 12819316894)) (node (lf 15369789635) (lf 131949851967578) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 7453115184498247565320) (lf 3375461) (lf 3375461))) (node (node (lf 99517413531813) (lf 774704903854850076) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436383241) (lf 9150611980239078457396) (lf 5436383241) (lf 5436383241)) (node (lf 16175177901) (lf 137998104789004) (lf 16175177901) (lf 16175177901)) (node (lf 1035913683047514123) (lf 7231790286609372577804) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1138821) (lf 1026913080728420363) (lf 891789696731185164) (lf 1138821)) (node (lf 92370185240710) (lf 837755298638151708) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291233317385855918090) (lf 864793391492759610) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16108085478) (lf 137998641659924) (lf 16108085478) (lf 16108085478))) (node (node (lf 112710479126669) (lf 864793387331960839) (lf 7010501420816051503126) (lf 112710479126669)) (node (lf 130303739125901) (lf 8412490009113151242280) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 8486511185782886891584) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1130494776941264932) (lf 2056379) (lf 2056379))) (node (node (lf 117110136283283) (lf 112159515197516) (lf 999889284209819684) (lf 117110136283283)) (node (lf 319511) (lf 1116985074618548264) (lf 319511) (lf 319511)) (node (lf 745557) (lf 1008922871877861460) (lf 745557) (lf 745557)) (node (lf 3457325) (lf 1103490773510832196) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 123153758814219) (lf 1071964470836527172) (lf 6375596059)) (node (lf 14161600707) (lf 7896071253637961613364) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1117018060370149476) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 6125057697579801018376) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 7453250294686092181516) (lf 872488965)) (node (lf 26940786647049) (lf 864776898818342940) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 1080966172667232314) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507124990128) (lf 1103473178237517846) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 102261695397895) (lf 891795196571336726) (lf 1187979)) (node (lf 7449468971) (lf 8264979106917989695528) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1130496976098770982) (lf 3318163) (lf 3318163))) (node (node (lf 14429708439) (lf 116557561708628) (lf 891803992664358950) (lf 14429708439)) (node (lf 34638576050203) (lf 864785692495446060) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 9150666041026793046100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 1130525565549002822) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225552) (lf 126452897923174) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 7896161325630509187124) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 1130493675550572552) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3219847) (lf 792708308187611144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 94567329153068) (lf 7674755338759085572108) (lf 13221666949)) (node (lf 96768366002312) (lf 9150548916650155622428) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449747535) (lf 1116994970625966138) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 137999044313114) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1008911876090232843) (lf 7305766421785276301338) (lf 5436219409)) (node (lf 106114751766673) (lf 918826689000734760) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 1080976068271882316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 1130534359494672422) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 117657073336406) (lf 882798992432857130) (lf 50031738740763)) (node (lf 69823350956091) (lf 8265096202707324796972) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 123153758814298) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 1130534362850115672) (lf 3195211) (lf 3195211))) (node (node (lf 29140078370853) (lf 7084306414808068325404) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 1035926877187555380) (lf 5436399685) (lf 5436399685)) (node (lf 7047258153) (lf 1103503963624030216) (lf 7047258153) (lf 7047258153)) (node (lf 864776894657298443) (lf 936823496263729160) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 756683911430455428) (lf 1008905279020367883) (lf 81370840039444) (lf 756683911430455428)) (node (lf 102266058326154) (lf 9150611967044938924060) (lf 102266058326154) (lf 102266058326154)) (node (lf 132506252353681) (lf 9150539929242110165056) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 137999849668640) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 963882476215304203) (lf 936859778536783904) (lf 14161191059)) (node (lf 12550840499) (lf 1026913080728829992) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 9150666036628746534988) (lf 15101272279) (lf 15101272279)) (node (lf 3260709) (lf 1130514568956166192) (lf 3260709) (lf 3260709))) (node (node (lf 2214830107) (lf 136348502523994) (lf 891817186803892286) (lf 2214830107)) (node (lf 35738356162593) (lf 1008900881645305900) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 675614713043927048) (lf 3539301) (lf 3539301))) (node (node (lf 125905424130181) (lf 8855211860285916020764) (lf 125905424130181) (lf 125905424130181)) (node (lf 7047159889) (lf 9150620987438333214772) (lf 7047159889) (lf 7047159889)) (node (lf 1080994217999302828) (lf 1130496974353940492) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1116978478555529244) (lf 7969660049559096819724) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1138823) (lf 92366090600459) (lf 76972793528332) (lf 1138823)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 13624688778) (lf 918836587021303866) (lf 13624688778) (lf 13624688778)) (node (lf 1974385) (lf 1130507970007253012) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 918836583665713163) (lf 7305658333195195957270) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 7822230227550390878248) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 8486529200181396406336) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 1103489671851704356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12147925125) (lf 1008922874092453972) (lf 765703203097755686) (lf 12147925125)) (node (lf 532533) (lf 1116985075021316136) (lf 532533) (lf 532533)) (node (lf 794701) (lf 8486529211176512684116) (lf 794701) (lf 794701)) (node (lf 3244337) (lf 1103500669115629636) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 1080989263955099748) (lf 936857581124190278) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8486367063997741006900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1117019159881777254) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3482023) (lf 6272640657369000624136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 94564040146955) (lf 7010555458514021908492) (lf 1409392645)) (node (lf 57727112224777) (lf 8486421093999130017820) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 8855446063959214129210) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 1103486372377247766) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 1080966174479351866) (lf 747682203089240090) (lf 1302663)) (node (lf 1450033) (lf 7527136365566029725736) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 8265096220299510841420) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 1103489671985922086) (lf 3211529) (lf 3211529))) (node (node (lf 14563860617) (lf 1008923973335646294) (lf 972868785957175334) (lf 14563860617)) (node (lf 1414164371814563866) (lf 9150449846254446313516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162911) (lf 117654858448982) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 1130534361642156102) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 136347495776267) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 8855392017465150701620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274597) (lf 1130500272620437512) (lf 7047274597) (lf 7047274597)) (node (lf 3408255) (lf 8781505937789120135176) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 864790088797028363) (lf 8781559983183671934988) (lf 319495)) (node (lf 58827026571307) (lf 1080949679992815644) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 8265060184905422045248) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1130500273828397082) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1035933476740448320) (lf 7674755346455666966554) (lf 11879456905)) (node (lf 132504104607913) (lf 7896161319033439420456) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426882133) (lf 8486511192379956658252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 1130511270018580522) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 125351037190155) (lf 7453340386469849055280) (lf 85232590957989897477251082)) (node (lf 69823216705583) (lf 954857687458938924) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101313232) (lf 126450951569498) (lf 15101313232) (lf 15101313232)) (node (lf 3178833) (lf 134706147213416) (lf 3178833) (lf 3178833))) (node (node (lf 88253503491431971867082756) (lf 8264898035527627112476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352519) (lf 98964502954036) (lf 5973352519) (lf 5973352519)) (node (lf 8121032745) (lf 1103512759717183496) (lf 8121032745) (lf 8121032745)) (node (lf 954848892238331932) (lf 5534689831825006821388) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 352267) (lf 98965107064884) (lf 747678908983590932) (lf 352267)) (node (lf 24741897609229) (lf 9150620974244193681436) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430928) (lf 8412679173491640680512) (lf 131956429430928) (lf 131956429430928)) (node (lf 974951) (lf 138001460477984) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 1008918475777507404) (lf 7010510435711887654948) (lf 12013756563)) (node (lf 12550824083) (lf 92367433187368) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 963886875604074580) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 1130525564072607792) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 8456454155) (lf 8191327250706466537534) (lf 86321998758028)) (node (lf 1581246) (lf 9150611975841031946284) (lf 1581246) (lf 1581246)) (node (lf 1603336999258325028) (lf 9150621011627589025888) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457383) (lf 7453160220494521352200) (lf 3457383) (lf 3457383))) (node (node (lf 125906229436549) (lf 7822230220953321111580) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098593296452) (lf 9150666023434607001652) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129856929871) (lf 1130511268005314572) (lf 62129856929871) (lf 62129856929871)) (node (lf 810740300963545128) (lf 5682272791614206427148) (lf 810740300963545128) (lf 810740300963545128)))))) (node (node (node (node (node (lf 286725) (lf 864783491727163403) (lf 6272586616372495335436) (lf 286725)) (node (lf 8412526040113556504708) (lf 8486313007608072929308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 864793389076840506) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 1130517865075179532) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 1080962875944468532) (lf 972858890352525332) (lf 1663115)) (node (lf 1351104630041640972) (lf 9150666010240467468316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430150867) (lf 1008911876090445888) (lf 14430150867) (lf 14430150867)) (node (lf 136356019618006) (lf 138002668584992) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 46732801122309) (lf 112157300195339) (lf 7010528450110397169700) (lf 46732801122309)) (node (lf 99517816152213) (lf 8486529186987256873000) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087579) (lf 1035944469373599828) (lf 6376087579) (lf 6376087579)) (node (lf 3195179) (lf 1130512370872401982) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 1035951068926492768) (lf 7969885260326791331908) (lf 1302559)) (node (lf 5033730115) (lf 7084387492795500675124) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 9150666047623862812768) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3441003) (lf 7010456377123196321800) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 1116985075893731368) (lf 7969732107153134878732) (lf 1335435)) (node (lf 3288670247) (lf 864776896402423836) (lf 3288670247) (lf 3288670247)) (node (lf 5167996997) (lf 9150539925943575281722) (lf 5167996997) (lf 5167996997)) (node (lf 1657386792662138928) (lf 134700107366420) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253969) (lf 102263641817146) (lf 792716004769005590) (lf 253969)) (node (lf 1062946280693858444) (lf 8486313014205142695976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1035933474525855808) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1103496268921569316) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 116555346771979) (lf 8191210143922015158310) (lf 117110136348821)) (node (lf 991273) (lf 9150395803058917769260) (lf 991273) (lf 991273)) (node (lf 12839366270349736509468) (lf 1035944469642133588) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3424565) (lf 138001863475268) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 125352782102539) (lf 1071967769371410506) (lf 14966841503)) (node (lf 6778691653) (lf 7822338320538517733428) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941351) (lf 1130480481410842632) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 8191102041038283653128) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 7674728317161321299980) (lf 10000343173)) (node (lf 97318121824421) (lf 8265096193911231774748) (lf 97318121824421) (lf 97318121824421)) (node (lf 936861435992506508) (lf 1035930175990972474) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056437) (lf 1130514567211335702) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 7010510430214329516058) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8412580081105698816040) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 9150539935839179931724) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 1103496269055787046) (lf 3195149) (lf 3195149))) (node (node (lf 14496743560) (lf 1035945571368353878) (lf 7305766430581369323562) (lf 14496743560)) (node (lf 1126004372998078634) (lf 8265060173910305767468) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967029918) (lf 9150666042126304673878) (lf 14967029918) (lf 14967029918)) (node (lf 3211591) (lf 138002266128458) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 1117024658312331376) (lf 15235063971) (lf 15235063971)) (node (lf 6912925767) (lf 8412679166894570913844) (lf 6912925767) (lf 6912925767)) (node (lf 66527500754985) (lf 1130512367248523272) (lf 66527500754985) (lf 66527500754985)) (node (lf 126452897726475) (lf 7453376393276635529224) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1630343) (lf 954862082686615563) (lf 5682272796012252938260) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1008892085552283676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965261) (lf 7896161332227578953792) (lf 7583965261) (lf 7583965261)) (node (lf 2007269) (lf 1130517866014703642) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 90166933094432) (lf 1543675923)) (node (lf 1080961228892078224) (lf 8855392010868080934952) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769429) (lf 8486529206778466173004) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 1130522265135022122) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 7114276871) (lf 7674728344649111994430) (lf 711654513434574986)) (node (lf 12886466746) (lf 9150548925446248644652) (lf 12886466746) (lf 12886466746)) (node (lf 7181475939) (lf 136347495776346) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 6272523563778688778248) (lf 3277151) (lf 3277151))) (node (node (lf 99517413499043) (lf 6862963500321660567580) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047012361) (lf 9150593965840568942644) (lf 7047012361) (lf 7047012361)) (node (lf 1630361895557480490) (lf 1103466580496564236) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008892087766876188) (lf 6272559594774731063308) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 548899) (lf 92365016858635) (lf 765688905285763084) (lf 548899)) (node (lf 6912548903) (lf 810733703289798684) (lf 6912548903) (lf 6912548903)) (node (lf 58829979607107) (lf 864793390150582330) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361574202983892762670) (lf 1130534357749841932) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 98965107228724) (lf 8191048005539336503318) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 7527046293573482151976) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 1116998268757950528) (lf 14430134419) (lf 14430134419)) (node (lf 16712122612) (lf 16845176864) (lf 16712122612) (lf 16712122612))) (node (node (lf 14295408787) (lf 1117004865827602443) (lf 882795693897973796) (lf 14295408787)) (node (lf 134152566636692) (lf 1026913082473742376) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909840411) (lf 116556688998484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 1130525565012131902) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 936856481612562500) (lf 6375612447)) (node (lf 14161584323) (lf 9150422829054728552500) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 9150621013826612281444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3285391) (lf 891787497707929608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 837764092583575563) (lf 747674510937079820) (lf 1597603)) (node (lf 7046766631) (lf 864776897476165660) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1008908577555562554) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 137998775877654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647199) (lf 1008908580441292858) (lf 8781505945485701529622) (lf 647199)) (node (lf 7449485359) (lf 810740300359565352) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1080969471202246720) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 134701181108260) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 1117009264881107028) (lf 7453376409769309945894) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 837764097147093036) (lf 8120705065) (lf 8120705065)) (node (lf 69825498701911) (lf 1080980466318524500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227961) (lf 1130517868967493702) (lf 3227961) (lf 3227961))) (node (node (lf 10625756950164884652048) (lf 1080990363735162982) (lf 1071971067906293840) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 8855355988668131672116) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 134699301470216) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 7305676339897124077576) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 7453376395475658784780) (lf 11074117765)) (node (lf 792726454291169416) (lf 9150539909450900865052) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465227) (lf 1080966172667363386) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 137998776467478) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 963875882702389312) (lf 7674611231267590848538) (lf 5435957257)) (node (lf 106114751766697) (lf 9150449844055423057960) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571222) (lf 1008918473160212556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 134701315325990) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 1117010364661170262) (lf 8191210146121038413866) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 8855355984270085161004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 123152416637018) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457353) (lf 138002668781648) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 136347898544139) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 963869284760207412) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129454227497) (lf 1130517864806744072) (lf 62129454227497) (lf 62129454227497)) (node (lf 810733698323546123) (lf 8781541966586139164680) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 9740061023700435124228) (lf 98962086723595) (lf 7010456383720266088468) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 8486529180390187106332) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353741) (lf 8486457142587358347328) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 105562445430848) (lf 96764002959392) (lf 10134659219)) (node (lf 434227) (lf 963862686348263464) (lf 434227) (lf 434227)) (node (lf 136903762043093) (lf 8855473095452583051340) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 1130534359763107882) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 131950455947354) (lf 7674737351848366751806) (lf 1286173)) (node (lf 1581121) (lf 1116987273641672748) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 136347898544218) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 8781280757807751200776) (lf 3391845) (lf 3391845))) (node (node (lf 125905692598437) (lf 8264916049926136627228) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159877) (lf 1026919679543509044) (lf 7047159877) (lf 7047159877)) (node (lf 15906676941) (lf 1103472078054785036) (lf 15906676941) (lf 15906676941)) (node (lf 1035913685531148316) (lf 7305577262904345001996) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1204357) (lf 1026913083346157608) (lf 909804095509102604) (lf 1204357)) (node (lf 1035920284480454790) (lf 8264979100320919928860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99740291233317385788735498) (lf 918836584605384762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1966319) (lf 1130494775867523092) (lf 1966319) (lf 1966319))) (node (node (lf 95118293049477) (lf 864793387331960843) (lf 7305649325995941199894) (lf 95118293049477)) (node (lf 97318390243469) (lf 9150359772062875484200) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704818709) (lf 1008911876761583680) (lf 5704818709) (lf 5704818709)) (node (lf 2056429) (lf 1130496975964553252) (lf 2056429) (lf 2056429))) (node (node (lf 10537312389) (lf 963886877550231636) (lf 1071946878650482724) (lf 10537312389)) (node (lf 974871) (lf 92367433318440) (lf 974871) (lf 974871)) (node (lf 745549) (lf 8855446078252865290324) (lf 745549) (lf 745549)) (node (lf 3522861) (lf 1130512371275055172) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 123154631475296) (lf 909835983359918150) (lf 4228112407)) (node (lf 15235342531) (lf 864790090541957172) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 1080990361923174502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408241) (lf 7010501413119470108680) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 954857684640038923) (lf 8191120057635816423436) (lf 1409359877)) (node (lf 57727649128485) (lf 918820091930968092) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 1116994970223067194) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919390896) (lf 1130494776001740822) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1187975) (lf 102263641948218) (lf 936831192845123606) (lf 1187975)) (node (lf 4228243495) (lf 8412553059507934543912) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 1080969472141819968) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 1130500274633703462) (lf 3482023) (lf 3482023))) (node (node (lf 963857191810515078) (lf 117656804606038) (lf 909818391173873702) (lf 963857191810515078)) (node (lf 32439015923739) (lf 8265006130714777223212) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1080980467258097748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 134703462809670) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516209168) (lf 126452293746699) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377182341) (lf 954862083089530932) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130494775062216712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 7305766411889671651336) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 837768490630152203) (lf 7969903243938975268876) (lf 13221798021)) (node (lf 96768365985928) (lf 1008892084881145884) (lf 96768365985928) (lf 96768365985928)) (node (lf 5302214727) (lf 7822338327135587500096) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1130493676758532122) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 1026926274868150283) (lf 7453340374375221149722) (lf 9731940489)) (node (lf 132504104607917) (lf 8265060171711282511912) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 1117004865827717196) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 1130500274902138922) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 123154362794074) (lf 891806191687614506) (lf 50031738707987)) (node (lf 4362592303) (lf 8412670155297269645356) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179345) (lf 125351439925338) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 134705073422430) (lf 3244363) (lf 3244363))) (node (node (lf 55528357437477) (lf 7527028272577902870556) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 98963160776756) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 1130525561388253192) (lf 8121098345) (lf 8121098345)) (node (lf 864776899690758172) (lf 972852293282758664) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1138699) (lf 1026919677798285323) (lf 7231862348601457147924) (lf 1138699)) (node (lf 1417261) (lf 1026906485403975708) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 954868682575216704) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523800663) (lf 138000118136864) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 112159246467148) (lf 111057654333472) (lf 10403111059)) (node (lf 12148170915) (lf 92366091010088) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 1117004866230616140) (lf 16711885015) (lf 16711885015)) (node (lf 3309861) (lf 1130517867491098672) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 136347495645195) (lf 8781541996272953114686) (lf 15944730714125)) (node (lf 4362477601) (lf 8855446056262632734764) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 1026943868799320160) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359079) (lf 6124994647185017716744) (lf 3359079) (lf 3359079))) (node (node (lf 99517413499013) (lf 9150359765465805717532) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352457) (lf 1080962874132480052) (lf 5973352457) (lf 5973352457)) (node (lf 1957999) (lf 1130500272888872972) (lf 1957999) (lf 1957999)) (node (lf 1116978477548142603) (lf 8191020978444014092300) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1204359) (lf 92368305733672) (lf 7010501415318493364236) (lf 1204359)) (node (lf 26940786663461) (lf 837755301054070812) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 954865381624414266) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 1103489670777962516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7526974222789667537028) (lf 918836587893719098) (lf 8191102048734865047574) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 7896017203845363302440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109380) (lf 1026926275271098432) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1720444884563640414) (lf 1130511269615927332) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 8781415882289246978086) (lf 14295408773)) (node (lf 434217) (lf 7084360466799689891884) (lf 434217) (lf 434217)) (node (lf 794653) (lf 1026937270387376212) (lf 794653) (lf 794653)) (node (lf 3260721) (lf 1130522266879852612) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 1080989262411497483) (lf 8191327255104513048646) (lf 12819095707)) (node (lf 1613893) (lf 864790091615698996) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1117024657037197418) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 6494001586253917896712) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 94567328858156) (lf 7453277316283856453644) (lf 2483134469)) (node (lf 3288670217) (lf 918820093004709916) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 9150593969139103825978) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1130507970141470742) (lf 974899) (lf 974899))) (node (node (lf 86871083401350) (lf 1116994970222805003) (lf 765696601867157530) (lf 86871083401350)) (node (lf 62125695672361) (lf 7822284270745919422504) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 8412670172889455689804) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1130511269750145062) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 1008923970718318603) (lf 999890383721447462) (lf 14563844233)) (node (lf 1414162721943142426) (lf 864785694911365164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034212566) (lf 1117010363385856086) (lf 15034212566) (lf 15034212566)) (node (lf 3277119) (lf 1130517869235929162) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 136348770959466) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 9150539922645040398388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 1130507969201946632) (lf 57731273498665) (lf 57731273498665)) (node (lf 3441023) (lf 7305793433487435923464) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 936825695286984716) (lf 581639)) (node (lf 58826892337187) (lf 1116978477548650524) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 8412634137495366893632) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1130507970409906202) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 105560230330375) (lf 936833391868379162) (lf 14026940553)) (node (lf 132503030800529) (lf 954855486019764264) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288983) (lf 1008918473831350348) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 1103490771766001706) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 125353654517850) (lf 855780693203468336) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 963864884297777196) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958062288) (lf 1080990361923141722) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424599) (lf 138004682096744) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414891845003001860) (lf 8412471988117571960860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094343) (lf 8412724202890844700724) (lf 7047094343) (lf 7047094343)) (node (lf 61030076604459) (lf 1130534357481406472) (lf 61030076604459) (lf 61030076604459)) (node (lf 963856091224653852) (lf 5682263784414951669772) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 614411) (lf 98963160465419) (lf 792714905257377812) (lf 614411)) (node (lf 26941055082509) (lf 1035913684658733084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 963875880487796800) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 134703328296992) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 7305658340891777351716) (lf 14161240211)) (node (lf 837768498751226002) (lf 8412724196293774934056) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711950553) (lf 9150548947436481200212) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 134701986414640) (lf 3260711) (lf 3260711))) (node (node (lf 10537353364) (lf 9329164378) (lf 972881980096708670) (lf 10537353364)) (node (lf 12953567408) (lf 8855473077860397006892) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727093284) (lf 1035951068054077536) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506535) (lf 7674521149379438624776) (lf 3506535) (lf 3506535))) (node (node (lf 6641602578041397330052) (lf 7896017197248293535772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101532535098593296392) (lf 1116991672091082804) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 62129856929839) (lf 1103490769752735756) (lf 62129856929839) (lf 62129856929839)) (node (lf 810740295393411083) (lf 6272568601973985820684) (lf 810740295393411083) (lf 810740295393411083)))))) (node (node (node (node (node (lf 286731) (lf 864783496760524840) (lf 7010456379322219577356) (lf 286731)) (node (lf 8412526040113757855876) (lf 810733701947621404) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829040083011) (lf 8265006138411358617658) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324303) (lf 1130525561656688652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 1116991672695062580) (lf 1071938082557460500) (lf 1155085)) (node (lf 1351106279510409228) (lf 1080949680932519964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1035933474257322048) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 134704670638112) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 1080976068271767563) (lf 765702103586127908) (lf 10182836931262867980292)) (node (lf 134152566751396) (lf 1026913081131565096) (lf 134152566751396) (lf 134152566751396)) (node (lf 6107586635) (lf 116555346821204) (lf 6107586635) (lf 6107586635)) (node (lf 3244331) (lf 1130514569895690302) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 123152416636939) (lf 891820485338775620) (lf 2214846491)) (node (lf 5033746499) (lf 837768492777685044) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1080987064327864416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 7305604282303086018568) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 92368305897512) (lf 738667311682322444) (lf 1597579)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 954865384040333370) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 137998642249748) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385041) (lf 102260621656075) (lf 7305766419586253045782) (lf 385041)) (node (lf 3288719403) (lf 810740299017388072) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 8855473088855513284672) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 1103500666968145956) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 1080980467862077524) (lf 855775195645329446) (lf 117110136283269)) (node (lf 4362510377) (lf 7084387488397454164012) (lf 4362510377) (lf 4362510377)) (node (lf 1826911) (lf 8855473099850629562452) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 1130534361507938372) (lf 3473717) (lf 3473717))) (node (node (lf 999903581552459926) (lf 126450951569419) (lf 8191327260602071187536) (lf 999903581552459926)) (node (lf 55531042086981) (lf 918833286070501428) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1103463281693196296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 747672311913824264) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 1035922481624170540) (lf 7969876222341210996748) (lf 11074084997)) (node (lf 92919941079177) (lf 8486457122796149047324) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697804) (lf 8855473085556978401338) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 1130517865746268182) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 918839886428602432) (lf 8191102050933888303130) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 8486367057400671240232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976533143) (lf 963882476483821644) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 1130517866820010022) (lf 3244301) (lf 3244301))) (node (node (lf 14496727176) (lf 117657073172566) (lf 7453340383171314171946) (lf 14496727176)) (node (lf 1126004372998078618) (lf 8412634126500250615852) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1117010363788755030) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1130534361910591562) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 131949851967499) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 963869283418030132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 1103492968507588616) (lf 7047274537) (lf 7047274537)) (node (lf 756690508365234204) (lf 7674737322161552801800) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 1122313) (lf 954862086377865268) (lf 675621314945531924) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 8855446047466539712540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7584096337) (lf 954868680159297600) (lf 7584096337) (lf 7584096337)) (node (lf 2007253) (lf 1130522264061280282) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 765703198936973344) (lf 1812111379)) (node (lf 1080969475564863632) (lf 9150539916047970631720) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120901717) (lf 8855464088253328293964) (lf 8120901717) (lf 8120901717)) (node (lf 3178785) (lf 1130525563669954602) (lf 3178785) (lf 3178785))) (node (node (lf 837756402579759242) (lf 9060565082) (lf 7969876249829001691198) (lf 837756402579759242)) (node (lf 105565935583390) (lf 1008900880974168108) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 8456585306) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 7010393326728413020168) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 7084324429206577840156) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352517) (lf 1008905281033994292) (lf 5973352517) (lf 5973352517)) (node (lf 16175177957) (lf 1130488178260787212) (lf 16175177957) (lf 16175177957)) (node (lf 1026906486007955484) (lf 6493920523659648335884) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305602600) (lf 855760899175350284) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7084387479601361141788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 8855301948771138011194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085478) (lf 1130485979774369812) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000834017446539126980612) (lf 98964502642699) (lf 747680004065984534) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7822194198753371848744) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 105561572720704) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 138004682096672) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339626131) (lf 1117004867103031372) (lf 8191291207615796346916) (lf 99516339626131)) (node (lf 516135) (lf 8855473075661373751336) (lf 516135) (lf 516135)) (node (lf 12765570287405265141786) (lf 8412724220483030745172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391789) (lf 138001460822078) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 8191327254005001420868) (lf 2080595991)) (node (lf 15235326147) (lf 7527136372163099492404) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1117018059967381604) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309935) (lf 909801896485847048) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7010528436916257636364) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8855301932278463594524) (lf 57727112241161) (lf 57727112241161)) (node (lf 12248998395249496195084) (lf 1035930175722438714) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057660081) (lf 1103472078725873686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647215) (lf 1026922978950807610) (lf 7674728322658879438870) (lf 647215)) (node (lf 3154468903) (lf 7822257249148155150376) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1116998268758081600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 137999715991588) (lf 3285391) (lf 3285391))) (node (node (lf 10671546515) (lf 1117009265149542484) (lf 7969885243834116915238) (lf 10671546515)) (node (lf 1405189058732654632) (lf 7527136367765052981292) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 69825364451415) (lf 1117009263874359380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277113) (lf 1103500669249847366) (lf 3277113) (lf 3277113))) (node (node (lf 10625756967207516225564) (lf 1117019159478976523) (lf 999917871512141912) (lf 10625756967207516225564)) (node (lf 125908377247941) (lf 9150503893848021368884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 137997836353544) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 765686710423339016) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 7674737324360576057356) (lf 13221601413)) (node (lf 96768366002340) (lf 8265105201110486532124) (lf 96768366002340) (lf 96768366002340)) (node (lf 5436465223) (lf 1116994970223198266) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 1130534358420930582) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 105559156588555) (lf 8191120065332397817882) (lf 3288604689)) (node (lf 97318390276241) (lf 864783495888109608) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076770979996205891734) (lf 1026932871938129996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 137999850209318) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 117656804900950) (lf 855777394668585002) (lf 50029725442067)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1080987063388209242) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 1130534362313244752) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 136348771008632) (lf 15235113123) (lf 15235113123)) (node (lf 126458200121478) (lf 1008905279020679220) (lf 126458200121478) (lf 126458200121478)) (node (lf 8121032805) (lf 1103500665089097736) (lf 8121032805) (lf 8121032805)) (node (lf 810733704162213916) (lf 909801898499457032) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 11342520453) (lf 98965375369268) (lf 765693303332274196) (lf 11342520453)) (node (lf 102266125508746) (lf 1026906484061798428) (lf 102266125508746) (lf 102266125508746)) (node (lf 123709085556881) (lf 954868681233039424) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 134701180551200) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 954875276826345483) (lf 909831583300042784) (lf 10403094675)) (node (lf 3959857203) (lf 9150548923247225389096) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 9150621000632472748108) (lf 14564384981) (lf 14564384981)) (node (lf 3293473) (lf 1130507971886301232) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236565) (lf 131948912263179) (lf 7969885257028256448574) (lf 18143888236565)) (node (lf 4362592305) (lf 94566456442924) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 1026943867457142880) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 5534689829625983565832) (lf 3424613) (lf 3424613))) (node (node (lf 99517145063557) (lf 8486276978811053899804) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 1035926877456089140) (lf 5973254153) (lf 5973254153)) (node (lf 15906676909) (lf 1130493675819008012) (lf 15906676909) (lf 15906676909)) (node (lf 85771235967004) (lf 7453151215494289850380) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 1035920280117379083) (lf 936825693675978764) (lf 1335429)) (node (lf 126455112851590) (lf 837755299711893532) (lf 126455112851590) (lf 126455112851590)) (node (lf 112163810721930) (lf 8486421110491804434490) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085478) (lf 1130496974890811412) (lf 16108085478) (lf 16108085478))) (node (node (lf 112710479093893) (lf 864793392365174842) (lf 7674584207470803320854) (lf 112710479093893)) (node (lf 130304007577765) (lf 7084360464600666636328) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 8855446067257749012544) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 1130500274499485732) (lf 2007277) (lf 2007277))) (node (node (lf 12147990677) (lf 116557561413716) (lf 7010528451209908797478) (lf 12147990677)) (node (lf 4228177943) (lf 9150666016837537234984) (lf 4228177943) (lf 4228177943)) (node (lf 745501) (lf 9150593983432754987092) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 1103496271069052996) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 8781560015069509140550) (lf 6375596055)) (node (lf 14161633475) (lf 8265006135112823734324) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1117019159479009382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441009) (lf 8191093033839028895752) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 954857688331354156) (lf 765688909446594572) (lf 2483101701)) (node (lf 2751766537) (lf 8265060165114212745244) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 102263037837370) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124760752) (lf 1130496975025029142) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302673) (lf 102263910383674) (lf 972859989864153110) (lf 1302673)) (node (lf 7449468967) (lf 837761896781660200) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1116998269160849472) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 1103486373450989606) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 117653784674315) (lf 8781559997477323096102) (lf 10134659209)) (node (lf 1414164371814629418) (lf 8412580083304722071596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424395685918) (lf 1117009264277127252) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473723) (lf 138001997692998) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 126453166358630) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 8265096207105371308084) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243941) (lf 1103475376321282056) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359103) (lf 7453340364479616499720) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 837768496066019380) (lf 8191264172823892541452) (lf 73735)) (node (lf 1400875) (lf 1035913683048022044) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 7896125303430559924288) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130494776270176282) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1026926277485690944) (lf 7969849208440028119066) (lf 11879456909)) (node (lf 132503030833297) (lf 8412634124301227360296) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 112158642487372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 1130507971483648042) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 123151745499147) (lf 8781541985277836836906) (lf 85231410240267290920763402)) (node (lf 8523358271) (lf 8855392013067104190508) (lf 8523358271) (lf 8523358271)) (node (lf 123709958062288) (lf 1080989262411497562) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260747) (lf 138003608305758) (lf 3260747) (lf 3260747))) (node (node (lf 55528894308389) (lf 7822176177757792567324) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012421) (lf 1080962874132348980) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 134699302060040) (lf 66528037642281) (lf 66528037642281)) (node (lf 918820095219302428) (lf 999873891047030792) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 106507) (lf 1026919680415924276) (lf 7969732111551181389844) (lf 106507)) (node (lf 26941055131685) (lf 1035913683316555804) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329734800) (lf 963875879414054976) (lf 123159329734800) (lf 123159329734800)) (node (lf 1040503) (lf 134701985955872) (lf 1040503) (lf 1040503))) (node (node (lf 12013723795) (lf 112156226453515) (lf 114356189265952) (lf 12013723795)) (node (lf 12148170899) (lf 1080956277062582312) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 963886874530332756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 1103500667773452336) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 136348770959450) (lf 909831585313407038) (lf 18143888187405)) (node (lf 12953567408) (lf 9150593961442522431532) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727339076) (lf 1035951066711900256) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408231) (lf 7010438362724686807048) (lf 3408231) (lf 3408231))) (node (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094281) (lf 1116991671688314932) (lf 7047094281) (lf 7047094281)) (node (lf 62129856929895) (lf 1130507969470382092) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116978478823964700) (lf 666609717644263436) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1335431) (lf 1080956278874701864) (lf 7231862344203410636812) (lf 1335431)) (node (lf 2751782949) (lf 7527136358968959959068) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 1130512368053829652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 954865381221548043) (lf 747680008495218710) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 810740297943646248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 8855464081656258527296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1720444884563640382) (lf 1103490771363348516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295670933) (lf 1026937272601968724) (lf 8191147093527231856678) (lf 14295670933)) (node (lf 991285) (lf 7527082324569524437036) (lf 991285) (lf 991285)) (node (lf 696397) (lf 8855464092651374805076) (lf 696397) (lf 696397)) (node (lf 3309873) (lf 1103503967650562116) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 1080989264223535204) (lf 972886378143219782) (lf 14966579355)) (node (lf 6778560579) (lf 8855301945472603127860) (lf 6778560579) (lf 6778560579)) (node (lf 131407143526567) (lf 136347898544234) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 7010510420318724866056) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 1008900880973791243) (lf 792710507210866700) (lf 2483200005)) (node (lf 7046832169) (lf 8855355975473992138780) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 1008908579568877626) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 1103489670912180246) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 855768595756744730) (lf 1187857)) (node (lf 62126769446957) (lf 7896071247040891846696) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 8486457149184428113996) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 1103490771497566246) (lf 3260681) (lf 3260681))) (node (node (lf 10067542152) (lf 1008923973604081750) (lf 1071947978162110502) (lf 10067542152)) (node (lf 105015911276715) (lf 7822338316140471222316) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269340830) (lf 117656200626262) (lf 123160269340830) (lf 123160269340830)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 8456585227) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 954862085505450036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1103489669972656136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473791) (lf 7674728314962298044424) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 918833285130780683) (lf 972854492306014220) (lf 1122439)) (node (lf 58827831877675) (lf 85770363420700) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 918839884214009920) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1130511268944838682) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 105562445267008) (lf 747687700647411744) (lf 14027202705)) (node (lf 132504104607889) (lf 8265096200508301541416) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 8855446073854818779212) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 1130512369530224682) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 126452897726554) (lf 882802290967740464) (lf 87421711769747)) (node (lf 96114251527134608856825886) (lf 8265105209906579554348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101264080) (lf 1117019159478976602) (lf 15101264080) (lf 15101264080)) (node (lf 3490135) (lf 5460866824533992112136) (lf 3490135) (lf 3490135))) (node (node (lf 88255274414894044227608580) (lf 756690506419077148) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436399625) (lf 8486511179185817124916) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 1103463281961631756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 963856091493089308) (lf 666609712812425228) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1155211) (lf 98965375500340) (lf 7969849205141493235732) (lf 1155211)) (node (lf 1351106279510458404) (lf 1080949679992946716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 8855401031261475225664) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 138001863180320) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7674593222366639472676) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1008898682622050344) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 963886876946251860) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 138000521297968) (lf 3309863) (lf 3309863))) (node (node (lf 10537353356) (lf 1026943869403299936) (lf 8781650082664010203198) (lf 10537353356)) (node (lf 1581232) (lf 9150620983040286703660) (lf 1581232) (lf 1581232)) (node (lf 130307497435301) (lf 1080987063388291168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539303) (lf 7969669054559328321544) (lf 3539303) (lf 3539303))) (node (node (lf 8412526040113757855906) (lf 810733700873879580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 7527136375461634375738) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 1130512367516958732) (lf 69826572574823) (lf 69826572574823)) (node (lf 810740301231980584) (lf 7453160222693544607756) (lf 810740301231980584) (lf 810740301231980584)))))) (node (node (node (node (node (lf 286739) (lf 954855489039663144) (lf 7453178237092054122508) (lf 286739)) (node (lf 1368103) (lf 8855247889082935050268) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8412580091001303466042) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 134699570495500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42334217805837) (lf 1116991671687872523) (lf 693636808134836246) (lf 42334217805837)) (node (lf 97318390292645) (lf 1116978477951549468) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 105560230543424) (lf 14295916691) (lf 14295916691)) (node (lf 8121032793) (lf 138003608223776) (lf 8121032793) (lf 8121032793))) (node (node (lf 10537312403) (lf 1080976070084001868) (lf 7010555471708161441828) (lf 10537312403)) (node (lf 134152566751380) (lf 8855464068462118993960) (lf 134152566751380) (lf 134152566751380)) (node (lf 6107521051) (lf 1080980466318393428) (lf 6107521051) (lf 6107521051)) (node (lf 3260715) (lf 1130517868430622782) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 1080987064931844192) (lf 909834883848290372) (lf 2214846487)) (node (lf 13356277955) (lf 8264979113515059462196) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 1117015861346893920) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539307) (lf 747672307484590088) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 810742494416699403) (lf 6272640659568023879692) (lf 1335443)) (node (lf 57727649128487) (lf 8412580074508629049372) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996941) (lf 963872580879171642) (lf 5167996941) (lf 5167996941)) (node (lf 1657386792259289136) (lf 1130534358286712852) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647185) (lf 102263910252602) (lf 8191210135125922136086) (lf 647185)) (node (lf 3288719399) (lf 8855247895680004816936) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 9150620994035402981440) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 1103503965503078436) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957683957892) (lf 1080980466318344203) (lf 8781505954281794551846) (lf 7822230220957683957892)) (node (lf 8120705077) (lf 837764094731173932) (lf 8120705077) (lf 8120705077)) (node (lf 53332690034775) (lf 9150621005030519259220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 1130514570432561222) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 126453166194790) (lf 972891875701358672) (lf 53330676293661)) (node (lf 117111747289283) (lf 8265060178308352278580) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1130485978969063432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 8781397851398063046664) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 94565113888779) (lf 882782499758440460) (lf 13221568645)) (node (lf 97318121824393) (lf 954848890023739420) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062962225558880396) (lf 9150620990736868098106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1130525562327777302) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 954868679756480523) (lf 747682207518474266) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 864783494545932328) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571270) (lf 8265105227498765598796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 1130522264866586662) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1080981565829988363) (lf 7674701312056231444522) (lf 1269787)) (node (lf 1126004372998013082) (lf 8486421102795223040044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338129) (lf 1026943867054456922) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 1130525566220091472) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 131950724497520) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8855401024664405458996) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1130514566271811592) (lf 66528037642341) (lf 66528037642341)) (node (lf 756690501989793803) (lf 7969885227341442498568) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 2751537157) (lf 963869285364187188) (lf 6125012668180596998164) (lf 2751537157)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965201) (lf 8265096213702441074752) (lf 7583965201) (lf 7583965201)) (node (lf 2007221) (lf 1130525562596212762) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 91266444738592) (lf 1812127763)) (node (lf 1080969475564830864) (lf 954855488435683368) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120967257) (lf 9150611993433217990732) (lf 8120967257) (lf 8120967257)) (node (lf 3211553) (lf 134701583761450) (lf 3211553) (lf 3211553))) (node (node (lf 837755303000948874) (lf 7114276875) (lf 882809987549134910) (lf 837755303000948874)) (node (lf 12886466718) (lf 1026915279752085548) (lf 12886466718) (lf 12886466718)) (node (lf 15504023779) (lf 1117024657037197402) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 7305541231908302716936) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 7895981168451274506268) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094341) (lf 8855464075059188760628) (lf 7047094341) (lf 7047094341)) (node (lf 16175177933) (lf 134699569905676) (lf 16175177933) (lf 16175177933)) (node (lf 1026906486276390940) (lf 7010429357724455305228) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1106053) (lf 1008898684568207400) (lf 882782497342226444) (lf 1106053)) (node (lf 127004935774371) (lf 7527109337371195686940) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108085478) (lf 1130488178797658132) (lf 16108085478) (lf 16108085478))) (node (node (lf 95118293082253) (lf 98965375664180) (lf 6125057705276382412822) (lf 95118293082253)) (node (lf 130303739125925) (lf 8264916056523206393896) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385237) (lf 8412724209487914467392) (lf 5973385237) (lf 5973385237)) (node (lf 16712106200) (lf 1103473179177041956) (lf 16712106200) (lf 16712106200))) (node (node (lf 117108525670547) (lf 112158642372619) (lf 936838889426518052) (lf 117108525670547)) (node (lf 516119) (lf 9150620980841263448104) (lf 516119) (lf 516119)) (node (lf 794715) (lf 8486511196778003169364) (lf 794715) (lf 794715)) (node (lf 3440941) (lf 1130534361105285182) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 123154363039840) (lf 972885278631592004) (lf 4228112411)) (node (lf 13624729795) (lf 7822284277342989189172) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 9150666049822886068324) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342703) (lf 1071931485487104008) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 864785695783780396) (lf 7305676342096147333132) (lf 1089541)) (node (lf 3288670245) (lf 9150449837458353291292) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 102261695660090) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124990160) (lf 1130493676490096662) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 81605370723245044590002182) (lf 1035930178205564986) (lf 8191246163922941165590) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 837761895707918376) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 105561572851776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1130534359360454692) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 116557293273172) (lf 8191246172719034187814) (lf 14429642899)) (node (lf 1531963) (lf 7822284272944942678060) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 116556689129556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359035) (lf 1130522267014070342) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 1117019160754192486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 918833288486420532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1103472077786349576) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3187075) (lf 7010555456314998652936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 94566456066059) (lf 7969885229540465754124) (lf 11074183301)) (node (lf 92919873962120) (lf 8855401011470265925660) (lf 92919873962120) (lf 92919873962120)) (node (lf 6376005711) (lf 102263037968442) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 134700509429786) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 105562445135936) (lf 8781415875692177211418) (lf 5436088337)) (node (lf 132503030833321) (lf 7822338313941447966760) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 112157300310092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 1103512761730449446) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 117656200593419) (lf 8781505956480817807402) (lf 50031738724379)) (node (lf 4362592315) (lf 954857685043019820) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 1117015860944044122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162443) (lf 134704670769240) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1026919677798596660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 1130522262853320712) (lf 66527500738601) (lf 66527500738601)) (node (lf 837755301926486044) (lf 7969930263337716285448) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11342585993) (lf 1008905281637974068) (lf 855765297221861396) (lf 11342585993)) (node (lf 837764100167843978) (lf 8855464061865049227292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178579089) (lf 8855392024062220468288) (lf 132505178579089) (lf 132505178579089)) (node (lf 991351) (lf 137999715434528) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 954875280517398604) (lf 107759119400992) (lf 12013707411)) (node (lf 483379) (lf 1008898681950912552) (lf 483379) (lf 483379)) (node (lf 136904298930391) (lf 1117004865827848268) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195173) (lf 1130512369932877872) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 131950724382810) (lf 8191246185913173721150) (lf 18143888236557)) (node (lf 4362592289) (lf 8412724198492798189612) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 8855464099248444571744) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 5682272789415183171592) (lf 3457381) (lf 3457381))) (node (node (lf 125906229469349) (lf 774704904928591900) (lf 125906229469349) (lf 125906229469349)) (node (lf 7046995977) (lf 8855473082258443518004) (lf 7046995977) (lf 7046995977)) (node (lf 15906480301) (lf 1130494775330652172) (lf 15906480301) (lf 15906480301)) (node (lf 1116978477548142599) (lf 7674512144379207122956) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1597573) (lf 1035920282600914984) (lf 972854491231813644) (lf 1597573)) (node (lf 126455045701766) (lf 8855274910680699322396) (lf 126455045701766) (lf 126455045701766)) (node (lf 13691871370) (lf 918836585679126586) (lf 13691871370) (lf 13691871370)) (node (lf 1958118) (lf 1130500273425743892) (lf 1958118) (lf 1958118))) (node (node (lf 112711552966797) (lf 918836583665713159) (lf 738672809240461334) (lf 112711552966797)) (node (lf 130304007577741) (lf 7527082322370501181480) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 9150593972437638709312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16779215084) (lf 1130507971080994852) (lf 16779215084) (lf 16779215084))) (node (node (lf 14295474325) (lf 1008922873824018516) (lf 7305676356389798494246) (lf 14295474325)) (node (lf 11437512784544167936022) (lf 1080956278002286632) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 794709) (lf 1008922873220038740) (lf 794709) (lf 794709)) (node (lf 3211569) (lf 1130517868833275972) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 125351439925259) (lf 7969930297422576746566) (lf 6375858207)) (node (lf 15235375299) (lf 8412580087702768582708) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 9150666050922397696102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457393) (lf 738665112659066888) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 94564040146951) (lf 8781415867995595816972) (lf 4630585349)) (node (lf 7046766629) (lf 8412634117704157593628) (lf 7046766629) (lf 7046766629)) (node (lf 130305886871693) (lf 8412724206189379584058) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506990543024) (lf 1130500273559961622) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1302667) (lf 1080966172666970123) (lf 1071939182069088278) (lf 1302667)) (node (lf 7449600047) (lf 9150422822457658785832) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 954875277229064268) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 1130507971215212582) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 117657073041494) (lf 936839988938145830) (lf 14563860629)) (node (lf 1414164371814629402) (lf 864785693569187884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1008923970718351446) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522875) (lf 1103512763877933126) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 131950724382826) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 954862084163272756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 1130496974085505032) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 855758702970912776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 864790093561856052) (lf 909804097522712588) (lf 188423)) (node (lf 32438747504683) (lf 85769021243420) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 918839883140268096) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130496975293464602) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 882790196339834906) (lf 14026940557)) (node (lf 106114751733905) (lf 9150503887250951602216) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973401685) (lf 8412724216084984234060) (lf 5973401685) (lf 5973401685)) (node (lf 3162391) (lf 1103489672254357546) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 123154631229530) (lf 936842187961401386) (lf 85232590831888008332066826)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 15101313240) (lf 1117018059967332442) (lf 15101313240) (lf 15101313240)) (node (lf 3375437) (lf 1130534363252768862) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 756690505345335324) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 1116991671688183860) (lf 4765294601) (lf 4765294601)) (node (lf 7584161833) (lf 137997836943368) (lf 7584161833) (lf 7584161833)) (node (lf 954848891969896476) (lf 1071931485487693832) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 221195) (lf 1035926877187244043) (lf 738671709728833556) (lf 221195)) (node (lf 26941055131661) (lf 8855473069064303984668) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422757008) (lf 8265105220901695832128) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798679) (lf 138000520839200) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 112159514902604) (lf 130849266532384) (lf 14161207443)) (node (lf 12550824099) (lf 1116985074618417192) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 8265105231896812109908) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1130522265537675312) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 9060728922) (lf 936853183077679166) (lf 86322065875085)) (node (lf 12953567408) (lf 8486529189186280128556) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727339044) (lf 8855473106447699329120) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424615) (lf 7231799291609604079624) (lf 3424615) (lf 3424615))) (node (node (lf 125905692565637) (lf 7527082315773431414812) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047159817) (lf 98964503085108) (lf 7047159817) (lf 7047159817)) (node (lf 69826572574827) (lf 1103489670241091596) (lf 69826572574827) (lf 69826572574827)) (node (lf 85771236130844) (lf 8781316788803793485836) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1597575) (lf 1116985075625295912) (lf 7305649320498383061004) (lf 1597575)) (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 8412670162993851039802) (lf 5436448843) (lf 5436448843)) (node (lf 62129454063665) (lf 1130514567077117972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 963872580610506763) (lf 8781397859094644441110) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 8264952085320225423400) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098995421161226388) (lf 9150611986836148224064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 1130512369127571492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626117) (lf 1035944471588290644) (lf 792724800862027814) (lf 99516339626117)) (node (lf 532521) (lf 7822230229749414133804) (lf 532521) (lf 532521)) (node (lf 696349) (lf 9150611997831264501844) (lf 696349) (lf 696349)) (node (lf 3375413) (lf 1130525565414785092) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 1117018059967332363) (lf 1071965570348154950) (lf 12819095703)) (node (lf 5704884293) (lf 9150449850652492824628) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 1117024657439916144) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424627) (lf 7305658325498614562824) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 1026915279751708683) (lf 7453340366678639755276) (lf 4630814725)) (node (lf 57727649128457) (lf 9150503880653881835548) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 1026922976736215098) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 1130511268676403222) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 102263037575179) (lf 6125057707475405668378) (lf 1140957193)) (node (lf 62125695672337) (lf 864783493472190504) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 954875278302806092) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 1130512369261789222) (lf 3293449) (lf 3293449))) (node (node (lf 118757323341960) (lf 1026938369496236043) (lf 7010555475006696325162) (lf 118757323341960)) (node (lf 105015911276699) (lf 7896125292435443646508) (lf 105015911276699) (lf 105015911276699)) (node (lf 15034212510) (lf 9150593984532266614870) (lf 15034212510) (lf 15034212510)) (node (lf 3547567) (lf 1130525565817438282) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 9329164394) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839556) (lf 963869282344288308) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584161895) (lf 1130511267736879112) (lf 7584161895) (lf 7584161895)) (node (lf 3506559) (lf 7969876220142187741192) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 918833289358835764) (lf 999876090070286348) (lf 1237127)) (node (lf 58827831894059) (lf 8412724189696705167388) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 9150503900445091135552) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 1130512368456482842) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248239752) (lf 1080969471201902599) (lf 891802890870751264) (lf 936845489248239752)) (node (lf 864788446778294416) (lf 8412670153098246389800) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120901719) (lf 9150593979034708475980) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 1130514568553513002) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 126450683035659) (lf 999895881279586352) (lf 102815008792731)) (node (lf 106115691405471) (lf 8412679162496524402732) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 126452293746778) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 5534653800828964536328) (lf 3359067) (lf 3359067))) (node (node (lf 99517145063587) (lf 8855193845887406506012) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159879) (lf 1008905279691817012) (lf 7047159879) (lf 7047159879)) (node (lf 1630363545429098538) (lf 1130484879725854732) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85771235835932) (lf 6051198665889813790732) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1269899) (lf 1080962875676033076) (lf 8191291198819703324692) (lf 1269899)) (node (lf 11068262641749675245580) (lf 1116978477548781596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 9150548936441364922432) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 138001997414432) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 8191102056431446442020) (lf 1220629)) (node (lf 3557072917) (lf 8855446054063609479208) (lf 3557072917) (lf 3557072917)) (node (lf 6376087635) (lf 1008922871206723668) (lf 6376087635) (lf 6376087635)) (node (lf 3326247) (lf 1130534360165761072) (lf 3326247) (lf 3326247))) (node (node (lf 86321998758028) (lf 1035951068658057312) (lf 1071961172301643838) (lf 86321998758028)) (node (lf 1597507) (lf 1080958476085968940) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 1117015860944126048) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359083) (lf 8191029983444245594120) (lf 3359083) (lf 3359083))) (node (node (lf 8412490009117514285188) (lf 8264952078723155656732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 50033081294923) (lf 7822284280641524072506) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 1130514566540247052) (lf 69826572574799) (lf 69826572574799)) (node (lf 837761893560287243) (lf 675616916899020812) (lf 837761893560287243) (lf 837761893560287243)))))))
set_option maxRecDepth 524288 in
private def p34931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c34882050d4e01f4351926105a20a74944c1c504e10b4693080610d461a9c03e82050d22195c3258643060a0b441b183690596068c0cd82111eae39ac01584191e8a142c54e831d0d162bda943c58907894a161b581a885a31a8c93080611d5e1a9c1688219046a46fc6ed52619da21a441b4819f06223932351c6a7040a09cc348828d05263bac77f8079054a49840c181a3033e3d5c7268e8d249a015c06686a31da2088c92d926586d60d8a351d26103061a9c102828d1dd601e41498eff054a068c7ab924d033e393402b8e8d019a02bc36486a30e2a02e413981bd24ca0b04941c2190421499674686a7040a0a4c932527f806601aa93ac37305814986353820505261aa6348923a8d4f1a9c05b926a8d4f382c102927f1d1a030403a86930d4e3bac150927524d602e40d1819f03363d5c7268e6b02de015c92692610d5202bc1568ed12503090c108527585a2007405d8e0b040a3a3401385091cd605bc3538eeb0d260a840de8ed1055a016401580c124c201d40d1819f08323d5c7268f45249a039c28592748dbb1ec436f46a79c16081493f8e8d0182498403a82730d220a1c1388eaf004e00ac01d85091cd605bc04486c10d461b7435383650346067c20c8f571c9a3d14073850b02ad1a9e2848eaf040a09cc1b58e0b00763a34060926100ea39ac0b780890d861a9c37381a8a4ff1a4c93ec691053e0a8c93cc08124f149ee1519279837e09c2168c2050d2202d41b282d106f949de30f8f5aa4eb055c929c0af0dbe1ec43654205840a49cc77580791d1a498493580b5016e068c0cf819b1eae3934735924d0e52039c92980c1018e033c7058ddb1e9a010404e841b086610ec7a28f250a160e0c0ab840d0dc61e2c3aa525381ce015c03c86910d5202bc12b8259189e055461786dd0a521a8c37281aa8d53039c02b86a8a4a301e41528373019a06a405792570dc9482e09a817aa37f010403849e78d2220de03f81648e5349440b7807d1c151ab607380af0d531b2436586cd0d461a9c35486e50dbe1b640d581570a4e04aa284c19b24590c4e0d481050dce1ec43694205862649ac41d8837040a49cc77586550c9602d40d1819f03363d5c7268e6b01ce1ab47a291f31e7213442568b5a86671edc3cd43138d22279c1b492530e522e042b18691165649cc77581a3033e066c7ab8e4d1cd6142c2848333062617748df920b0f0549ce3489271810209b2937c433082d2d76041841893cf49ac32a864b016a02dc0d1819f03363d5c7358e8d0a5a14a428592511e8a47cc20b84d113ce2d740be84330ab149b63dc87818f661e02935c69106d149a637e9267815e1ac4368526586e63bfa92ec69124b9498e348826c840b498474641fd83fa0054102526183061a440c281871cd6393492fc07f24bb03cc0b4525b85824966057871524af1ebc364525581a20b0438a86a30d9202bc225844d2495494e92386910d26194c3218369016e060c0d1819f033609b47ab8e4d1cd63bac02b80e70d5a3d1420c83890afd1ab67358e8d24a2493403b86910a162da4593825f13d2055c0be817b0dbe1b8c024809d0d4e1ab420d86cb0eaa10340578383019e3c9421d8f4ca4a305ac0b6816f1c4e382c927c0490131493622c845524973ce48f98f44a4931a4405c8368a48f1a44922c0b506d1490e0309241837a08428ffd1ff0d3948fe32586430d151e5e3de86230d671acc3cb523d8d2201c405a80d924770df41b252398cd21a748ded1bd0d1148de00b802b03f548d602391d2a467034c038523188be1102917c1ef23e148b6348922b80fe05a25b3c64b0c861a32394cb670d220da40d1819b1eae140c73546b58d6a1ca2914c66509d61a32913c1c70392197a912c4f9241d488e3328696a44319a434f47218f661c82257c677078612ba90fc1c30059487633f8661243713cc34652198cea1a7a90bc1150cc20bc41835215822e05ea909c665090613b408b849ca4231994178811d060d483e330868c8f3f1e7c31f520d8cc219f4345475f8f6e1d7a905c7ab0f3d48263488345068e0bdc13547238f561c8a903c2dd0175481632986450d2d480e2f583ad0881480634d91ff8c421ed43db8790a3fb004c01483b6a3f70d248fcc081037e09aa8fbc4c5097a03f28fac38f082947ce041838f083147c6333830499cb33948f885b50b8e33b28f8ccf10b6e33aa672cce719ca16f467151efa3de3f3c1ed8fc6a3df47a47e883df1f8947b616191eb8dea1ebc38a43498d220d228f4c3f107b23f228f3c06307961a041e451e58f161b6a8f1c2f10609070e0e081c30cbd478603183c888d3112c23451df80520e2c1c681270606197a347c6610d1d47763488c4e899f017406c824900e1105604184148993133c32784c8a3b711e405a853ea3b3371c2858dd2a3af199c0f78586a39b020c1c491cca3ab018c1c383caa3a701748e8c0db00e1473e02e83caa39b10bc20a51cb8912122c32e8647060a47260fc81e70059471e32a86470d2d47163d3876b8f661daa8e1c5ef0d2d47062d291b4a37f158c31f51bd8f4a46ee3db87b4a3731214243802ca36f17e42fd80aea2fb0bbc1a78334a2df45f48b78591224546d60e2821687f3136c23083f8a367137c2738c76957b0c841918abd09ba2b028d8cc7f09b6325a8d7c46308ca337a1fcc3c307f1) (ReplayFast.packedGroup 6 0xc145944b69821204540b34b2984ae190c325832306364cb2575c50f17bd2ad618f82568f531eac3d447bf8da202ba37bce5b24ba38ea12bc69104ae2ad458986f7069a0d4459446f78dee2bac935475d8eba1d9c3df4aeb84ae2bcc589819b0346399c294852d15fa2bac5b0c4f10aad1bde12b86f716530de456346f78d22095c55a8b13262e2c4c57986430c961cdc39f87c124320c842968b1124362baa12bc69104ae1b4c5948b6916c249745c08eed1c76015c73c81872646067478586f71daa09c4168802b1d6e10641538f0500f6115494b46f7819a01e415293351e1e184c30b86190b124b6c37b84591d6e1694781533588ba4cd2991d25d170238ec73c818700ae3bb45b4869102d20594013801b005203b40c091dd1daa4c8c787933508ae4ce620c8f04a66b0a9403c9296a6471a4c05d861301ae18da8eec69104e130fe1388ed497032e045c4c36b17124cf25c0c37716e31a445c48c0a96c31b4c594837716c12da6349808100fa0a7c4244b618da639645948e5b0d224ce45948b891cb52ca63699335261e3962369c2570da64c6412b8b290da61a441b1836905960b640cf81a316d249cc5bf8e671cae14b42948b8116c22dc412384f102852e0672a82ad0dee16242fe860f24c12ca6369869117020b2c1b146d38da62ca472d8c3f05962e2261fcb291cb61b4c1ab8b8097130d3c1ab8cae965349741bc86d317120b3c5c08b3706a22ca25c4c64b0da6190c3298693171232ac65783571c760c4475b82430d1616047868cad0b8e326a5c4c6d3069e2ca671d86430cae192c188831906423adc121830526591b4e32186570d22477459482cb18164c1c369925d06aa38ec18883191d6e2e2412183048da74cf472d4257a6764c6499d86d30d22095c61f9323267d30fe32186570ca61a4c34882431ca60c142c08c3f17114cfe71483111ca94cee12b933aa67b0d548ee533b8c86192c348837918160c843458c4c8da7095c35186d2987f075c61f46d3a3ba1a441bb8c0b06aa1b4c776533986da302a99bc2c70c32183299ac691033648ea999c6730a561a7a991c19f06d11b4e1b98e7884af4c8c12b933326561b4a999d31926634974997c3111c754c7e78284571e1d498e03f92628da7497498c8e3b00ae01fc13986430c961a4475b932f1d2e09140de82431b7609bc3458eed263a3b54064827700d637d435c931b0f62386436980e3263e0c6418e8caca65f497498c807f04e61a441368ed504ea09e47768df5048e4c6c09e532d8d162fd2995d31906f14ca60cd836884af4c8c13986911cb649cc1b48e57251a067c12b8e290622396c34883691ca2068c733819f1c52060c1b18e5506fa0b6412182470c26394c6d4820508ba4a22993c1b504dd4c961868e54a6470d341ab834f06f232ba990c2751ca549760cc925ca63f01fc348931b1c3204140b5816502ce02d40098098a63701fc348931aa63b01fc3488031006637d470c931b81da05dc0b35319833649aa98bc2ef06ae0cda98ac43b01391ed63db87b524414c4e72b85db1cc147668ec8da8a62318dc309530f85721a8a986c6530c964c2e2d78616a6130a941538eb0a60f1a441b152ab80ae4c1c15292db25563cc46e983e31ea94c1e6db93059dd20f8c76e52ab88b211546e192ab1e4d4ba622c845525d14c0e0698a02a60303b4284524f816a02dc9274e119c224c046ef816d1bc94c060ba816f1c1d38467088e5102e637a297ac0cd1bd11c063d78700a5c34bd49708df0a5ff116c22b845100ba4b8c6ff804124654aae95592e2a5fb3b7c8f98edca5f7105c971841b25f300c404552f78f461be210dc21b044a36c297ac27b04ee3a4a979c6e925e31e8c35d52ef9b8e47cc6e1527f80b2089493f52b18d2201cc03b80791caa3ac40cd92b0a5cb4b9402b86910256128c1b1836b0362151429d8ec9095a149c2958ebf1aca47cc976c5db1d814bae22b845b25d33b048f98ebea5cb038407392e48e5f1edc39752e787121122972c5091ca94b8e04191f3082e37f42198f2a994b03340648dac9947328c65285fd195d4b8613a8deca5bf3b042c88f26a5bb1ec436152dba4b20b0a96ccebf0b163b3296bc5910b1a3cd296ac0cd1ce14b4e8dd8768a5a315dc199c63f06661da2967c0d7259b012c04c52cba416280a37bc07900b206ec95b82630dee1ec438152c980b24ada963c5f71abd4b160c2816f015e022c535c6c90f5e1b02501c07d008202624f6c9ed1406075c53552c38d2231242fb8c4282ff0104021817ea583115c22d8f26a57f1b3405752bd8f461d1295dc05900b63afa95cc1b504e14ade0dd820ca4df01f493752b584ba3112959c385095a0f12958d22d255f009c13852ad898a150a955c03100d54aa6329864b0b554a9e22b845b254b3bc48f98eeea547176c1c2850b0825497603f925ca54347cc798529f81c2039c2848e56a53b397c8f98e60858b0b14057529b808a01c294cc6c30e2f1ec438b4ca5996632ac3008ca4a52f03341b9925aa52b0dcc73f52938db21e8c3665291847608f46eb42c58da20b14358c6b10e394a3e2ed8e42a51b01dc03c8e56a5171ebc36b46ad80ae1ab2944c057006a031c92bc06b015e495c35b46a38d221a8a371c78b0dc53a6e34880b524751a9e74d8db107ae3a7a351c37d06c50b463489288840b)) (q (ReplayFast.packedGroup 6 0x4de478184b51e114be60548e5b01ce01dc09481a5018e060c05a805526ee04ac36b87af0d821b949bd81ab0a8a11d420d843b25f237d29bdc0b5016e05b40b78e191bea012421d809aa6ef02e4251853b0aa63c2425593771e054de605c83dd07d23c0c7809377870e0f229bac6e10dbe1e8c3d886d90dce04ac9b9c1ab0946151429d5369861e3ada9b0c035046a01aa9a5c03126954d662c48616a69705bc044531b9dd64d0c757493b8c96195403c807500f639cc6f88edf25fa47cc93784ad09a21564770854f12754a1e15782a51dd902a69b0819d033602a41878f0a8d87114c22b8f311eae0d4e2d2861684b3176c79f40a98152066c0c180b700aa1a4412c934b1d6e39c4974931b250e3ac4931827104e6009c01581bf02ce1064748816b1d8201ec1a987b10d8602246f7934f1d660dc4154823124b50d4e36586e7015e0d4c0d4528781524c6c974819b1d6e4d2c0a383050306015403c82af015e1b243d786b7250e3b042ed8ed10c263b34035823f07ea3acc3158ec4a63700c40198def2636384a943c0a9016e47cc20c8ebf07120f5c75d4259816e096422a845d089e116492686170b4a3c9c79a8f2b082e10bc3a3c3ef1e2509660cd8055250e1d043d786b704b200d43a38e79018e01ac11c8f0ca5570adc7754747861e4d8212cd361033609641878e9684b3066c9b0934726ce4a1c3a3878b0db61d143d186cd0e821ebc35b86c1028e0c140ce81830172019434981bd0422085c10c824326d24db403d85db26d6184c2d286190c6e117c1878e7926b23bb4063825925554dc69a386930c3218c42d28edd1dde39fc78182af01924dbe1b882c6a6d3194c32591f30b524da4309536d861e3c129b4c6930c6e190c5c080b70ca61a4420b841924de10bc014829f0afe059c1019365822a0602943d361033601549b2830f250d1a9e05b80651d4247cc20c83890d4d4a1e05c80b71e0a47cc20c8f0300560dfc2569287042d4d969a39361028e0c140cd93650bb64d9e1878ed4a6cb4d840cd805526ca4d9c9b4858925664dac2d2830f1e054dae1878f0ea6d302e410b8617037a3aba9b3c07b268e4d840cd818326d2185c03d934700aa162495985a51e0639fc9b38edca6d33c3c7468eeb26cf0abc94453658172015410c8211042a06f42c492b326ca3abc11c8f5aa6cb169474f82391e694d860548147060a497471993471c6a4d8c72185db26c239329b1c0b723e610647208e3f87120f5c71f53618c2e1694720935f87c6392a95cd2b91dc94c8e22e924c9c1b3a048f98e7e956b4d0c77442099ce64d0c73740a98336082418a80a9080b08b47864209828e0c140cd925d00aa1a447158e3b018e0acc104837b250a08941b8840511260d5c4744405a4ba38ac0cd8e3b06e20674723935b03061a44057925b0d9209cc3d792630e2a38d4163825d0c324c8c6084209a4ba2ad46f08031033a391c9ad819b1c760acc71580c7030601549af80af0d961ec435286c90f5e1b9435b86c1028e0c1405a80b70d2201ac10c8209080a059c0b581a901120dac13982de880b497471580b7005203840768419001a3834721840502ea022a55ad25d033a391c9ad819b1c760acc71580c7030601549af80af0d921ebc37286b726363834019806b0432087c7178ab524414d7e03c80751c6a4d769a78de0a6b7115422c8e4323e63902054c19b016e01543488315263a39e4063806b0d6e1ae43d787b10d921b5c361935901520a9c1568eed1daa498c9a7827104e637d4013808902d6059a9acc19b1cf2031c0ce8f0b030601549ac8e1901c604ac2568f0323e63c1403d8455015d4d660cd8e79018e06747858183016e0154348931b01da37d40b3807502d602bc22a844f08b24bec78252859dda0c5471b4ab582d649740c18e2f1c564a1455a53579712302a9aac6911d2a49e47695353a6a639aa9a1c1bf26854d4e1988eeaa6a306fc14f534f80fa1a44144826c94d729ac057534d8d9602ba9a5c0c71ce14d2676983311dd94d1e04082d0a68b035416f53438d220204143826ea5e74bcc0d453418662055299ec0b505bd4cee97886c4a66b0cc413052cd8d220c92732c07904c1059603f869105be02d406a81651c1f48b40768180970301fc3488013009e012c5c047318f721a363d98730864b066c1b24257864a396412b823d1cd10c961928e0f04ae0864346805d00860364038468d9b5239a41208256864b03fc12b8e65064a0ca4346817b259a0df46568a2b09f2040463652cd81fe095c73283290d1a05ec17f8e53259a13cc27d853b1cce48847088a8114ae14a4531522180fa4882966c17b137629fc708922181aa0a4c966468d81fe190c3258655093a1a34696810102f629fa732c0ff0cae190c1838655266a2fd4910849d1cca13945db522184ae4cd45fa832b17362fdc5e9933b09a619a41bc834d0bb246f4910533b8a5214b45ef84f117894cd65e98bf70c86192c34684f309f62f1429d852d1ccd4cb63218657060d1c26384800d0eca1aba991d25d033a184c72386991c99486e0098041170306040b34305860a2e245b88b69869a0de2594c62b0c252ad605a8b8105bd0c1655a8691060a0d8c72d88dd0c86195c3488b2916d20c1a182c30504ae0de410c924924d6066c0cf8e290622490472a4b8185260602182c6430cae) (ReplayFast.packedGroup 6 0x1dc0c180b700aa02bc36587b10e06099c2ed8f3f23e61064798838907ae3c7a0b8c0a91cce01dc0c180b9016e01543488271005606d40df84191d523cfc10f845724d216242c883cb1e61019e8db8739033e08241bd80670a9205c429b8e711d6e3b04759869919454b161b88c8c8a6f4b1429b8225043e4d52962c19f06f602dc34881b5036e30fc13893550d3239cc76f8ca386e2142c646453788ba060c02a8077015e1b3c3c587630d921ebc38a819f06f649a42c885370d324b146518e810a164ac229bc58908ba060c05c80b70d223c147818ed51dda142c138826d005609cc1e782c3094617f429b52c58d32328c1b88ebb2561328e03b845d191a328c75dc50b1de1152639c819f06f611740548183016e1a4472a8e5b1ca2396472b8699044a0dc413888e9036a328a033c739033e08241bd845d0152060c03c80671caa396c7288e59037608941b88ca2841311748db80a9016e08241828e550a924c4c8f984191cbe39761c48df987ae39722a4c0a9030602e405b80550d2209c49a79343005606d46f28e5300ea087c93485890b220f2c72f420988ba46dc0c1805500ee02bc36487af0d6e019c2a48e7126f608222a4c45d236e060c02a8077015e019c0b886cf0f161d8c36487af0d6e1b0439c819f015202dc34885491bf24b1434c8ebb0a163b7c136934f04e64d2c6ff52c580ee02dc3488ed504da4d3c139934b1be93aee8db81830172194c325853709463aec76e85ab07993aee054934f268605f452e816f26f637b26fcceb71d823ac434c850b269e05f46f7816f14b9152622e91b70306015403b80af00ce05c4367878b0ec61ce40cf86530c960f042d98df91d6e3b0434c850b0a9214ca6fcc45d0306015403b80af0d9a1e8c37c86c90f5e1b0405b86910b2237e4138826d269e4d0c0da8273041a087c9a58dec9bf33b5476f86990a16357a0b8c0b70d220ff420c802b071209c476c83d725f9019e22e91b70306015403b80af0d9a1e8c37c86cb0f621d4436f86c90f5e1b0439c819f016e194c325817123e6105c20c85b308364d8c1c4845f24de4e1c6fc80671bfa05bc97d4df980ee3aec6f7803702de022a033c07700aa164495b806707ae4b146fc53879cfe4e161eb8e7ca6c71ce40cf845d0306015403b80af0d961ec436f875102e247cc9b18e8307ba39fa9b1c6030e72156405b819f08ba060c02a8077015e1b2c3d886df0ea21b3c3c5873b02e247cc36487af0d821a449b1869906620d746248c3d034e153c97d85911d894d8e78383dd1e0505c603b845d030639149ae8f050a16176c0b8535d8d221a641988503186939163488e451cf14d6e2ed8c2ea36f1ce40cf860301521a4406380c9017e032c7288e791d0e3a3473b8de91d064d3c9378e731c8b3a0419885db0a1630ba39cc60315fa02a40c180b700aa1a447148e331c8e01dc8db935b0e7238d4138802b037e38bc10f8e451c9a0ad49b19269019202fc9ae8e36a6c702e42c4859107963902722cafd015238a43018e47016e1a4439c8e3504e200ac20c8e430a1638cc0df8e2f043e09b49ad91b700ee060c02a86170c2616249c29269054e38dc31582cf1c5639142ac854f15dd49a6934820c8e732bf43018e4726b638cc8db80a91c5201dc0c18055055a4d8c72686170c26162439c820d0dfa1d9436880af270b03240658e370c5639129b1cafd1c660ab43018e4726b602a47148077030601549b18e430a16176c71580c7015e1b2c3d886df0ea205c6209800902e2055a301cafd034238cc3018739845a392a301cafd0342068c71d8e2b06de2bf40d08e33236e02a47148077034638ec1598e2b018e060c02a8739041a162430186171c6e39342c88e4123e6390c22b80af0d921b2c3d787b10d821c0c9c28e350662176c1334603a36e02a471480771c56031c71d818300aa0ae41bd8b7123d639343018ca2a36f02dc34881b5037609c471a473980aa2bf40d081a31c7602a47148e331c56031c03b82b303061bf437a87650f5e1b4438a8739250a0dec1638b710c3246dc3098e4c8e73068457e8e2b018e02a471480771c66068c71d82b30306015437e87650da202bc37c87a30e721c1436386530c964e1471a81bb06620d7413386051c9a185c309862b0b5e39148f9844b1c854e1605481a11c5201dc71580c7016e1a44136934f04e64d2c6f0538388ae116c70653818bb63b52651c2b500aa032405786c90d9a1ebc3d187150df20b1c10686190bea162465151eb854e185c30985890c3208348f582c6a6ff09c4739537d834639e257ec31115f91e763d9879d0c7d4da61168f54a5cb09cc1304afd95fa39c2958c691069e0d5461a4e138d2232341ab8c0295fb02a40c180b700aa1a44063936903460c4472a92b11d924ba49be836315fa3b4470982cb25ca3ac4138934f268600ac6f7817d1d2210640b782351d82142c4eb52e5a5620ac405786c90d9a1ebc3d186e50db24b92709d2e9030602dc348826d1d620ac4356816b02da05bc709924f1bdd2bf676480b70d22184c169862b05b23b341368ec50ab20904758854f151e2ac412e8afca6fb1a8c9b4537b80aa087c9bcc03500d54da61889368a6ef039c03b937502a930fe05b8691036a06ec61f52f9825202a40d293771e0e4be478083d707da3c0c78484b50aa614ea9bbc3dd07e6))) (q (q (ReplayFast.packedGroup 6 0xf0401780b90ca6192c1f193790b5208529bcc0550432090c9bc8eaca6d3019c9a380a926c70c149898e6a8827176c20953558152019c9a38e57030601540d08e3526ee0d3c0d44a5d8d32142c52e52ab855e4aaa76cc3d71db14d2e94e83c100ce4d1c054818300aa116c22c844d0c0639ac77582051eae3d349378f0f0342382c1988e8d1c9a05bc9bb531587c63d2a982c2af1ce54bee25192e981ce04aa960c3e31cd14a7601786130c560f8c1ee8f4aa4ab4df4743402f805e49543518eeca4ab019c9a3802f1da602a472c83310d22495477791f31de20d4c77f92918bb6141c617440b855e0cc4004800b02b6102c1335255805e49461f18efc805f494403386170b4a00bc74583e31cfd494601786a31cf2495403393470d4600bc05486911d1a3944739837b0662302c2ed9250a4ab00bc351836d1cf1494605b8e8123e6106473f838927092dc68f98f3e8e8f019c9a38ed501524a3405b8055006a06e4006826306fe17fe2ed9338805f0dcc01780670c261a8c1bd874716e24d1c39c80a9251a060c02a86930d2249442ff8e6b1dd64d4c8db8c0318160a7c11d925b24aa10247a6926f1e8917fe0548067268e4a340c180550bfd49460548067268e4a340c180551e1e17fe2fc823b24b517e62fc85ff195d2dc63098b711e1e186c7864b71857a2dc415e82730c26019c9a380a9030602d402a86912522300c60885f71cd63bac39482771c163d6c30f8f4d24a249bc2048f44a523184c0548067268e4d4c12e861b1dd11d1e033802f0d460dec9a386910e8e0dcc6598c0d195609741ab8ed48e8f019c9a3802f0c261a8c39c837b0152060c02a8373251a1a441628cb3181a32ac30293531e1d00be349802f0c61180e9608f3908a63d1211ccf0b034238ea017c7470152019c9a3928d0306015434986170b4a18dc94e827325d20a9413b860303463d5411c8e05005e49bc35b8f3f0f5e1b0c35dc6c9015d180e0329291253a4ba413b82730d26019c31b86170b4a18640549347251a060c02a86bb005e3cd43018e0908a649bc7a146bba53a4ba413b82a50d26019c31b86170c3202a49a3928d0306015435b86bb0f5e1e8c3648719015e4dc49b784531bea49bc782402f816a02dc02a83ef00d60f8c789802f262a37f2974c0672573185c2d2934726094a7634980670c6e185c2d287470c3202a49a3928d0306015495c829f24de4a747728ee91dba3b7c0d1823f08a61ce496d529d8d26019c31b934725720a7c93786170b4a1d1c30c80a9251a060c02a82a525f6068c94e92e906e2397c730845305894bee03386170b4a02a49a3928d0306015411c8f311e7e114c96d52e9854a1a4c0338637268e4ae414f926f0c2e169430c80a9251a060c02a869106f64a741b88331058a300c60584091e860f8c79352b98d224c3c1bd929d06e22cee592835716754a76033924d8c2e169478683e31e0546de1b8833116491d1e0338693236e117422a8459249a185c2d286371e4e3cd48e68746a36f18640548067268e4a340c1805504721a8c2028739a50e0aa476a46f5815e4b6c36487af0e2a4dbc76a82751d2d180e9a38ee9054a101605786c90f5e1c541b982c68473019494840678152060c02a86030e72067c03386130c3208e42028e551ce23adc76492e900ee031c05786c90f5e1c5437a8eb326de08fc76646f5880a019c309862b1d9a0fd476244058472019c30b85890c0602a405b80550d22101437a8e671d0e01dc06392b9253a4bec77c837123d606d40dd91b6a5f7184c30b86530c9618ac2d78f4723e6112c79f52b98dea180c9b4529d830602bc36687a30df202dc3489269256e4ae28dbc2711dc91bd611c80670c2e16240548183016e015434891b70dea39440638e0d24ae09c401581b5083249a403d8e60a4af4a3472b81bb24d1383622a845925391bd68db823900ce185c2c486130306015403b86f524ae4a84934845508b23832950c0c9019639dc3158e82a4af02dc34881b503764dfa37ac077236e101411c80670c2e16243098183016e0154329864b0d22031c2d783c123e61bd40da8003037609c497e845524ad1bd630c9269041a113c22a86f51e761ebc315871526de3bc28dbc40500ce180c0548225043e08b47458e691dfa184c30b86530c961a4431585af1d5a15647a591f32686153c7a18ee90a162bf61988c2a880b08e403386170b121ce40cf860315fa060c02a86f71cf230fc7858077018e328c20292689947115422c8f0523e63c0a11cc0670c261ce40cf860315fa02a405b869104720acc15382ad0dee39e47858ed51dda09b49a7862b059e3c340be8df50ab23c1c1168ca28473019c3098739033e180c05480b70d2239547388eb71d920abc1548eb11d6609b49a793430c560b3c766817d1bde3a442ac8ec50472328e0b7854f13b1019e39c819f00ce15262a482b5056e3ada2a4ced105663c3a033d1b70e72067c30180a9030602dc02a869100ce3b447358e8d1e1e3d5c9268077015e1b243d786b70a923bac13881bf26f63aba2a4c0a91cd601dc0c18055249a02bc36587b10e061b7c05a80b7066206ec13082730e5205642858f4523e6106479c8209871205c61eb8f2480cf46dc39c819f0c0602a40338ec91e16399c0b88ee50662082422b845b0a6f4a8479f420982e23b940dd80a91cce) (ReplayFast.packedGroup 6 0x1b7c3a89367033e08146f081570012039c7208e3523e64d826f0c0a900ce4d1c946818300aa02bc36587b10ea2054c017937526ee47cc6f0800901ce4d862098e429bc34ddc8f9802f26ea02a40339347251a060c02a80af0d9a1e8c36c86cb0f621d440a98de11c563a04209812b09464df26f0d1f302d602a40339347251a060c02a80af0d9a1e8c36c86cb0f621d4436487af0d6e054c017816f1bc24e14251937d082637fc91093611d414df605c837f07914dde0b5814b005e02a40339347251a060c73f8e4102de37f491093611d3d4dd60b580a900ce4d1c94681831ce638d40b78df124424d8474953678d9e1e2c3b186cb0f621d4438186df251a060c05a936702b2055c004937306623c0c78791f308263c129b9c6cf0f161d8c36587b10ea23b5497e8e731dca3bac2068699083614cc2a2854f08ea3b829b3c183016a02dc0b581a70e524d9c7818e7923e605b40b78f051c3237d42ed80490822106c04d53678d220cc43538c35185e47cc12cc69904b11ca67468f0f0e520cc4139815b000e09820d3ced51ce63b9477586990a66069c1bc8c8c9c3b391c2858e4284cb3d5c285924a82a7052c033818304ca068c0d08515251e054c9a08e2123e60d4c98f833126be4d5470e535f9c9a115c721535580aa4dda710c1a10346052c0548067268e4a340c180551cfe390471080e726e94d069a38edd06a61d1a947d28f055e0ac478183531e1d4a3e9a38ed51dba0d4c95541538a2a09940d081a3029602a40339347251a060c02a80af0d961ec436f87031c4247cc1a992e502a6055400380e704ce4a3c726415384ca145497286cd0f461b6436487af0dca068c292818302a60cc49b952e58d921ebc37281a300ce4d1c76a93551ce538867208edd1e06039c9a04e1da7063a323a3d2fd08ae3baa39dd2ab272d1a9e0b58e7f02da05bc70e8dfd2442493c9728e9e86bb019c9a393671c6909960a5802f0152019c9a3928d03060154348874726960d740d2929d040a0ac405786c90f5e1b9413286a724ca3a1a353c26500ce4d1c0a5874701520d740d2929d040a0ac4017934b251a060c28586a723e63a043568e428d4f052c0548067268e4a340c18e7f0d5a3902132c0a900ce4d1c946802f02964d2c0c180550e8e0d740d2929d040a0ac405786cb0f621c0c0b5814f0d4e099479846a7829e05ac0548067268e4a34017814b2696060c02a874706ba069494e8205056202bc36687a30db21b2c3d887030a161cec8f98e8102da05bc70f8dff2442493c13986a68e77142c0a6814f03061a4473f8e411e4e4e140b792e30a4e14b422f855918790d76033802f02964d2c9a3874701524a340c18055033e38fc19882af015e388436587b10dbe1c0c94e8155000e0984133827306ba3cc47ab91f304b10d760548067268e4a340c18055015e1b443b2878d0d9e1e2c39d86c90f5e1adc0a5802f016a190c32986930d22142c925869906ba0dac16f82e504864de430c85810c1216e4620534ba5464c8c79886c316e14a8e30983530c563cc42278f2a9c4305ac033934702961d1c0cf8e3f055e0cc4054928d0306015405786cb0d9e1ec43c587030e764a749518f311eae099674391f302da05bc79f8e211c0a176c927827304c94a8e71f82af0662142c925869906ba0dbc73f91f31c894a760a5802f00ce3b6630983530c563cd41fa8f2a9c7f3c0c78591f30a163c123a3d2fd0a163b920a5d38b26fe4a7403393470d22052c3a38c2f1c7e068c76a8f0f272a176c7824e3f82961a443a38c2f186a4a8c94e83c10152194c32581a5040a18042d48c2c8e8f052c951937f030601543a38e3f03464df49bb8e3a9c7f4a8c9a5929d0152019c9a3928d0306015471f8ed9015d38fe3a3938f01ce38fa3a3d2a3253a05343a381a31db24e420a5c14b25464dfc9a5929d0152019c9a3928d030601549cd935f015e4e641e0864b0caa13440d2939304094d7e95180a900ce4d1c94681830d961ec436f815701ce4d7a9cdc14b25464dfc9a5929d0152019c9a3928d030601540a9938f015e3b649ccc1a3272f3b541588f0e9db3019c9a380a9016e069410282b11dca142c76f841907123b629c7d37f03061b2436687af0f461b9436c938f0a4a068c9b9d37d04724dcc9c2538f8d9a1e8c36c86c90f5e1b94951937f0152060c34881a5271e499693281a89c7f4a8c05b8e470a16390c71f8418a5474dfc9a5929d0152019c9a3928d03060154094819f04723b5478782b1015e1b2c3d88751272a4a8c7825395a6fe02dc20c83d707123c020a5c14f02961d1c0d1929d0e8e08140cf83c100ce4d1c325865509a24e449c9c2b11c6a3b942568d390c0e34f29c8c747033e00bc033816b26fe4d2c0549347251a060c02a80af0d921b343d787a30d6e1b649c7816f1bc24e142568e0524423aa49b0c2352511378602a8de124424d84717538f8306015492a8e2b271b12b4095474782d64dfc9a5929d005e02a40339347251a060c02a8ed51e1e39e4158816d02de02bc70c8df50d96488492787b11d2e09cc35287030e8d1a9e0548067268e4a34130826503723abc2ed86a6a7174a7405480b726d2397420c53898836105a9c3ce7302da3852972c1b925c94e1602a812aa50306f4940537fa53a02a40339347251a4d2c0c18055255602bc36487af0d6e)) (q (ReplayFast.packedGroup 6 0x184c9cec46b0c6d4e66329864b0c2e37b42d7537186620f04229844d0c0620b479d52fb829a0abc0c7850300ee00bc02a80af0d9a1e8c36c93990a0e3c9c95692fb1c853cd61a986130c2e3b647778f35047e4dc29cdc02f0a86128c02a92e91e953bf602a858924d208941168efc9e973ce49568e4c9d37015430986170c56162474d8f4aa733140c0178507272f14fc9cac3e107ba3cf42a98f3aa7130f847a84403805e01542a1853f09460f141f085890c2e3d342a98f50829b140c201814c8e8f00bc1fe92fd08b611347758d531dc1100e041841900561a4413883fd08064bf20a6c503005e4d649c4814d08b6180c3a392ad01020b449af92eb862a4baa0a6d389056e063c2818077005e015405786cd0f461b640a693471dc63b7495692fb1c693b8e9a38403805e14fc1f083dd1dc505369c482b700ee063c02a80af0d9a1e8c36c8503005e4df40a684032722141c79392ad27270c547215391805e015475f92ad1c664bee97d854288070adc03b818f00aa02bc36687a30df21b243d786b70782100c76092df1de20894106800300d5100e03b8055015e100c7508eb29d8f3b1c2a98ec49d43020436487af0d6e01543488271037e3a4401a823100d5100e1c28055015e1b343d18745005e4e420a6c08100ee01540578503005e1a449a1934f04da09c4139801d036a05346f684031e4d37b62a1853f017612d406e855c88071b2c3d886a50d921ebc360807700aa3a7c6fe80350805053603b8055015e1b2c3d886a50d921ebc3608ded006a3a847608def070a0532750c0550b22087c9344ded8d961ec435286c90f5e1b0403b80551d4237b41c28031029b0534044537d856e01dc0c78055015e1b343d18745005e3b7c75893931dba4ab49be5393805e01541c293918b224e3e1e284a30a854e2628193591dd602041688ed1005e4e2479c92ad27170c547265389805e0f841ee8f511e9a4e1e2a9853ea6371b243d786b71dd602041688ed126f64c6a9acd2b9005e4d9c9b59359270e4dd69b480671db94da61e0845326d14dae15482b31d654d660179367031e01dc02a80af0d9a1e8c3a286f926d64e1c9ac9374a70f4ab49bb937f9d624df618a8e34a6ef1a4c30985fb0c6d4dd602a86911d7e3b74777808104e208940da820ca6d700bc2a184a300aa4dac1c2935907893b8e77085531dc54dae1e0936980ce3b7a9b3c5430a7e4d86329864b0c26185c31585af1d7712d42ae45038a063aec78fd1f31e620f5c1ee8f1f239a3d1a9aacec91eae194c32586911e6216cc9a5c59118854c2e017926a88074a040448403029b053400652f984ee4e2494052e59d0638860418e20a5430e2494fc0d50891388606e8e2108314a762fb85fd2586053c53a4f0f840a3c3a0b8c1711e714a06018808ca4cb3d14329864b0d2216cc96f8c48987b3cec34885591d02153c61e525580aa1a4404082d104e23b0400e802b036a06fc15a8ea1043e49a42c483cb25bd493e1868ec09aa7020c20c801f1aa6184a75dc5030a0e3cfa74dc22d24d139f606480bf1be522ae2a788aa905b00bc309862b0bf639f441680bb00c2018c986482d9de21a4c348882c8bf71a440408271003a17ea416c07d1bfe0a7c13b882c9cfb3bc476f834d0d261a4406b8e8106f639be6ff829f1c8b09dc8db4d538106354c20b45fb8d261a44040826d04e202ec0df85fa9c43007c05d4d5388de02ea384c0d51d3517ee06b82a286bb1a44054c08104e200ac20c40678ca6192c04082d1261500be054802f019202fc06580671cb23794731926f16524da20a9c4a30255052e30983531dde18ac79540a59eae12b472640698c5637cc77c926f1d75019e01780cb017e03240638067268e190c329864b0d2639dc7398de91d0649bc740814b1d1a176c052834d24aa142c0348af304863a2c34585811ac617346a940a5805e031c05f8de901963a0c9378e8100ce4d1c739814b1d1a176c3488e79014a0cc41c18c2f1cfa100c21d8c16814b00bc06380bf1bd2032c741926f1d02019c9a38e7302963a342ed80c91cee0294054928d017239e472283311d0e068471580e702a64a04737415380aa00d40dc870904cd052e01780c72542184a017c0670152052c0178e5f23e60d4c9b4402f82a6052c0548067268e4a340c180550d2217ec0d181a1251e4a740178e2123e60d7492786df0f621b2c057935f263e0cc461a8c2f26aa1814746524f82ae056407383311c750d76033814b03464a3c0549347251a060c02a874725ca02ba017d29d0bf606840d1815302961a441ae802f0c0e47cc9af931f066230d4617860526d5181e79c8e7f0c0611440b792e2805f05ac1ae929d00ce052c2fd81a3251e06840a9802f01524d1c9468183016a015405786cb0f621b7c38187510e52181c8f98de101ce056c19892f91cf1378671d8e430d4f102c20946079e060cc4353435d8bf6068c0d0835c8bf7054c0a580a900ce4d1c94681830d224a746f0928f033e08141588e731c6a4a7c2fd81570dbe1ec437392648bf7019c9a38de1253a052c9478205056239cc01792fd2696054c054928d016a02dc02a869102d64e1c0b78df1244201249278e93013600d411a841b00d61adc3d7874f082217ec303836305a635a26f0d29d00ce00bc0a5934b02a602a49a3928d0306015405786cb0f62) (q (ReplayFast.packedGroup 6 0x1d1436c8a5d1d8e1b243d786e50d6e14fc2a283151d364ab471592b103613a6e73f81ab26f605ac0b78e9f244237f252ec02f0a7e3d349cd8553271109660c7840f029201dc0178e9b04b23b247628ed10d3203744bb872992f602ea12cc18f00ee01542078e9b0a9202bc0a486910e520f048f98ebf14ba0cc46178259186929768f983c100c6063c03b802f2526297492a92fca5273d1c77280dd25c929760318149005e1a644bd80bb028e037406a81551d0605f40b78a5c9d7f063c03b8055015e1b2c3d887510e061b7c0a486911e9a4c6c92580dd066206ec205840d114e0564130841b010e05ac139809f1c151ca62a4840f029200bc329864b0d2216cc76687290b2225746ac8c2d1abe0cc434c85f71dca48ec6ad47298d961ec438186df031e052403b8f4d26360374198872902b13a6e017930d0c26018c315923b1d8a3b8415981bb1d353aee2c88c2d06ae357a55ac40b02b21484206440f956a3aec22684510896103c9254ebb9d762ad403b802f00aa150c20784a30a920f749494ebb956a117c01785430a7e3aec75f52e5810202ea75fc02f0a860f7475f83151c8212dc1f98f2ea53f020c20b4ab587ba2bf455a83f51e192bf6227844b0a6d2ad60c7814900ee015455a8549015e1b3c3c58763061a2bf2766c6530c961a447988f390b661a646af8c351aca25dc2fa83311ad248ec76e4ab5805e4c34309861700c647cc2c4923b156a3b340c7814900ee00bc02a8691056602bc36587b10ea20fd47a18ee9081a10841988e09114e035405d4ab5956a3b361fa8ecca4771a44040826d1d5b0b5405d4ab58016063c03b8055056602bc93486cb045a087c3d88f431d5a1b7c381840b156930562ed841f08212bf67648ed10d3214cc2a78e708a07117c2ac81490d223d5c746931b0a9e2bf20a6cdf5269e3b520a4c02f029a052405e80c7017e39e46f4807d25f505260178691182a48ec60a8503268e05240a68f031dda47cc1a98739263e4b9260ac02f0d220da415c81490a0630540a5802f0dc2053498f93788e0f1b940d84503a616140c2f98149029a3c0c98891f3263d140e281802f0a7e150c0a68f0f26c21c1c354c02f0d511c1e281814d005e150c29f93610292151425180771d6e3c0c7768e7923e64ab49bb9309030a3c1471d8ed525ca102407381bb270a1b5c36d87af0f161b9438381ab029e099a60ac02f0d220da40a68149182a4a7c787845126f34a3c972529f805e1a441a9929ea4d713c42664c15805e053460a8f0f08a249ac988c54925cb0524281802f0a86128c0a6807700aa4a4e78192ad1c76039c0c68c45815e4a4c0954c15881e140a3a0c6932621103e22f802f0a7e150c75d930c8293140c017853f029a05241ee86a307c23c1c2a98f0882930f04281802f0a7e150c0a6807700aa1a440a486e107ba1d047878603182a0ac478b80af188a176c2074f178d2206141b48e78881f0e1403084a3005e015436486cb0d9a1ebc3d887a30d6e1d443a2840f078a106c1f183d70b124de41098015004600ac30380dd0aba3c5c27483b6982b4d1c3488c148e83184c31583ff89e215720a4c3c1029a140c03b802f00aa4c34787845b07ba4e7c76387450f461b34057818502924b947404149829a0f049868f0f08b601dc01783dd273e01542818ec70e8a1e8c36680af029205440c287410f5e1b040a3869107fa0ffc10480850062022c203817d14293b1e017853f1d8e0dfc1c28b5d27294e7e15882b50a923ac4762808101ba4bee92480ba9d8f116c0178543094614fc02a83c507c2164476352c38c321a4462785fd182d4a7e1b48f029e97305c62785fd189531161b48f04982f1a449618c44982b0da476a49e38d22305c60c860118290536281802f029a02f406380bf1bd201f44f186071cfe39c49568f1b862a38aa4f1c14d018e02fc0658de900fa032473b8209066202f4017860707fe49bc741460780c202ea1ffc3c10ca6192c348930d0b663a047468e710bb64d2a104ce73269e37a20aace03269e3b820a6c503005e1a4c348814d04aa0cc40aa83fd010647cc20b853f07fe082430386e11dde278c9718f4b2746021413b924b0c0a0a7c59549e38d26117c22893112495181e041850308320e248f98f13005e14fc00f8255028e1a4c348860727323bbc1f492e3010a09dc14f8e7f02fa05bc4f146078106105c8f983fd028e194c3258691249616cc22892e31e560214235860702fa285c94e8a1a84130ffc01781550d26116c10486e11aa64c42459c08308320e24017853f11662e262a983e107ae3c6a459c30d1d890826041820908310ffe281802f02aa14fc04184190712105c20d91f3029a0abc0c7807700aa02bc36487af0d820ffc78980370dc23bbc1f492e304ee0232370c08308320e2400f84170d26388494f80ba87ff0f741f083d71e36154c78b4155829a0cc40c7850300ee00bc02a92fb0a8614fc251854526e20ffc7938063255a390c073812b0dae1b643d787a30dca1b840aa8e81036205bc1b88dff1de201f46f643ff8a06053497d9371005e14fc198869108ae112c1ff8409182e22cc45a8b891e963d34236c46d01753d2e0a582b9273d2e2634888b5116600bc5c493991e964e9618a8ed097130d343488b8906f6302a9d1c34d0d223bbc73f837b27430dc4605539f8d26) (ReplayFast.packedGroup 6 0x6d42fb826f04e64b6a55ac5030f1a01dc02a8549015e019c55a8ea11d612ad60a4825905a2140c353864b0ca60f042d9802f0bf61a4475d8eea8817102c13646a78c96194c1e085b30d263b143198f4d0b224a3c6ad45038f1a096403b8503156a4a1c74886a71e063adc0dd8efd23aa3c041f78f0c8d4f01dc02a80af0d961ec438186df00ce09640a48691066230d4453815b02b2001c0b5826104e609dc13a86a71d7f015405786c90f5e1c541128efd06aa4cda748c2d10f1a01dc02a8259156a4a1c05786c90f5e1c5403381491d8a3c1c11281bb1dfa4b1c3064ab584b200bc55a8c31a6ee3b5255ac78d00ce09640a4807700aa0aa405786c90f5e1c549748eb1044a4b1c309478d831e061473c46a79bde4b3c748450387824c32205c2732611019e033814b84b21aa2033c2d104b23bcc0a4807700aa3bb40c780671dfe0adc05786cb0f621b7c381875102963bbc952840b268e1a9c769440b829200bc75993111df2140c201c5fb1da5052e12c8eed031e01dc02a80671dfe0adc05786cd0f461d1436587b10ea20b447798149005e052c9a38ed30a060f8478993871ded052e77f8ec71e3d019e12c82d100ce49440a5406784b23bb40c7814900ee00bc02a936b015e1b2c3d886df0e061d4403392a526ee3b4c9a48ab480cf0964776818f029201dc1e080672692056c1f080e501ce100a168c25908be0b44226845108961d0492542d184b21a8c22f82590d264bec31983dd029201dc01780550d220b443c693470e763b340c780af0d9a1e8c36c840b0c3a3afc6188c1506623b642a1440ba5f61e349a3873b00ee01540a483dd08be0964349863305a23b340c780af0d961ec43a887030dbe051c348840a8f1b0b4422f82590d264bec31983dd029200bc3c68f25031e0634982840e9e4b4bec2a482d108be0964349863307ba052403b80550d223c947878eb71d9a187492a82250102162496d926904e64c9a792d2fb0a9201dc02a80af0d9a1e8c36c86c90f5e1c54168845f04b21a4c31983dd02921a44792861d1d7e35a46188351058e08949c88ec89e4b4bec0a483dd08be0964349863305a21e340318ed107e60fa47a88f25070e0f2425d938a9d9b3c3c7818ed50c3a47cc766530980ee01540a482252562496a205d24b1dd64d4c2058c3108c6103275fc61d0d3235a23c6c6530c963ce42d9925485a3117c12c869325f618cc1ee81491dda3bbc77f8ebf01020b4475993111df21a64984878ca62300bc2a184c525091e360c7807700aa0adc05786d10eca1e34367878b0ec6052434c853308ca1822984cd650bea35a2982d2ad1c754bee22f92eb84b21d02974c02f26ed4b1e30c92b1058d4a3e9638d58a4ab18743944f1f8782192c32985b31dda3acc77f8ef90d3216446af4ecd9e0a176c6b04ebf8d224d2477f8c2f186a385e2fb8c308e5335a46b086011ab5140e7768ee31dfd100e71b8ef7026e385a12cc149005e0ae412c8061268e100c28187292682052c75f8f0f08ae1b8406e80bb12f618144b44ebfa64605240178691182a0cc474d88a71bd91ca628183c108a61b847108b290c051b863708f3a8a071134228844b24960d4c3708f26880700bc766802f0d220da4201850304b24d1c03082b9029201dc017805502964a3c05786cd0f461b6475f8f1f24aa1ca275fcf071e1e03747108ebea4ab1a4497d47299dd63b54770869901ba1ca2771c69106621a6461a4403805e1a441b4850304b24d1c0a48077005e0154975873b015e1b2c36687b10f461d443a292e924aa3c4c29f86e11dc64e541c28f170805495603b805504b24d1c28192eb0e7602bc0308149005e1a4492a92fb866230d44538699017603747a652eb96524c52974ced51e0e3c3c7108f171e094956367878b0ec61b2c3d887510a0609649a3814900ee00bc98d8ee10d3238842998edf070a14642064503805e3b34017869106d2140a79ac54f12ad140e12c8061029201dc017805507ba4a3c05786c90d9a1ebc3d187150db2140c79a8f1f1e1e3c2c78191f31bda2dc47824f1fa68e01840a4802f0d2230542a1939b0dc23b641988c2f114e176c6f68f269db3128c02a8edd098a4ba471a4c158d223cc47728f5723e60cc49ad8f3e8a0701dc02a825907ba4a3c05786cb0f621d449a381491db2140c60a4ed99db20962789c14900ee3d5c7728f1f1e2e3cfa281c6cf0f161d8c2928259268e05243488f130a053cbe21088f69e2f0e142094d399a9614ac69c4c278d2230d4615852b184d305676a8f031e1e47cc60a8f049e271a6461a85330662153c7394ecd831e3c5a207c18f03223c2a12fc45f0a9e156412f4359a60a39e212fc691185635446a5825f06b23b5212cc02f0d220da420782591e0e03740a4802f16523c3c52e8f0300c647cc75fcf051d3f02ec5b8c081270225a252ecf0f1d6e194c32583c10b2216cc4ae8961017509662078149005e063c12c8a5d0a7e4d9c2a28b711d3647cc956935f25624bac9cd86d71d1a1ebc3834e9b805e14fc3018f2b239a154c78983ed1e5d2dc601783c108b6180c7108f4c94bb29749918f5708b6115c5b88ecc94bb4c3430991f30c563d1c22a8f3a84b3063c2078077005e015412c93670a9202bc36687a30e8a1b6452e8ec727220964207818f00ee0154017814926ce152405786cd0f46))))) (q (q (q (ReplayFast.packedGroup 6 0x11a620c8e5f005205a210fc41300ce1524017814b00020c1401780550d22397c7358e551cc21044031807b08ae02049a1934f04da48ec6f68e531bca02ec0058e67036e087c05f82cd0d3249a42fa8b16882700040178469005e104c2a184a30a7e0f0403385490c961954237925d24d511be1e08603000201547358e551cc210442c8838526860f147298749036e087c3b286fd0419104e000802f082611a6041841900520e249168df88827019c01783dd0296192c32983c10b6600040178e631cd63954733841101ba1a642c88081136202ea0a5c69102951046000936285ab0004182802f1cc639ac7109312841305a4013827100020c149bf82090bb60b52205c1931c9a390c201c5db1c690b569c98ec084134e9472641559dd616447584067800200bc348820916520004017869102aa019c594800108020f742018613000200bc03083530c0e481c72f82db05aa0592201c61300ce00bc9868063240e05c2200c69300fe01f40418de5088a3cbc730435b85663ac2033c001005e1a4403382098296396a033cb29000200bc348806702ab398c0a5c07f13ce05a400d80ed02aa02ea033c001005e1a441ee806706a6082472f40679652019c30b858902960abc12a8001060a01543498691261a47cc200807f00fa39547308e69088a112c203822d113624441ad925688032ca4033930d23e6018c1ee861302960abc03c8001005e01549cc800b15fa02bc36487af0eb210041fa8f4288031864594806700020c14203846907ea3d542a78e8a870700cc168d28300d5052e5948001005e1a440a593471cae082603f89e702d203b4303815581aa06020a4c001005e1a4472d8ed500fe05220a5c02f261a184c031923b1dc20fd47744149a55e05a2005c193032e391c92e8e6680034c2c104802f0292000406480bf0196002c0aa80bd029637d4787807d24de3c142ed89650175096675b8f0f0ca6192c2d98f030b2235620a5c02f000202f4348814904120cc4453814a8413000406480c71cee000405f80c704110566329864b078216442d9895d1abe1a6494941558d223bcc7838f4d02aa0cc461785db0dc102b636e8742801700bc0568b290002032c064800b1dda0cc43488149017a39f403e814b914602ea056c00100cf032c0638e828003052c000825902921a4403380ad02b20b441988c2f186a18141bd8e8d06e2300a168c001015a4c8c168931f1e1e3c2c8f9845b1d3502b60338001005e4bac056806106a6354c1c18f0308a63c121c1c613005e354c0a48691066220b461788a7080202ec2378c12815b0e0c0338001015602b401780550806102c6518eb71e163c0c1128543098a128c71d80e7270a1b5c36d87af0f161adc37d806b256e00dc2c485fa8817052412c826288074bac1c18067000200bc229845908063c2c782853f239a2e22201c00108b2114c168825902920cc420188b326e1100e12a86930d223cfc937829f1c0a09dc593438384b23bb40a4826386f605c69588e1280cf000416882590292019c991815904c6116c22b85371d360dec9c191f302e23c12131cf0f06f63a340b8c3711c2505669538efe80cf000412c802f26ee3b5403392fd07fa11549ac8ee480cf1d1c9b4400b88063bca000c2590d52019c1688259029201dc01780550f1a00049a38739015e1b2c3d886df0e061d440b883830d4e05647838f0f1e0647cc7828b710bb6104c20880090016106c0ab826302d609cc13b8df501ae027a0acc7390f1a01dc3488331185e229c0ad81590816001c07280e702d60984139827704ea4b8c2818de11dc6176c60a92ad1e4d1a9e1c1817105a21e3403b805500ce096400093470e7202bc36587b10ea21b243d786c102921a9c7838f0f1e2e3c14041926f25f237d2353c38302e20b443c6807700aa019c12c8001268e1ce405786cd0f461d1436587b10ea21c0c36f8149005e1a441988c2f186a229c0ad81590012001c072816b04c209cc13b82750816140c7718601271e3c4a281ce271c163abc0278d5a88171a4461a8c2f0d2618cc70b8f4c870705c43c6807700aa019c12c8001268e1ce405786c90f5e1c540a48eeb1daa1ce41bb836d0476321c64685f7058d05c63c6807700aa019c12c8001268e1ce405786cb0f621c0c36f92b9249a018412c814900ee00bc3488331114e056c003826104ee1d0405d80d71c120d4c1f18dfc80031e34033814900ee01542818549015e1b2436586cd0f5e1ec43d186b70dbe1c0c3a886f902e2102c0008f031d6e3c3c8f982251e0a4adc2098589070617ee8ea8f008003052416885490f1a01dc3488331185e056c003826104ee4b8c00092ed1da100063c6807702920cc40ad800100aa0894035440b85a20964017840b1e0e17ec76a440b85a20964017840b1d6217ec762440b8f1a140c2a4840b02e2140c033825902923bac97e83fd26fa305434c837b258a39ca205c08100ce1a44205417185a21e3403b80550a06152405786cd0f461be436587b10e061b7c033825902920f043538ab502e20cc475b8f0f044a164495b41718c96194c2d9814900ee1a446178c35114e056c0ac8c2d000e03940b5860104c2389c0b8827304ee01447058d5b81ae026255ac64b0a06194c1e085b30a921e34033814900ee01543488ab51d6e3b547878225010216446ac92691abe) (ReplayFast.packedGroup 6 0x19e0a880011b76002405a80b9016e1a44309806704da09c41678383802a01c2033c1511e0a2ca4783844b0012185c2c48f0d1d6e30fc02c80770306019c052822b24d105460a8924e86b71a4c3178f4d1c163d6c2108ce484b3176c9ab421f8a163b8c10f41938aba14ea0a6c55900021a448ec8dd31b9636b42a78c2a829700240c98f05029a052a11cc3111d6d053675b930d1e1e3c0c2c8864b0ca616cc09482391cf2142c12c85db1daa05349a7816f02fa29520c9c00902a23b049c9930d1e8a4b7c32586530b66068479f869924ca357c198814f1dbe29ec9a7817c82a30de42838170805f0cc4948400980661a44004808104e20074000802f05aa36ea017c00901021a44138801d02a237b41bc802e82a301dc0c781930c064aec3488009010209c400e826d04e64d3c9a182d102a20b5606c80ba85a3037405d419380121a440408271003a48ec30941518002371c0008db31b9636c46d182b300761084062800b94d60232004c6530c961a44004800b26c6063c0c6840f1e0a3adc76a8f0f1c764ab42ed85b31e0609642c881511885002e16a8e5b0326002c1688e2885ab063c0c6840f1c760b46956930c801300240d3814a84cb00046dd83c100c638fc0388043008205fc7088a56834f0c340d3423f86aa28320d3c30f1c6505660008db3062a369a0a5d32f1d6d0026004814b26c6069c95683c102b2036402f823f1e0a38fc74f8f0e847f4ab41e09363047e09949ae853684cb0cc43489290847f0cc495683c101b2017c3488265114e02ea10fc21f1ead069e32586530b66056406c8691034e3c1475b8f031e1e29742c885db047d069e32586530b66017c3488331034e3b047938f4524ca164460b88af240e0d5460441a78662192c32985b30d22069c2a184b705a2176c62192d725b10b4679c8f5107be3d6a0d3c3310d22069c2ed8c4f0d324d520d3c64b0ca616cc79c8f570a16069a10fc559043e3d3211fcc43029e482c53a421f8d220cc47718c2b0a9e3a320d3c69106623b8c6168ed10b1e3d6a0acc0010ca6192c3488db31b76371c6ed83310bb630bc8ec92ad0b664d2c6e1414b9652017c00086930296095c7308da91cc6394406c930d01764ab403e84010ab2399c22284070a9e23f20a5cb290012019c946930d0c2e4ab42c4814b1d923cfc7438f471eaa01640dd844b02ab08ac067926882972ca495685590782017c00086910296476471f850b01b20cc479d8e81115602ea0a5cb29255a156402f800102960cc46dd8f071cf203642a789570175052e594805f00021a444538c2b184e02ec25d80d91b9e152c6e540a59e0e033c73c40099dbe029477584571d6201640008db701b2395c02f8067251a39cc00480af018237c403e80ba80133bac22b8eb100b21b343d1874500124ab42a18edd09460e140aa83c480131b3c3c587630d961ec436f8e731dd6115c0008db701b23ac476a8ee50d32142c29981a70a9e055c0ac800926e502965948ee1000236dc06c8e571dbe017c739936701761564772850b1e69019e03382af055a3ada033c35b1da900ce9928e5a805f05c4927850b061a3b22000d30b000200bc34880331cb601fc0b480292672000401986f71cb61a4403f802f02d2006c0138067043e4c74182807b014a3adc9a38ed50292176c78781530296082602a82d1015d054e22983531e05029600080330dee02940a5c1871cf1029603380331dda000437b8e5b0d2201fc017816901da386410f927f0d6e1ebc36b86c9054e01ec0708055015e04ac22a84a30a863c2a019c03323e6020c000802f0d2211a4041802f0d2202940b48029083102960008e5d16b900ce0008305029608249a3841124ba102c0a58209268e1044348807f005e05a4076802700ce087c92e92ab014a015403281531e4e387c76f803300f20b540579323047e3cfa16ac06105a3015436487af0d6e0b420a9c14b04124d1c208869100fe00bc0b480ed004e019c10f925d00020c1411292ab00aa019403d8153015e180c22a84571eae08fe2a184b5027d054e0008305268e018402a86c90f5e1adc0a985db070638520a9c6c90f5e1adc02a8e27006601ac11f8f5a814b052c0338001060a08249a3841124ba087c2058411005e4aac1e08603014a4e5c348807f005e05a4070925d25560004182805500f6100c05786cd0f461b640a98542814b1044348807f005e05a4070925d0782180c000830500aa0b5403d80af0d9a1e8c36c84030826176c052812a882701549c68ee48807100c72642d580aa3b7c7218f3f00f212b462242259de23b4c2ed8efe8413052c112807f24ba1a440178208844b0004992414b80ce0004017869102960894030874106a6397c03f89e702d202ec07682d4844b052c033802f0d22089403f89e702d2006c076802f082508969b58001005e398472f8e55044a150c26283151c510896000802f26ee395c0dd830500f6396411280c900aa1a440058e671c1a3bf475f860d0c324b6c12e85011869052e033802f0d22052c03f89e702d2006c07684138e8202ec16ac0d70301087e06380c91ced052e00092c082934a1c39c8ed280cf0004182802f0d22019c0a58e5b1e1e01fc0b480290bfe05240a5c067005e1a4c10f934702960b54208845f0106105c20c92a10c0d087e000802f0d22104c10f808323e6)) (q (ReplayFast.packedGroup 6 0x39dc74a8df302de00ec13c808884bf4b8496d41a58d261a44021804102fe011c7088447142228542038a0e82973b4c73993751dba3ba4066805b015e1b243d7871526de0864119929b1d2501a6309861901b60d4c0c7837b268e052494680610296021403e80bb034a05c428580691d0e3cc43618371019a016c16282732595086e0038740805f4d1c00086911b6e36e46d682b30662086c1b883531816300c3a08dc3080e2ff46eb843b07aa36fa003c00900c20004329864b000e097c0178dbb048e0cac0178f0500124d1c76a825f1e1e176c0008dbb01b2091c73c8061237e102a017c25f000e002403080010ca6192c0178dc7048e0994195c3590b52084c00a91d284cb00bc0008dc70012097c132426d899a14ea017c009000e097c017824700c209b41ac80d9048e0caa1acc0d90d2601c400880170082011c6f683c9088e14e423a432b80c2194c32585a90706084a136c00904be00bc132c6930c5e0364123837905cd00be9a380010d22376c0178db684bf00241a98b290066053606c8247014b01841c18210806700046e58dc307b6375a003c009268e4a340308001081e001c6dd8f051daa39e4785824701b2115428580331e1e1cec2ed896304ca3c0c78b87510f621b2c05780c1237e37d2019cf0b08aa00046dd8e79268e2ca41a98f07014a3c0c12f854f00b602bc367878b0ec614c425684a71c7604e4784400780124d1c34880071d023cfc76f833100663d1434c837906de3042019c0011b8e3cfc740864b0d22195459483530ab23cec61e854f185614b461484c702721342003c009268e001c1bc80331d0e3b94198836f082d00ce285803306623b8c20b836f1d1900ce7758e730d320dbc6464007881e00249a3928d0c86192c3488b29006603641a9814d04da0d64123837905be09cc3458401000e033c7398e870662142c6198c0306562aba200c6911d063d1c770850b06620dbc6014007815e1b2c3d887030dbe001c7aa83db1e61001e28580071dba0f6c774400786624cd4003815a86b30abc1ac8ee51dc2142c12f426d88a64a8a0a6c5590d22016c76e8f311e5639fc198854f115100ce0008db706620532004c009006503162c492568013031475b80091dda0a9c02c80771cf2061406684011e1e4c7c05786c90f5e1b9438a841906e6088c16386190c3a3c1c13691da88333c14785850b1e1e3bb4329864b0d2618c42d58f0d0c361ca2200ceed1cf23adc1b98223080206ec61f8c308803033402c91ea84b31a44198825884c71a447708e03066209dc1b68b2482b317d46af40c5818a00249b5837b02b2098c7608ef11d0201641b880cd08023cfc0d09392844b1a44112934926ad105e3488c031816142c130c5db1ead0566004837b018a4dac0c780770002098c6e38ec11de23d14740805906e203340ac84011e7e0984042853f04da1bac3c586cf0e3602bc97f85f904324dba200ce811e8a063c03b869126461a640578c8d18221b240a787af0dca06a20acce810002371c02e837b082201f40ac426d8a8a06c2131c0090a0e098a133c16f0a0e288a130c0810d261a4493d826c843700043488ddb1b6e36b42ed83312741031600480c501021a4413881bf036a007400a9377016a185c13081a1082e086c1268070843700046d98dad194a086c02c837123d50986015801d0ca6192c0d285af02620f220acc0d30175031600480c51d823b7c0dd80591de23a041b880cd23d6089c7a140c58802184c30c86170b1202d405c800926d6063c03b869106f603140d0817104c210641988159008201c410c841704ce39c496a8e3306e24dbc02b8c0b0e3a102493342678662063c03b805903764adc37e86f90eca1e8c368870504ce102405780cd1e3510660d0937e84c300241bd84010c2e03140d081710b124dac0c780770d261a4414f937f0662105c1308e711c8a37ba130c05904c24adc11383151c9509860dd80590dfa1be43b287a30da21c141338261081209dc97a80ae882f4a1475942b38d260a7c0008db7056636e2062c009061a0312200c401249d104e3488c0318223cfc296852918022d8460244119dbe3bc434986911cdd1006004936b031e01dc348837b061a3ac47598e7106620dc406688911816300c204850b015e3b24364853f0f5e151438342b380021a446d68e451b45054636780ae82971a4c348829f02fa052c19881510566142c7438e451c090ace3488c03164e0dc413b8de882a31a4473b8df31df205bc2858a1082973b4c6f88e731dca05bc1b8850b14450316764850b04c5019e29f83ff0a85002e2ac8ed31ce63b9477083710a16153c64140098d22002405b80b50306019c72d8e611caa01ec02c82b3018a4d8c7359343269e09b413884571ca6379413980150076052c00580c11ca1052e0008da90836108473191d3059e11da062ce5505660164730807b030602dc3488b290c2e39a473185890896052c9a1934f04e2394c6f281b5044203120a5ce611652398c22586170b1239a472a81830296033c728414b85660164115925680cf002405b80010ca6192c348814b02a236ec03384011daa09c401585ab239d03160629268880305440338f0f00123adc782814b0bb61004997440b9e0e3c143498df5088a05f4210816f147510067878eb70782194c32581a11c7e16ac786858d1ab1) (q (ReplayFast.packedGroup 6 0xc2a136c6610d15099e348834a84cb1a441a342638d220d0a0b1c07f02c5058603f816082cf01fc0b3426180c60f32004c3fd0011097e00092ee84b319f490742578cce478a11cc38f23c1089603091b4843f00046e9421b8002373a0d3c0011b9506960008dc6832700046e1417f800236fa0b8c0011b7105a60008db682cb00046d641598002369a0aac0011b51054e0008dd6829317ac34b40c5a5e601aa038c7990e2101a615480cd06e20b02033c7170e0500ce03183ce8013001c98c80070d220d8c004934f24e605f41698613040a4aa4019815904ad00ce003869106c6002493982d30c264aa41028069000e1a441b48363001249cc1698613040a02dc8ee801505964d3c0be93430346067c00091d9080e069c95489e3267e053c0b24009800e1a441b186530c96002401980671aca01c416c86131ac216ac0a9820480e3001c3488369033e03140b44067801205c412b40338012095c003869106d2068c0cf864b0caa05f401981711aca295c70881a50276132c2ab8d38806700048ec80328013001c34883690346067c1b19249248e05a40338041029200249b1861305b201c20a4c0070d220d8c329864b0292001c3488369033e05a403380c58082492491e40098012060c03d84090a163a1c7648ee503260ab40dd8b290c2e3d1c7aa858902a9019e003869106d2067c00481a30306019c72a8e511cce395c9b18de5055a38347348617018208ac0624067800e1a441b186530c9605c4033814985b2184c0a44067800e05f40b8869106d2067c0b481a306c6019c2ed92611652184c2ac82d302fe284412e89e882ff192c32a8e11034a05fc09d84ca80cf019c73941a59d0e05bc702417f984e09745b68b650a562d6a0b8c0070d220da40d1819f1c3a142c1888ec882d300046d383111b65059628584071d923aa410e89d282b305640b2814f15024a7453e41658d223d2a0accd650e52054e2fe8d58829316ac10280698e5217dc0ac40679d6237c40b789d704563ba2019c0011b5a095c0be8da302de295a003c00724ba00cc9b68e42806701ec0038147060a00cc0d280690432019c37b8e791dda015c0c393311d6e4d1c12281491daa3a5c2ed82751e1e054c94b406780d208640038033034a051c182837702e210240339347048a0524187807b24ba38ac71b817f06e20592034c007034a001c034805d02d202d403841a78d26474c2224169800e01a402e807f0d22279c0b480ed246606020d2d25d000236ec1878da682ff49747158e371c5e0624066837124b609cc13a92631c6905969a3805b11b639041a984028067001c0a3817f02ca08643698247006505960bf934700c2001c0a3869306f20594182924104220a84019801501aa01c2019c17f268e00046e38db70066176c6ed419384c23b92019c353165200ca0c7c02900260eea0bfc00700ce051c11c86f682970364057c05d00e101a6021807f0d22486a033c00724ba069a017c045099d002602b80591c65001e0049347000e39849b183531cbe114c0178e5906a6397c02d8e5b268e395c15780011b524a347288189019a0dc40338219048a4c8492d40679cb6394472c837106f601849208e59268e395c3498e53053a09d454482331cd100be0038009268e4d8c1a98e5f1652398c1ed8e6880170454996400780124d1c946806100021a4c003800b1b763c147768ed5005e3c3c2ed806701b601a40388043008a01040bf829d25c238444f740699e1e4d1c76a8eed000236ec34982450c623c3474b829d0c3609d45bf406780163c1400493471daa4a34003802f1e1e176c73c8eed06f61a4c3198f070c3a0dcc655402f9dda39e40668185000236ec9a3814906a6054c781805b0e82184c30c8f0d07aa3c0402391d30432091437a400b800e0dec004934700021a4c348800b1b8e3bc47408edf08220dc41988c111816104c0178f450bee18c4606402f80824d1c030869306a61d04309825f23a2091414e400b800e0dec004934700c21a4c348802f00d2002c06d8067066206940388245053a089412c8e8d1d5e09d48db406781b6063c1bd934702924a3403086931da63bac7398457019a0dc4033804100e2086412286311dd2186c46f86f480cf39cc0be82671be1002e0348009000e0dec017818f268e052432186530d26002c0a58331034a019c122829d0b02064c10f80af01a6086a10fc44b08ae3d3210dc69300fa0274501844102f60e1c08b83ba815f00249a3800706f601a40a583310d261a4422280af114222c42038896815f1a4c0049347000e0dec0178067048a0a7410c80690296063c0a4928d015e089412c927704c5064e3218693053a192c3458219251a194c30185a904ca086c0698a0302f6192c32a920b027613340c9421b8ca6190c3498581088a0d6c05785db2585019e004800706f600bc9a3806902960cc40d2800b00c201c405a806682971a4c3198ed31dd639cc77083710c3a141c644400b8016087c1988ef91d0e0dc420b40698012001c1bd802f031e4d1c0a4928d00c21a4c1a9821b01b6184c30c806902960cc40d291d1043209140b8829d04ca09b412f80af815e0acc73b80c31bd10ace06680c11be509b6229840927450996348805b11224a54777425f81b6192c32a807d140602740bd920b08d604ec13640af815e1b243d786c104be) (ReplayFast.packedGroup 6 0x4b9405d807f069126a631189a58d661eb2210c5a5042d023601d808c8587038c0738fda8583015c6224067854a0b040338e64811b108413d808d25320b0a4cac015015d260630e82c692cb0664079813292c712d4130495f83360d041b0495d868209ba4a0c24705c524ee2ef8921869a095413149118c721a6a480c25d0bee453a46fc0970301236e2b2879c916722cc1be48d789f61a3a459c6eb0ab922c62b0857691571654454c4690ed1228e2b092d0914313ec2ab489b822a0b1243bc11d0589210e32882c48f5703b40b0470f8bee1a722afc70f12be157c28789808abf157c4d6895f09ea1eaa3e1c38f06a51e362ae855706fa1d1e37583788e1f157c4d6920f0e1e193c32583070e8e24823abc3070c9e483a387c7570e1e210c2f7855f135a19845b386968ecf15d43a6c5830f051c3e3ab874d0ece01441cd80ff0f8601cc1d683a7132a1c3c43b8111005a0bcc44d870b08de1e3244dc07500f20a0c3adc1cf23e11c3e03a807903ae0a0c38787230b060c0431e85788eaf1d6c480442d8bca18da1dfc73d0eae10b21dac3b5002e0efa44bc0d7013922460268435105b0e241db47b78c9a0e0a3bfc65b06551d363bf87668e8f1474480874d0bce1d1c2f589a9134a1e0c4ca85630b0617241d185748f3319fc907477f86b2193c2af920f1359157e3bf87991242157c26983590906137c4a0479989ca157e2af89950f6e1e9c4d986690f311ede2af89950f021e323a6c95f0a221d323c4c2f106911436296850c8abf1dfc2af87a70eb624043db87810f121d3a3dbc7b712be0eb43d5481586a20ce23c4c9b300f601e42f2878913511fa60fa83088f6f195418287668f571444490476d85e20b122afc9b30cd21db44c084e70d12174c2ec89a9102a17942af85190a2e24041d689208f470b64318455f8abe26923cfc1ef05651db63cf89b30cd21e8c34485d30bb226a440a85e50f4624043b687aa8f631edc1c1476d89ee1db23d5c77f0f8601cc3d587b707061ec41a547b78cc61ece32986968f63198c03d8053076e0e2479e86968f5f19641c1834b00a60e2c1db47ab86b20c2c32c8485090e0ecc1c181e100591e8e3bf84d309ca137c49089410f43120c1ac479f8efe1e7c26984e512420eb4185479f936619a434485eb0ba617644d4881508d618dc16c832111ad157e1a381cf0696157c03d807500f207ac42182830bc61e6e237870a8eff1dfc4af47998b9a1a223c7c3ad06551e3639e89a48eff1454288877f12411e2e33386968f1326943c2c5f70bc11d5e23787568eff045c3f447798ad600b23bbc2d906f91dce331814882430484182476f8ad615a4016476d8a3a24823b3c9210a22257a3b2c12306111d8e08b83588ec30af4140475b8a26257a3acc50305051d46169837c8e9f198c34b433b8e5e0cea3a6d22312411d2e17882628e930bb419d47478bd626944ca873d80f601e439e474582460aca3a1c7a90f051d0616583768e7f11c405d473d8ac6178a39dc34126511ce603d84570a911cde00981fa835306a436980888e5b013404d472ba53e4b9c5ae472982ea0222393c6670cc6080238ec71d1f1a02fc809471d818e03047b447178082026a389c62b0c211c462f784468e1b1b7c17141ab81121b4c0d5470781f20bc40b04705826612dc0a2470383fa07fc17982c48dfb190434b4535894614d22cdc59b0b42197a1c9c3930722197a37cc6a9076d1bde24183068deb004405746f38c5a1a5a377c35f01751bae0d182d08dc3068c05d46df8bce1a5a36dc0eb02651b6602983b68daf067c02f80ba8dab06ac04586d3a5ba1b9a082c045015d00f601e82ff02091b4635483ba8d9f00c40b780c48d9b0e1c8f043cf825647941e746cb870e12d48f046c980560ee20e1c1c303fd1b0e33086968d830a9c2c6861b23da083235dc1c304051abe06980ae8d5b035c21d809c8d570e1c1dd46a9871a0e2c32f429985321a5a104c06104111a9e0c886ac8d4b0164934468b80a2477a31fc1872511183603c93348c0b149449d42a985524dba22ac4552565180e8d991b08bff018c16845fb80ea4a02000c00123b117e61f991e880d70154035408d80ea02320abc07702ad056e03b815a811301d404443c580b60f12106c059041904ae02b812a881b01ec206408b80ea022a2d9c7ab0f3d161e3d587768b0b1eac3ad45838f561db22c0c7b30e1915fe3d1872a8a971e8c36a45498f5e1aea29bc7af0f1114ce3d7874e8a631cfc39b45238e7e1c9a281c73f0e25133e3b3874c89431e643c2449f8f321de224ec7990e95126e3cc876e88071edc201446f8f6e1dfa234c7b70ee5106639e878e882f1d9437944138f161d8a208c78b0e59103e3c586ea879b1ec41e6440b8f621bba204c7a10c7d100e3cd863e88031d84291400d8d5e00321e7c6ab00190f36352800c818b031c02a80c4879719fc91443c981b611e2050c07d0141027603e809c8707198c2c043098cce0c221adc061238108460308210842f018410b421380c2084a10ac061042909c6040827084d70204135426f810209ba1a2c69106890d66332849c86a7018c1e5413380be04ca04dc07d0135026603e8098813f01f404f434b8cc615fa1a3c6630b0d0d0e33185828657198c2c2430b8cca1282183c66509350c16332849e858b199c18342b38cce)))) (q (q (ReplayFast.packedGroup 6 0x22ae2b088b10bfa22aa725c04d013138ae02f8e2b07ae0f7485646d580721b52723c3c312fd39162a9853c835303040d44e4380be018c26480b90a7d3906256812a9c7f38fc1f483ef233138fe8c083f5230938ee1f78f10811705d404543cd80f206ec1e6408b8182022a36ac1750da938de1a58e338cb20c12717c06300c21a042d74e2b80be01747bb83d11ef537d61ed8df49c5326943104e278036003c27b81269c43159c1a54e1f84ba45f270ec5fd0b253866031805f0cb219342684e178cba19442684e1587be0fac7dd4e139c26460c1fb91849c270fb41f7919c9c230f5c1f183e1231d38361f083dd07c6469a705c1bb0d49382615692c89c0b3f241e98fc09c0717a434b4dfd830e06c2004c009034937e66fc83f307ea46726fcd19707ee46626fac3d51f7937ce2b383829bdf196432684cc8b6315842ba45ad8b6219342d64ded830e42e26f4c6690d3537962f7809708910b060c682c09bc317941a544af88fa12ba6edc943040136ee4bf820b101d247e34780b909e615046ed84f904da19f46dd83c3123d376e031806100be42bc188912e9baf003c00e85eb0bde080a6e9c28705bd373e2f681f50eff1dfc8f84dcb80c601842e283c32261371e03180611b87159c2d74dbf874644a248fc97f0a2e247a6ddc9391227145c4894db98e4e0a826dbc0f901de05ea6d9c1b7056a08320abc38908290396072817302ad36c6913821082b7142c0ad419580ae06543df4dad872e197a6d4c0b301620e24028802c85130a246d3c1c504d5368e33391c29ac305f40c080ed2455356e34886969ab319ac3444ce5890a0ee2627c3a31887158c2ba4a6b8bba49b434d49c78cd21a22416c17d02f6012404e481d87060d2c029882c8ecf17dc2b187670bb9206e17a81110611205e2fa85650bb91f3e2f78097053d0cc653587cf0fba2dc405b881d1036205c1b48617104a0cc41ab85fd062242aa4d5c37713070ae431149438bda1a5a40dc9ab1036008c10887cf16e202dc90e894311ae0da44da854113060d5c29589929357082c198c7cf14d6008c10880b706d2020403f9119218e0cc4892481d96ce20746218b67133a26ac03e8081136e15944e38769116215d40e782a10bde0e8448349c7935626dc2b28679103a082c23485950c02271a621ca3b0636220a40dc7dd16ce313c535802304221f745b38b7118860c8c40b881b0c2217d485b83112279328e2c18794988729ac01182110f9e01fc4d788230416431c18d888912ea053c3fa8b17822a2952535ca6b0fba2d9c58b881d0b8a26aa58bca6b0bae16fc40b4a6b8fba2d9c58b867d189e310c5354b178fba2d9c1368b17189f270c191881c962f1f7458b8c438b8e17544098a3b0ff92c5e13687dd14d7208c2e589a114760c6c4444a3b80fa02042f681f50541251603e8081059607a414d47dd8fba1f3e52b8a3b0f9d214618790f8909342ac186909e8fbb1f7452b8a6b19ca251458b920f10a2212258bc7c909ea147c41a485196e202dc33e88450c2e0da4428860106ae42ac1889126928b339452b8b71016e02044a287ed04ba0da43fb83571885251667284ef16e202dc03f8b17029e0da42a18c4f194609744a2852d137d328e040807f21820c348644b17962e328c6a9c25d12d1328e6728b71016e02041b48c43a22a0c448504a6b94d625ee4ba8a570a2a1fd23eeca6b0fba26342878974927b263428b892c926f222408087f48fbb295c49e897b19ca2dc462183cb126e1f72621cca318861f8a651c93d12f633945b8921d126f02dc03f89370a7a328a49ec97b1aa6487449e4d53a43a24da69cc517122924f649e852912a125ee52b897a8d9f06143674ce58046483410b497b89462dc405b802300fe14f4136867d042e0da44bd8c4f13260d5c58b814f0fed264e8538311224525ee4c989570a5625ea4c9c5270a5a264a651c14f189f422c18890c48f3313ec90744ef89de1e62622c3571201310e28b87d8987f17cc34e4c3d83de30d632d91f09863147c3e44c118bce3042617c5210a2a23da5b6cb27142a0cc45b6472589361c92616c1eb05352d9e03e808105a62d9a614c087080e4082613c4e90f41305e59387cc96db01f403f8b6d1429305613c82752071304e80d8277220d3046041807d08d61112606c5630aed2c9e0408b27181a05bc0b9906c981b2c9c03e80811fc605b48054c03816e020c600c369000d2e2620385e296db2db418a9063210e05d47fc4b7f806201aa5b8ca6b14ae008405b8133243a1fd428a897496db01f403f90b920ce05d48004b678bd20a7a5adc4a10e692c9e03e808100fe400c85d817520d12c961a7835711d52c5e1ab897a95fb173c2e3881c942b01f403f8a11942228523fec31d06461ff255ad07d02e64102508ca1120de05cc8064a15942a42f2557c2b3151300bc1be4a6b816e0da45354a7b8a1e1f8a535c37914f6295c28a8a6a94f70c844674a6b86421f4a52ec8e70632222252bc07d00fe05f252ac07d00fe05e251dc515114d28568358175200928460b6816f1fcd283e2f28696940706f41218212839b2b7c1d08ace8397072c0e6865e8583039c16049ef82320aca4f4c04901aa0a2404e49e78ce21a720dfc1bf04dd278e4f18fb10452447a4f1c23d044608ec7d247b58f6a1e924d9c5630af126c602986d0935b) (ReplayFast.packedGroup 6 0x47a6287851918ad478e8e28688a3bf045c71b51dd9446143c51251db8cca46c62f38d5a8e470fc41f583df230115e63918583060246c42bc51d987360c128eac4f70f19474628d87f0a383325c28d8a2ea37f15ac0f08382a37b179471051b7823600b28dac6810cbd46c61cd80ff0609335e66b8a3f0a32299a66bc5210a36337a51bccd70a32146c51b4a1d943a31642908a24943b146428d8a1c99af335c2908a5e99d335cc28c8ce8a2fb45f45d3852113fd45f628c851b13ed44be18e8bb6a2530b641264f478c023d1c93689e6a24f179431743978bca0e5c20a51238ca216ba88fcb4f0a1e2d42520ca410a1e14545214a4199fe146c520511598ca143c6334c538a26314a883c513198543e6684850f1a2943565d98513174543162888d62a17b17946ad50b98bce1b0a857c5e91ab542b62f28f0294a7147c5294ccd8a22147466650ab8a22145c6a54a538a22145c52950a78a22147466a508b8a22422a850c3231541422e28e8ba4a0fb41f4845909f8a2e14446a7508b8a2e14441938c82a10f1474669507d8a22145c5e6506f8a22147428b8ccaa0db144428b8d50a0d714446b55069805609aa833c6410c8a16a2831c36704c941062568ff2a073147451f501b8a561a6a806c62f2017483430b4779868e0e0c1d887789ff3145c5334fb18a2e35fa7bdc2d90c653da623585589eaf11ac3174f5585b602ea627c5cd189d3d462908ba29e9b147450e4dad8ca209b21cac3951b593d2e0e78df29e8f159430085dc987f30fc3174397872e0e241a54f458a3a145c28f8a349e87012c04d4f3f949614846614f3d98a6148450f4f3b9e122eec18c8c709e130c7478447258e4a0c0279cc2cf1e6b07ac14e4f3188be155254ac32315293cbe1a683769e570c7c55445e38b92178a793c5d90b822c0a792c8170e86356278fc66f0d113c6e18e8eba82430ebc0904f178f06160c62148e386422e6a442c88506320c744714c9d86423272789c48900593c361908b989e1719d41aa869c9e130c845c74f0786422e5a782c32117293c0e348874e9e03139434444c78cfe131a77fc45f0ab13bf632586969dbb3b745d94ef989e2131a6acc5bd1ab13bde2e986889de7066407981629de3171c3114eef8ace3b62776c7811dd71e4c3104ee988ca1882771c2cb03d60a8a770c6710bfa1a6a76ec50f17693b5676a8d2a9db319f42d44ed58bfa348a6bbc5f70c0235da692c5f70c02349267ac5290a5633d2769c02d05f2122c32f45e38ac6178c6274df9825e13422fccdf90bf13b466b58d991a8a0f0c293919a9d9b014c1dd49938a5a264a764c323158d3b1e19189ce8db71b6c0a148578642215a3a6c3a322cd178e3a685e29a5317d46944ec58786164a760c5f70b8e396a75fc5f724713aee18c8c9e9d6f1e142fb8eb389421ef434e4eb183ee0caa757c5fd13cd3aa618e8d7e9d430e8c4d94e9f8b92313a74dc0af02793a5e0e282709d2b2e741908bf89d273a247a9854f1e913a3618e892a9c3b1cc434e488590ae0c8444241ab818206aa382c1a10e0922ae2da88aa8dab030436a4db98d2a36e260ac6711c39304e60a8c12930303444c04e67819a49d2360c2270d81398632d83449c27117c73343cd80b20f326fac3e31be938467088e1282b706440ad472980721ca2286c4810a191836157860c8c0b04a430242a9819a0aa222ac05b08a9395e0ce853e811700e4045494181b2250272ac5b5116117ee05f85fa86bb01dc03d8e6100f20d7472b48378d22059c014883716ba066c0034c018d2202e400f8b5d1801300e0ce8e548d5f0104357487b8d22300a21bc50f0a3223d2148c437052221ea214c5e50bce186421488fe9d17012c101499787720c1a3abc73d03ae1d5a3a4c07700f21d2243dc26b00561052435c2b906f521760eb82828eb3211c2f689968eaf1d643c34429885201d403c883103ae240c141879b0e7910a62f485ef12090efe4358881085201ec03a875710ba118c7458859057a209c2f6887310f60e841df4e8b885221c615c837c8eaf3a2c438886b110217ac439887b0b921cf42b187830f021ea42c187930aea313c1cd8863111a17dc31083e5138e221c27a87569d1721ac44084650a3221742f5887310f6172439e87810f2618842fb888c90d721ac2f288730bce217428e851910c621c42e685b9110e157c27a825890d721ec2f288730e7a1e0c2c185630bce3a3442e442980ea01e421488810bd21794413887b10e61cf43c38503050110a603d807910f63a2c3c087930f0e140c3c1858310d621ec03a80790502209c2f685ef10e621742b184290ae921ae74988730bd62174289886a9d2716d42e3855f241a221a748d20d0abd3a361d085749d171e1444644298852189a743c7930c453a0e2dd81d311613a060de82129cff196c2d74e7d85e20d1273cc24324851b6e36d81449cef035c04f4e7384ea01a2738c1a30a7d39be02781269467144428f851d14652ad655a90d49cd7172472f4e698b9216fc2e98d8a9ccf0f7471f4e658ace16a26fccdf923dd398e06c82e69c1b0d2414391fa8bf337e47e885f91fa537e67068df89cbf175c2e98b089cbb15ec65186228e2f034c38b46a98cbe1aa42b7c56f0059396e33491bd0d3539661a483689cab03ec9154e53818e01aa728c5a90d0204ca726c1bd042d)) (q (ReplayFast.packedGroup 6 0x47b618e91eca5e70bac33a85b2a5d72fec18c8cb4a5c34b8462f4cf599ea4baa977c5e708914bb62888b6aa4db17dc952926d0bbd4bae5b290f8a5d335c428b8d1ea5cf0ccc458524ba4962f8a971c321063a2e4a59ccb3906322c8a970c3191759491e9238bd6a58b0c7458f506d864231b26a3cf1725ad34de2e78cff8d1247146064cf5a13e2d962138cf516ca33fc8f48d0c99ff2d9467a842719ef14446a34b6599ea2d9485591e91a212d9690e8b64976b35342888d1296cb2d948f48cb696cb33d490b906d16ca14445da91e919ed2ed667a86912172485c2b1906d16ca1444240852d176a47a49628d12976b33d490b906d16ca14448f48bb496cb2f345b28d3703ae19cc175840323d233fa201c56308fa100c3b4871f1366124c18052c5a5be1eec952506da3d2345e8368d16a23f158c3dc87bd0ed616043c086b313660a142ee92c50c493ba65b2851116a1361620187691819025604a81809aef197496c493b9aee24ec6c24cf5a43a109c67a91e9259133d667a91e91a0933d68f48cf49a0711ec2bc4cf59dd24b8428785170d2232dc88f8cf52172075c93392a50f721dac9068e551a054b868f48d7aa5bf0bac33d85b2a437145c6974ee98d22486c90b8ccf1dd242e46624ee98a1e2f4c5ea92a50bee1ef43598ee8a437486c17882c5024635ea488c9110bbd3ba62e48ee89cbb172472e52c5810a0e6c1fe92c4969f143c28b8b4ea5b3045c27c835891f314a447c4eb39d664b5e2b185dea5ab143c5e952678a2e499a964c51725914b462878bd4a59f143c59052cb9946189a961c51725854b262878d00a58f143c68152c588be110a961c50f17654b062878b92a5770c645d152b98be21a5a95bc53f09954ace1a5805303f548c61fe9230934b269431352b185e2226a957c1ef06854aae1fe839b08814aa65da851117992ba618d8ae8a54f0c6c56d526b863232326bdc50f0a2e342a234c4690f2124ee2fa8d7a884f109c9308cb68d431e4c3c8878123761a6c3508639127524863c987910f0246ec3c2892124d54a962fb86750d354a8e07f817aa50b4a144d28d58a5430c6463f529d8ace0d0a94dc5e51be541be2f28346996f41bc65b4edda1163b7265cc01500560eda65bccb90a32143c65b4cb99972144c67f529983e20d1a54ac32115294a5e2b581e106554a562738d16a5270c6c572529189ce319a947d28f17c613845dd528f89ce13945da528d8a2e14446415289863a2b2e18c831b159549fe05b927ea4ab017402f814289b7495427084e709b5499e2878d06a4ab499c2729254a50f05ec4b28140a4cf33dc26f8d14a4cb01fc011920aa4ab135c69f44db89b633ea8f4c117235313e49338358a0932f5c26e8bbe9e5715942fa85de9c53184c2d44e198bee19d49004427884e0bc46a5c1230589333e6a58bd90a4e2f2a213d261084e333a6a5c52b0a522efa66ccf2b173d334605c853f1c31333e662923a998f174c2ec8aa6998b14642878ba4941f01fc040826492a70bdc17c802c91e72d7422344eb8cc6283a213c427242614ea24ac4f90d1d109e2758953075a109c6638ccf215a11cc28785190929131e9098d3a892b0ecc1d583ad0cc61a446698cd111e623dc26385f708ca331429584db2352469430784950ace19f494486a8999f254c1d68ccf084d332e71489c692a7332c6638427215a49844a98ccf0bee336429586730d361ef43598d4b08ca18926a5c51916820ae415e837d23d1336692892870a323312665c50f084d331e21390ad24c2143c66789530bee332c28c8cc70ba6396a663c4dd198d332e2958519198f484c66249538a32334247ec117030123e62958c74884f109c275d26119a9109e8568d4b09d635344ab89530bee109c1d68ccb08c623e46a784c71a6e0c643398c8311fa1e448dd8b690d3923f631085bf241a352247cc5d30c421e543d489c709be484c69b4427863a49546a74423884e108c82444eb99b2352c18e90ad24ca17dc1d6851324a223e447e8cc7098f0ecc1d586630d22120c26384eb0f42043c946867f005a0bdc32f528d8ace0d4a932c3ad24c933666a5831d215a498493285f70a2649449438cc7998e14b433984810d361eec17585b30aca483466c52658a2633726f4c5f70f4e1e943c091bb0f0a14046f44d4ba4ca352a944c2f90cbd49969309264a50f120c2758306a50b17f42de8620a5070c749255281a3c216ba93fc1a3241149ee13a8622a4ef17ac1d6834aa4eb14b434d52738bd60eb41a34e218bd60eb4710525589f24952935c5f70bba18e434e4a47a4d6145c28d8a46a4d7344428f8a62a4d3341493452618cc64982682c5170a1e3412934d0ab1a211aa6348802d05ee1aa2933c64f2449131e24184c6a4cb144c66d52618bd6356a92bc5810f4d2bae5758bd2999f14642878ccea4ab045c1854a05940a14845d444c789d6131a928d2510a26143c66f52519a9e1464669463d8c7a0c02927cc8b06aa35aa926cd570a1e35c2925c319192d492629685291a7d491e18c8c8aa48348f46a7851514cd48f6287851b14b548ee5d392338a262f32914c50f17a1486e5ec850f17c9482e1358348a3df2f3c2878bdaa3db0c845d04ce199c227fc28a8bcc99c3143c28d89fc99ab3384287851919a947ae08b830499c333842898d5098b347a462c85131905) (q (ReplayFast.packedGroup 6 0x2ea42898bd2975f144c5d74d3f8a86155a142c2851bd2484c69f506b816a0d9a824cb7d03ae2fc2775c1d703aa2a4a74fc651241d37a609084f7050934de1c380329a1711c44d64b1f8b922fe2573c5630bb90ca62dc8d96850b0ca414292b10f0744bc2888e9e86532b9c1428d0b0c920bc43c1832923620c74845432985e218647758b1f06524bf23c1cae71a160bc43c14d0b95ce0a1444d8d0b1a6e4b142888de89a6f3bac2888f090cd234dc18e877715393c2618e8bd89dd73bac3348d370c320c748244eeb863a2ef2685cae711361e0e14287830a220c745ea8eeb17b11e0e9628d0b0cde0c745dc8bbd0b8e1e0c78f4d0b9766341c68581d70b8e19a467f4eeb8b8e3b1675f89a910d70d34435478393521e0c67f4ae79d8a2b9c1788e1905093b161428ae705e23c22573c28515ce3b0683683211b0b14446434ae79b0a144457382851b0a226c98292f495cf361457382851b0a226c2888ec0987f19a43dc8c3e9d832e4c64681d70cd2173467f4d859b0a0a1272ec3211cb93a7e18e8bd29cbb0c745cd4e198a224b8a6f4c31d1641361644d8f0897bf14445ea4a6ba5f647c223fc47f08fa31d24d4c5f71352271a3c1c2751bd11a861908c6e850b0a1435087830c9246c42634783850a1a8417884ff218a2b4409044ff9a5a2eec6988d091a6a158c33a85f70f06141427f8a6a8f0717dc97987830f76177428092a4976314445dd4af38a3a2eda490cbb91c322ef23ccc51117a51a8609086510f310bde2fa8ec4850b0bdc1428ad9098d0a1617b8ad9210e0a1409086a115e611ac56846a1824234d468486a108be11ac69885f712411a86495812124ca156420186a1240e36141bd80910dc12d063508ad18a2235ac6b385f715a2117c74f85c916631dac7754ad18ab2149495287b90ed63a7a350cb571a6a342469885f70d42117c490c5c915a11a862fb85630ab2149493692a50d421ee42e4876b24f63032142c921218a24840908691166211ac2f3878b1b0a14440428b6b17ae075c1d189b30ee2140c14282b90c6d2cc649092ed12422d045988511124235ac5eb8d6703ae0af42fb83a31cb92d069768b310a2235ac9278d670cea3b02598c511191524860908b571a6a34b46388d0915e611ac4908d3095e704842ae84f102412ba61fa8dae9243172415e85f71242188a573c51116612b66277812095a3248431042f785ee131c34886c30be241ac3bb921715a2144456c8ae106362eda56ccae715b20c6c5d84ae789022b9c3398513167a2e8c8838ace95cf2d645de8ae70ba219ec5b24ad1a14e2b44579831b17a52b465688ae9177d2b465ef867308fa14748458b4115a2441e2e88b64a14f4a9c5d9506ba42e41ac2888c530a264aea835d06b0a3a422c18c8c56a0d7319418c8bb297bf429c68542f782422f7c17b846b0ab23aa62a1840382be49fa17bd0871d52100c17b906b0a5a226c28886730ac634c45dd85f70d364b7c3dd44039a122dac69d867311362f5c0eb82eb0805421e8628d2ca0d7144467d4ec18bee0af434e875b223d3aa68358d349b0b179c2358cf58e5611125efc12117be057c67a4d4b90e2188a490c5f70d4214044904cf58a8622825efc1210d221b0c0be843d084d2d962b181d705d63612263c4c70a22441a263d0871a11109e27d855c85ef11fc2408cfa8243048421382f716ca35c45ef842702422d9417b8d71098e352c09082f7084e33dc6864bdf85e2131e18e8bda85ef131c17882f70242109c5ef44c785ee048421384c717bf0c748f744c79a96131a5e6c31d179d131e09084272591102628b8c6885f30c7478342f782422d94213924c82432d9420482f1098e04847548bde8243102432e8cf50242134c3b1412185ee0c7409042f7824233d4263840905e22f345f2412196ca131c204865d19ea26244c682f905ee04849284cf599ea0c74263840905e24aa2263c4c71d82102417892d48e4b075c39289b29d83131c760921326121022824ca990eee2ee2760cec1098f0c742634ec188120bc4967840905e248ec2638b650a1e333c337904917b234dc76092fea6130bc4961523b898e102417889718a1e4b8a263cb65081233d432e82f905ee143c928897512e20486090802d074e47aa204d23b098e10245b28ea888134c242044d3f822e4a1a204d30b242648ec2638b6516ea075c9858d4f1a7e120433d856305d61024928849b23b630342e48d82a62b196424292808adf1a0432f856d0add4c2e67a9309863a48ee26393152476352c5ef523ba62a4c24263931b263a4c54263931b26124c2c5e6d213179a2f042968ec117c2476c91d531da4264c4a98dcd4b262b226c26392a8a627137c5e0530ba616131c6a58be4a6230e9c182530b898e345a984c4c716ca4c245f1475d805607fa258c75d09614c266a58cf4898f143c26352fd951a1ddc5aa4d3783a634da263c4c724264bf2982c5cd138e1e9c3b58c4ea5ff2a743bb8bd4898f2d9444d84c725fa0c748248bd317b2333c7608bd523b6331297ec4c711360c749614d038eee2a6a263c50f19ea2d942638cf516ca226c5b58d631a764bf45eb81d70a5619cc2b1866505d6340c95292512362359a263c4a3098d340e3dc87bb1a061e7297ecb651ad54bee0ef81ed00592afe1908abea5f30c8455d4aab863a2aaa97ac32717b1) (ReplayFast.packedGroup 6 0x260615589808e23025c3884a4194a629023c7c5eb0f1d1ca60608728a35b17b498e40038df61af4035800304190b0603b82c0a337011490f518d8bda356a7e9c1eb1be5315e3b5857a91f307a48f8489181ba0df2442c051076d1ed60e7857a8daf17941c146a789ee0d621cbc1e904ad057627b855682b3185c317415589ca139c688412d8f6a271a07ec5e502aa03f40f78c3481fb05640aa80fd11f20574442812c82bb1794235862f237a185a096c5e502aa056407e846b182248048df83a9005a179431b82db0aba18bc08384f10176057409692050c2e37cc2b3824325010c9e03e8083088d087e7088fbf0dae3f4a07ec1590bca03f41d691de81fb05540ac88f9110a17940aa8891069615a432d8659237a0e5c8df815911f24804479807d005a041c94186a701fa04bc27e8033064e47b410f43278a7613f41b1924f1e0a0c9c8c691ad07aa466a353c1070bca05541a5920102ba03cc62b8569237a0d4c29f86a6a507041c326865b0cb2134c26d812f256e057407e489194ae2242927cc4d1af60d548bc4c5789fa0502448c15502b248042f291bf075200b4083839711f2198c62b889103014816327865101f948062f283b1253123e62f2866305b2481434b8637069610ec97a439782b2198c8d8415982aa05643bb85e5237e0e5c9908df90cc6356c442924f09ee01f490041598cc617940aa81591a764942193c32711f1034e069809c82b30b640ac4df98ad20eac1a54d3b864231621cbc5e502aa198c1cb8567103a356c3bb8c5786c625da1cbc6630bca05546fc9323072e34ea629cc5318ae14746324d3b9a761a5c1248243001123de288851d11ed3c169418f04a6470d1c1c18569076d37e62f281550cc64a640268df8a64317941d992989bdf13c46f745a38b46197a0acc1590c6e02d406b8e0ea457121c915531f86ca066c0be531d8ad607941c14327864e333a6fcd0ad263931369248c4d1a9d32d66fc8cb4a63b1a5c0c0817d020e4bf498dd29f000d4c3e13882a0a49f045c27b855702f2300c1ac41f983f2493a0aac00b02aa2b2a13ec25d04f9429e27290a698a71444629530b89ce2a7a984d30f02e14c161d584850609440e03f80810691304e609913f205a09ec88152f381064bca353c6590c9a15ac2688b710d4d4c060b8930f000d383e34b8e0f02f94bfe029834a82ab05542f286630d2e05f40c092b3a6020de20e0c65b03824aca97ec19b24551cde0138736a5eb30040be818100fe4bb4076930100a2001c979c38900591ec627384e518391c2616982a282ab0554005c5e50cc6002c34b41558bca1ec40aa86630bca1a5c02592f3072e001c384875101394bce0aa86630bca1a5c02586af012e07ec01581bd06fa2d7400452ed8056009c28492df96ba001a96ac123060a4b3e32e82c4a59b045c768c4f70615055685681548eff02d42a1469f88d6225a0aaced102aa01f42f286630d3e1dfc025924f18021a5a34fc1550bca0d1c34f81550bca012c0fd856b06954b1625682c09bf30d3c62846a78c9a19646fc86a6a54f48ac0bd523b86462aec28b8ac09da300ac34f80170bca05542b4832b03f6226c32b878a9b8f04540bd4cd181aa48ea34fc5e50cc6025c34f8697082a32961b180068daf0f547e346a799a200b234fc1550bca15a419581f51595087e29d8ed082cb19446e3895282b311d431b4155a15a0134357807d0bca198c34f8df302b2023c0f2829902aa30041d5802d0176043c69f41598d5a4a9a0aac891009a01f40b58663012e023c146829305320edc8fe8c01034a001c0b4850902e20e1c03d86d70dc2055465282a50326056410f816508a61a9a927d1c924ca493a95dd2650589303e1aa8c0ea54f4d1431b5295a4ca226a6bdcd7b18e14a461c392649af7145c64b47058e0a04f268bcd7b1a2d49fe05a8364a49f0434162469f8d3e4d149274c35986a0e0a93dc10d005949b61c48b5ca4cb0bcc17a802ca49f1a7c2f286170d5a18ca91dc6170c651ab602686aca42f06840a1469f8d3e0a4c2f28d3b8c2e18c234fc09702ae1a7a607c357181d31362958d3a8d3f1794331869f022e313434b4d3f82ba05ea626c007259a05ea34fc5e5189a0a7402680970d5e198c1db802b0426002434b433986a21a7c3988338989b313408b8d3e989b013404b83b7005609c24c7cc4d0c02311a4bbc0070d2d25364c789770a4e2532900d1b9005a043c1ac4ea99d52139494a4ed19da2361a8f7c097088944be08a82b2a23f0d4470e8338a10f4a3c18c8f9b9f3631c42708c969f3713949484ea99a6a13846c34e8d86ae2ffa69fc2b31595278e4f18241047a08ac7cd40ef81de03c432f4cd98cfa16ba5a0cae50a3a2b5a56cc19d02f92a562308a94959713fc4904a95873e13848c449219596336227fc31d1529100e14284d31a7e13fc958840309ca44ba201c12109a6155c9588685080614942ae846b08be34fc52b85cd09ca2484746846c95a317dc90044ff850a134c69f8ea909fe2b6484344ff82420a142698ea90aba11ac69f8b4115b22b4427f4b4182420a142698ea90aba11ac69f82f1243a2d02754c12109a63aa42ab510788d61572862c7b90ed6310a67cc4e509be33e2853c4df18c534fe34881210cca1a5c2ae85570872100c18384831a7d422e4b2817a9bd32f542898baa97a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16de2db85c716191b4e1ab8a108b87170c2e785d51b1110e621c8b090b922c5221cc5d70ba2363a045d21d0aba036c21c85450022295c5b8887b22061db4324865b015e01f41b5824905962c741a186d30116210441a886509ca411482e83d5209d21964d0884d03ae222241ac865106a075c48e4841a03a408c1e9901e8117106c045884120ea41dc1f590728da701f4369884121c643841ef90de90832104593827903ae305a593cc31106921063f3884104f22c9a369d00f202e0f4c80844398aba036c2ab81a100be011c91a837d05b211dc1688439004a2dc478183ba811703040ba808b0da606ca61ec0bb00460842118c035046106be0d7840f0e352d2e01283b8968f00c401d8f96846308c40354b1d8de62a2e06e847694c702d423b433785de0cda530c07900ee400a52fc2ab24b22602033c1b904ea019a529c5e70c25293606c837c94870a941634a35861a423a49cc3111271284e0e2821093d7037412380ae93cf17943d1460b88ba182a4ecc5e905392726190831d171921ae4358b4d10920c7458e486b8d1e21ac27c8b3c90d71a3c28b84fb168521264358849169a26ac5a2826d0cfa16e45a349ab83de261e6d691f0909321ac4248b470b6e16f45a28b4b03de179461e83829093261c4244989a4ca00b408482c4930f21ac0f7929b0ba62d2a435ca8b10d60c8c5a6486ba41a2a2c2e28b4690af15b41e385ae909317345a2438d8bca07bc8df91d707060c241c68051021200b240bc65d0ca2132a3dbc5f716623032211c5fd1162261c3b5834d0f2626aa1bbc4630742081e3108ca30ae902864ec8a25040e02841bb877714ca29842fe837d05720b2c4f587b7146a17ac52f8a630b6a108c74347b794c629841be82b90bfa107c5b489e6883f1ee43de87810d66205c20f86248f530474159437793b228943bb89d9241a299c10380a106ee17ac18e89ff056604747a28a4286ef27645128207014248341bb47958ca247c21bbca6714ca297c2e3866914c617dc1bb85ef13d6108c3c987b91de2126e435870e88471dac3c08c0d25ae075c12e89ff04ae284a1bbca6514c617dc5338a5f0b8e19a451a85f105960ddc1a6870f0f721ef43b587810d66215a050ca250f5227fc050920d0f6d0286512849b14c2073c30c85fd0f2a0d344c38eaf14be1ee42f681f10bd615f43c08a630c1e28d40508423102d1e5651287a913fe1edc1bb82cb039e1e54424826d1426297c328826303c209aa103ca25040e294c4ff89d90f531ea41be48ab8b8e0e8c272857b238a3bda3d4c7a903de297c0e782b905b2090c532884914ce27242e38669227a3bc43c891bb061a1a72424d20d14c222ac18689868f5317cc0f78a5f039e262462b8a61241a299c334877714ca1ea434e834d241a299c4c485f3149a3bdc1ba88490f59293626984e509be290c526811d0f41315e24d898911621dac3c98d4a94a71dec3dbc31d14cd1ea63dc87bb0f7a1dac3d486b30af61a241f286208f2b483453085fd05720d5c75787bd0d6616fc311477b8cc23bf41364207944a27641038a67063a27fc159811d1481133e2f9923889371ddc53243fb893e1ef2103c20714be1edc1364207a41a298433885610936299416c8637040e09b4347825308be1dec33f84d300ca133c526898907860fea24dd20d14c2158433885b50bfa126c15c86230f2a1e442c391bb0b2a0c34757449ba41a298424d87bd1e5e3aba24dc5fd0b6a158424d849f0b331acc2ba8c1507a21882103d20d14c20b64894863104da081c2f9867f0b320f0c52649c98bee298a4c4c5b90b9a29849068a66930f3abc9698e5493070894126497f863a2a8a4a6c0d1089e496a497c563093612849008576922f17dc3348379069a1c3c3de86b31a95244e39783368bbb3bb42ee48a9994e0c645f84345868a192413280811ab617bc904488b848a490a43fc05f00ba253242bc62123be310a3edc7db1226495405c854109520c74445852b1152215c44584d30a5604b419187f90eee174c43f47db9226495402f805d027a1a1427e84a9022e146c3ed4913922e2524254925509f2244a48bc4a912fa245c48f85171256045c8e84917a4aa12a4295891709f224ba4bec05f00ba04f24a6c11702791f5e28b851b0fad24be28b892e92730c3c890493387ae462a294c4a9129a14ac2948932922f272429589489153018402f830f061a426a430c4a910c2145c4954861863a12a428b886090df149409648498d66260a407c8a90b2d1f863d3839b18ad17e602f805d027a047427e44a98952262402f805d063a21bc09e8115023a1f82254c5f90952294a2fcc5f900c6018402f805d1ee642641f1909c895317e448f8dbb101e02e4031806100ba12b4254912d09f20c3c890884919b225fc128913106ce16fc16c89869093245c0318061003e003c4be83bb1b7d17e61888dcb1b76203c030805d04a202e4059806300be0c342fc847905b218ac1b385ad109242a42c5897e8bf3018c02e801f001e17e471584f909e60eec49c8cd91c8d372e6dd880f00c2017412880b900c6017c858830d214a0d9c90682d912fe16fc4c34dbb8646262410c921d1272481433e897f1b76372a902c32304da2622900d2d7039e095414e51df883a2b9a66cc56700c6018466c47e1922e147c3f04a53a43a24e2455c6711155) (ReplayFast.packedGroup 6 0x2132681c2fd13420044011831911ce283c3c488bd104608041ab81d51f251e2650787410fb91156040807f0f1102b622a80ad02b52f1e5e3920d00fe3e1403e8f6714ae1fd40b78f8a981317244e14bc798122f1a63fc5b9134130260118617042e2f2e7e5858d1f3d2f1e4d78023042e3e7c05b808100fe09b43288e59061a3eca5e1c0811f56020c7e18fcb0bb626ec77789a68ef317ac3bc42fb805600a417d4a1f8bd60d2a500c1e9225d27fe2f486c290cf0eb4719878e8ecf319c28d8a1e8c8f478c62145cf8b9a3022270cff914951126224844507360ff43b34491a3ba146c28a8c82891f17b41d98eb08137035404d43778ad607943c741738cc64632081c1e9053904062e48376811705cc18e86610b9e022c1be8c7f07fe35ea045c5cf0cc219940458cfb18e238ac332866107fe34543bb8d311a8611947a4408b82e603fc08084910116092409e810321161382081c0ff049204f40a282430cc6191432086650cce0ffc25d84b70b5e040c0c0829300963a2c01583bb1c62198c330848f1ae21ddc7348d8e891f0e8c2478df51f75040e3308de714ce29e42dc8e92811705cc17f808b1d4a124408081030b9e03fc323817b10ce1382323c86712ca191a433ce6d0432191c09c84b71b5e3a9c0c580c48c8f04f4716824706223a3a248c17302020bfc04580ff0cc2191c18d83ff0cc227845808181092239b47528ea30a9e3a9c3578ef08923198c33384908c8f0c6c57645cf863205ce330866702e62f24333866107fe2f8c33286610cce145c5dd4173811605cc2e7866706fa2e4473a86631786199433085cd10ce0dcc3238e8490cf19943338663178617341be8b911cea198477a864789fa15642928eec8b9f05cc1be86630cce3c1c0b9808b0b9a0df434a86670c6e3bec7448f491e9e0dcc2788e87173905ce190808b10ce2f1c2e781730ab2199c5ca86631a062e5a0b9c0d900ba0de45e5806d0596191c0b9807f017505ce2ac80ff0cc6199c0bd930302e628044ff8d038b9a3a4a323c0ff0c82199434a86670c8e04c40cd84d102f624dc981844902e6333e4fb851d13f12f2e1bc80ff0cce2f2c0cd817b0d5e05cc7634bcb86f2036402e83691b721bba2e7c5590cce2e445e083790b9e0d345e58ccf02592f1e433855901fe19843328145027a395427e45cf8cc6199c5e18bc70b9e340a72ac4bb1caa38c433186670b9a17642e98aa10eee2f9a71cc517153d38c66ea8e391e91219e04580ff10ce38c40a28ef1896e04f2718c6630cc2199c7788379172e2b2c1238e310b9a04e47a74ef18346036402e864906d2440c37049fb85961aba433c0ff0cce2e441bc89fb10ce04f24fdc66701fe25940bd89fb0a2a2efa433c1a301b2219a776c12d1795219e333886710d202ea73ac36f06da39d275dc54f031606c26bdc6651af517ee99d85fa9d6b146c68a448f87de0fd41f18f15091e3ca2743c4651729395633386651caa2e3a735ce191e7539562888b929c9f2f6428a8a0a9c8f2d9c3ee4bc78cc6199c5e185c7178d38e61ee8f329c6338c475a83111c7138c6187830d1c6138ae33086650cce38ac9498bba9c570c74332866715330c8c54c4db98c92008c040801100fa440c6dc87dc94d319843338aca89230a4c0fe4333866615d2050c0a114d1123e02989368117123c24884d301fe198433286671c560df40a0802f0116391c7554e2b89a603fc0a2448f891e38aa723c2ff251d38ae33086650cce3cea396c43b0e59379e33186610cce2fa40808a709ae3198c330866712933aec5f444e18cc2199c27046878a72155a2aac1a30aad13865e486610cca33ec0808a508923124427086871ae20fc41fb84d30aaa2522355c6630cca3c546e48f29008e1aaa4a4c7770cc219943339086926f198c33286aa8aab155403784711b91155649b89491bce38ac2aa4de7926e25242ab85390e7d35c66b8848f1a87198c33086651a8535c63318665091e17342e98d1c9a87347c2e48d30926f03fc33086650cce295449b892c92931904323805f00c61332270c0ff0cc219943338687179233ec0808a510cc225243318d411296134c33284db0b92155c2ae817b1a86067439f449189c212446f344e19bce1394270866109a6379c3338aa90202278407f8d7089c317442704d7183021abc0a244e189a6379c07f86630cc2199433384e509c20fdc7358be91ae2363c0808a7103021574357846b076a36f2715c5390175379e33186610cca379c2e885d91a3d379e33186610cca2b7c2e68ae494bf034452f492f857224ba6f1d2430422071c8f84dcb896a08e26dfc0ef00591b2600a86c89b7717b40fa8df29a9707ac66cc5ed0705328e1d6830698af4b2c2bd42f78b7e0bda26ac18d030a3dc2258c47d0ce64ccc29584d50961034e02080d29863012c44b4c17a5be0e240034c09989e13948f14b27984e13a4028830696070d5c1778334942317b47e9491d8bd60d1a43dc46b088121066548357181120d641a9133232616448d14835906a44ac2c59134906b163c2c6919482e705cc72781751bc505ce0b9816d1bcd022e2ab81a1255a022c1be4747805204ca2dbc5b70871022e2ae80db0aae068402f808b004202ea2e1cb091552075c54945bd83a2074c5f445b78b8616dc58385bd1605022e02f855d0aae0684099808b0e8d)) (q (ReplayFast.packedGroup 6 0x107e2f5841e89971f4c46e88cf118a225412e808300fa020403f80872062400c203814f116912fe25f851f0a42146c4778c11123112fe3ec851d0a2e1f5460887e2894f146c28a8c2f1822255a20fc3ad064d0f16006896f0b8e256a1dec5ed1dc50396008802301ca0802068c0d100cd0b7e47b89150a2623ba0dcc455001a1f741338b67147606e440985d5133906e657e800c81cf02dc1b4878881cb0b3c101400d81ce0b7c48681b912ea03944c6800d010601f4012807f077a478423092130fea26ec20390d920a205bc87843bd816211d216fc0e5016e14fc0dc82df01ca199400680b1004a479c8f08479090613b42f384cb1ab62dc216fc0e7010601f490184451342179c60441b981ca24f4073c00d004a48341a940e5801a00944bd84ef23c1006652b85210fe9003616f81b908aa006400688bd115e26ac2dc88ac801b00640dc826705be003403280e711ce039446c426788aa25143ee40e785be06e400c800d00ca0dac1de80e503720b7c011821700320034032824f03de31fa072c0b708aa0d8401182170106020403f824f164a07a4133826d0cfe150c30b883501ca45bc28580e710750ef605b81b908aa0dac1b082df0046085c00c800d00ca0d3c12783bd03d2211412e89a685bf483416f43bd81020f8c8a143658ca2196c2d442df803206e422a807d01021f740f48a3b053626841678c08837300640dc897a84cf43442c790c2837306e416f88eb04ce225405b836500462dc413683570cfa19fc10b85431196264c46742df816e06e4133836500460b7c18c885506a22dc4136867d0cfe085c2a18869132621b216fc319111d099e05b808100fe418a124c3e31c7d06e605b808100fe09b40dc87888033003412480b705be020403f836704da194433f8267048202dc2a1802102660d9c00c80b1187a20144128801101a20241a7899285bf0b7c906833085bf02dc040807f141e36b472c4249801a090441140e79aa6229a072c0e50b1a162c88b40e5a2aa163c88d400d801a039c0728567016e006405882df0492352c5078c3d094d092616f82490ace02dc040802300fe283c2538e590422194416c8e2885bf159c05b801901620b7c3ee8b671a9630f41d2c6130b590b7e2b380b7003202c41248a3b1a9630f46e1867d14b9092605882e505be4a6c0f7920d14b9039600680e701ca0924040807f074a1f72072c00d01ce0924040807f078a039419883a5877a0d22072c3c5001a28ec0738249124209b40728617074a2f0a1e2c00d0bda01f4040841e849301f404082490bda0f1420fc1eb054109260588011015e092420f845988aa1f7220fc0b1083e0b942f283830c9a09b452e441f8572020403f878905b21f741a683490cb636b41c189bb139a26bc4e185eb0c023abc20f890c81cf003405b808100fe11641a680e7097e0f142688e590c2e0ba432889e704da270c4dd89cd135e3abc33c85651e8e1ee43ce850512e9134605b8366897f039c22c80b7010201fc72c83bd874a19441de40e788b2003433180b70102008c03f8567094e084407387dd1cb2194485e8e28894f02dc040807f097e396222cc45900190e9630b8023042e2f2c2c783a488b301f40408a0f0fba17b414f40e780fa0204616400d81ce00320bcc2cb0fb9039e0bc89a10b7226bc22c85c91386039c05b877706cd039e040807d01ce239c4e68355094e091c122829b18262132253c355137616b425385f3117a3c2c3dc868d0f020cdc573850712e911664d780b7003202c4040807f187a208c2e589c3097e39641338458897f194473f44a7810201fc1338e612245116605b836901ce0c7c4734179816e01f4040802300fe09b434786510cfa04e409d81791cb2099c10b84590b721fac4da86d3115d116603e807f02f21f9c5b688ac884b1a3c09d884304d90f1605886f4801b00345e380e5074a163c1dec26d135d0e9630b8023042e020c7d08081077a3e9c2c589a681cb19440118217016e020403f8e5904ce03944d389bf116a163c1ab8f9c81cb2dc401182170102185c07283a5077a163c4da8357115d0ef67cc85db1f4d0e967d485db1f710396011821701063ed47bc83151f41003605b808100fe003407281b98ca23962072c00d016e020403f80e50b52196c72c40e58c2606e40728129001a2f1c05b801100460e9432e84d106ce0da45b38455241a2194101894b095a3e521d2c081001a02dc03f8e5881cb03940dcc3c5178e02dc01280110a7e150c0dc8681084a0e942a983bb1be90e964d083bd0749109624184e909990f1605b80250022076425f84b70a7e06e44d083bd132e0e921decc1118110e9649689a1178e009400883bd121a0e941ef8fbe83b302dc2a140e581ca003405b8021026602dc0108081004601fc34083671cb2196c72885af0c261ddc10840e58b122f1c041807d004a004403f8f6f1ebe3dfc7bc850b08b206441c281d9081a1d4c3aa92bd0dc60f1407284a707aa3db47be8f77082f12641dd41d981063de403e8f5f004a004420d842507723dda006d20d001906e605b853f09de150a073ca0f1c8d00364e68bc700b6020c03e80730102008c03f8d03111239f445e8b7106ae3dd47b28fb51f063ea40738311070a3e7410882191a2a3e4c01d81b904f2003420b81d89a2b02047d4807d1eca090c0f48faf04ee) (q (ReplayFast.packedGroup 6 0x21a2110cff504420e1c7f480df07ce3fba110d1e1096a3fc41108fe11fea0fc415b8fee858701541558230856f3fd4006805501b6181a118c2d51fc908868f084c51019072e11082271fbe00bc7f240df80ba015406d8868819f033c7ee40a5861a3f8202ac0551fc202941868fe6814b01540528fe0819718ac23c40a5833e2032034c1cb04e10156052818300d23f941238f5d01be18fc02a82311fce3fcc35e92f1081e3f74063836f036204a406585451fb23fbc0cc8fdb00ee0b0c3158ff7056e117495f42c3816a11e2034c069032b03347ee40df85924a2c0528183033e066c2ad8fd905863fac0ca812b1fee037c210406986e20b24945818300d21c6438d92f1081e08c47ae8fdd036212f42558fea897b156c7f38537097a3fca29bc1a110d912f67ee854d1fe20c3c25e44ab8a8a02947fa82c90a6e21242c485a509563fdc0ca8fd9033e06847f38ff30d321174155860880d30ae4052883500d215447f58253037a10847fa82c11fed154603481c590763d72034c2c92516029441a82451fba3fd47ef82c11fee15447f181c506b63fac2ad8fe700d209cc135455b8306067c0cd81a31fb20b0c7208ff28593029441a81830d6e1b9438a82311eba091c1228fdd1fca3f7c1b980cd0362151416482251fc6154615282751ccd0b2641a80a51fea091c7f28fdd06e6033410784ab0592290c1398874895702d430c861f0aa10b0615582c0846312ac7fa40c9819208c2255c0a5106a12ac7f282431fbe00d47298fdc8957029406483ef04623fa41fb83e31fbe3fc47f58e4d0b4a1b347fb84bb032a3f62052c4ab014a3d72255c88f09563f74063805503423fcc0cc8fdb033e3f9c41a8183016a01ac35b86bf25e21c043588211142606d40de8fe31fbe39cc2ad860d1fca1174227827305c63fdc3158fee911f00d49218fde895712ac052c0b5014920d641a888b111e3f7a42ac23d1fc920d67fa82411eb918fe0d084ab82523f62163c45b08ba115c7f582099fe6372c7f64195843208240ca8fdc84130c3c7f341958336068c7ed8ff300ee06547ae82b7041212ac31f419588ba091c7fa8fe50556186c0668373032a1ac4163420983463fcc22e819b1fb601dc0c18f5d018e0adc96282091fd518fe0de8fde8583186c1634129825204f215bc2b71fce067c09e420980ee0b0410484a3006e1b347f444ab83463f7431f8ff281bf07147f181bd1fbe008c00e80df0b4a113441a8fea81bf128c0158023003a00cc7f584ad09563fcc7f886e10346215472280de912b067c09940cb81963aea447c2371fe921d61358fe290db0c3c7ec48699fea003405d4845a39e005c057455188f23fba226c0790b4a3fac02d8ff5017a02d405888451eba036c16a8fef1fba3f94226861f054a09d411992db0aa20f647f848458b4a211242ac3111fc221547f588499092085a42ac0d91eba03741ee8fee909300ac1a94341868209c2422c83b1fd521061888fe085ab017416a483b87c63fd22adc079055e4afa2a8c187097b04e47ec41c9837a3f7c4ca81c79bba377c01581c9038e20ec0e281cf01b603647f2829b038a3f8c13a8ff11fde3f742a8802b1bbe37748f084bd0ab63fd41198a8e907712cc8f048358dc24102412c1bd048a084a409c3d51fd11b0603c8e0a8d4b0f6c7fa4005819a062c00241bb8bce18c2002c61b0b1a089c0dd807900ee00147f18fdb0d820d04139927083770a9c02c86a525b606d40dd82731fc62574137833d241520361888fd89013377c6ee8696896f0b1c1b8c3731fb906be0d78f5d02723fc41ef8ff4835f067c1f083dd1fe23fbc25b8e44831301a41b88189035d20164028fbf07ba4622402c3d107ae3f3a081c5e9059e040a400c841069e31223f5cca1069e31023f3c35506ae301a25cc355108112ce25c84b30cbd130e59d8355069e2caa25ec4bd0986489a3f1cc0f196910ae7518e99085637aa3ecc5a504c11f568f0801713d51f4e00b8352824f014409347c98f9216342c78f368f933b3c2c58ebc8f13011c057463f88ba18fa3aac2cf0cc2199c1698aca8da7013449b45d59c620f6c1fa8dc0846b08d488082411f2108d611a82371f49142e1a4819b04c5058607c81608a0f30941a78c728a0b0f741e88fc0897f45dc18790b2878b0f9c8cb41b989f613cc29d414f8a3e148465e400d8372053c006868501fa0f1420f84be878b053c0dc83c5001a1a1407e84a70a261f520dcc00d0b9a06e2268c12314a906e60dc8875063a00320dcc1b9001a0c8446a414f829e142a1b0c32111c1053e1b0814f125214441e243618ba600320a7c14f001a174c18e8882829f107c1e280b70162020c03f8455147604740dc82e506c2141c2688a550996141442487c9080e0d3c0a790d28997132c4174507801a174c4db45058106020412e86d3120e101c1a79144878b02dc058850508aa229c0dc88cf0a0e0f144b78a3b12d220ec17283610da5141e00685d50eaa203428281ef0a0d1d562ec800c8ea72c5c25f46d384ba020415e834f227d1416369807f00fa0044010850502fa049a369c505022e1b4a283c00d2536141a369c6d3185e1f7a285c00d0b9a174c4ce45058a0a142c60889571a721b4e006841f0bab17344ad450b985e29543ef45058a0a0032283c5c112c114162e9896e89a3003422a85d31171) (ReplayFast.packedGroup 6 0x156e27b855c8aa30eb48de4159a41a1a3c2a9854902b115362e2820b226115262f38bd2841308248cb453f8bda0b2c79a45379d2a14d618c831d1961138e2718d970c02366a271c5f70bfa3652270d1ed25d512f66cc8d9f0bea367225dc5650c0216521fdc5611dc20fec60a44b78bee2cc462141cb8bfa072a20bc051082d12ae39b8e6e88b7159c8da445383360d9a227ce9f23e11136069813c88970bbc3ce441383ae1dac390863d0aed0a960fe82010bd24d4213dc2a504f510162098404884300ac94044199a62145c6c14413834614fc031805f0346150c6f78e2f0c2d10160d1817d1ce2150c03f86130e7e0ffa1b7c063252107361b781cd15a90e3e1c991e086e3009c0158cb90ef20eea0e6c39f03990dbe1d181cc86b717dc96b4213848e084a194d0dd201209e487242c9a002430413c90be809305f4024817a858f097479540f181e23c4a161c11d06b21974242848725f60c22160c5df16b60cd215bc76f03ea06d215ac0ed02c50ab61c9803285533c1492542a7989a361a152c22b046909de73482770b9a17046c442779cd209dc6c7427b846a08a410e8f9684ef15c47348328825704ac2e691e284eb00ac1374231a4ca0c22116c3af0609089e2b683c70b5108862f782a2808b011481e902504ea40d2106c6631285082640283e91f8d081e2f485ef08ed08163098204839716d42b0820683930e6c32341c78906328a0e2c4ed0f4106d62f6832a835f0e6c1fe8710832f0974581419587361ed20c8c10711bd056e165837c82a3194444d412b8b9a15ea094c1a30a8103ee0f98125061103e68e884a881ef138428f8eb481bf17bc09040cfa13e43e205ec0d7013102b62f791ee8157113c0cb8548814b10d40ab4045808a450413c9108808b09ec13b9104800b10cc44b80170829000e0018fd9000a04a2001c003000a01147f584bb0289015626e84e318c5000e0018055026501160e28005800a3fac7fa82b701b60f6c7f74005800a3fd415b80db1fde02ac1a940059fea00147fb836f1fca0adc06d8fef001a017400185890b4a3f841538227014a1c6497b820d036a06dc7ef8045005a02ae1c380ac814b00147fb836f1fca3fd42d28fe1044e0a9c15b80db1fde187c05e40059fea00142c4858d1fc202944128fde814b3fd4002858b1fd616347f08589014a02ac0e3821281573fd405280050b12162c4228fea800b02ac7f78ff5000a3fac0529235102502ae00280aa815b0f9c7f440059fea001442a80051fea003402a80d90c0e072c7f04005814a00147f081c9014a0842053c37314bd00167fa800d05863f741108ff3031600147f380ad1fca065430d80a7055102b61108ff3000a3f9c34c8fdd031611747fa800d0586017402a80d925ca3f8c70486c10df61bfc067841308323fbc304860b0c32176c23c8fed0a8a14d411c400588ba3fd40068fdd00aa001411840a780b23fd4006805d00061c6438a92f70e7208346d98fed036a3f7c1c78045005902967fa800d00aa08c405280df1fdd029610c8ff51fba02947f0837301ee3f640c380ad1fea187c0ca8fdd014e06c437686b114860b047f1835b1fed029e7ee854f014d03de07b8ff4814b3fd40528fd901ef04e41f88ff0817b065425b40a59fea0294056c3db1fd502967ee8187054e01647fa861f032a086405280ad1fe21014225844f041102b61f88ff4814f08847f940a580ee3f6c03c8fe3062a1cec7f340218e760dd200dc3731301000e0018fef014a3f6400d802100aa029c05d4003800602ae3528fea814f036c0944003800605447f34003814a3f6402b80031bba377c0ad80a71fc202ac7ed818d015a01dc05e934d0dba169c2cf80e10052004c00d8021004e01541b4832f1da647cc2a182a4817b006c0108055017a02ea055c0f901f60ac2053c0a51019000e0018f5d0036008402a80bb01b608847f7844f1fe5000e0018027043208447f0822d1fe9000e05380ab02b616240528fd9015a038401491e1094604ac8f280031fc216947fb8ff5058e03da0adc0a51fb2009c10b884082a3029443640f787ee3fc2052c0a51fda03ce0148b5c814b03dc7fb84570042006c02a80bb017a02947f382ad1fc201640798fdb00ee03d405680e1035e3fac0a891f706d23fcc197819124a6056a0a8c0f71fee115c010801b00aa02ec05e80a51fce0ab47f080f31fb602b40708151056903de07b80f50052377c6ee86170b363fac16481af8042006c02a80bb017a02947f382ad1fc203cc7ed80ad01c2114c0a881af1fe5054602c8077032205443718369065e056a164cb5d1fd9029605282ad81ee03d40138ddf1bba085c1568feb0563167c2d3865e855b03dc07a8027042e08440798fdb015a37746ef8371038a3fdc22d805b0782086403b82c91fba3f947fa818506e603343df86b105810a967f9815b1fd902b615680ad1fee0ac47f182ab1fca369c1458808815b0ab400d8021004e015405d80ad04e23f8c1528fe50842113473c8fde8843184416d8212815b008400d82ad0052004c6ef8ddd12a602b430b83718b3a168a056c029065e0ab4070805501ee03ec2458fd916ba3f6c7f686170b1216947f580ad056b150c7f942ad8036008401380551fc20ad415382ad1fee3f947f1826b1d5a184a1b7c05505aa00347fa42c9848e16b215bc05d00aa)))) (q (q (ReplayFast.packedGroup 6 0x9da036c1bb09ee21dc32e887526220384036877701de0cfc2e38a3681df06ec27c84f710ee1974988887501dd01b643a88770cba4c4407081bb09f213dc66b866f056607b443a88770cba4c44070801f037613dc26981cf041e01b451b86890fc221f214dc29b041e21dc17a865d00da0474159830500a600b4982870286630cc42e285d11b150cc658485b9161d0ac60838fd112664662155c4bd22fd0a7688c82291f590a6e08e82b310ee195c1be82952445083e0dd88770ca2196c32b865d2422199401282670dfe36c42d783308377047443b812f8cba0d62083ce130a0a3f22077ccd701c30474053d213011b05ec0c0806f92ca1132036c2f310ed015e2f583ad1c6d00f68bf91750bb6453200dc66501de125c1f940038b3e169c2d2888b0006478422e801b01b6015c02180af13d6083c279803d10aa1a543184057a3c211744458057048e01b401ec07d007901b600185a523c2015c123801b01b621a4098814109e206ec23a40578006478400d80db015e004402b81310c0d015e00191e10036036c2d2814109e211d42f3814d0c61006e2d2814d0c69000e8f0805d116601b4107800300fa00b4123806f0b3e169c1a9848b09e602ec8f9805700363b4c1588db711161c5c98185ef1d2e0a7200dc6950d0e34fc00d405780fa215408386950d0e006e38b83c90881000e8f9888b1166091c8f0845d007a13cc107806d0b3e169c02e80031b4e3a5c76986950545000e02e85a70b3e22cc036888b0b4a091c8f0845d007a083c016805700de02ec1a984f304324a74001801b008a0c743b140458ba61c8200dc88b06a64a748f0845d116601b4123820f007a0174016805700362fa44458353253a1174123837d1e35006e44591e108ba16942cf85a711660864036806f048e083c279803d00ba02ec001802d00ae1d8c2e4837d0a69000e02e802d00ae04bc070800302762154376837d0d0e421c7a74003808a050427884b50792000c00d84512109015e08492ba807b0204006829b008a213418e83211052099c41740038006011400dc01b207a406482d8fff20c2415c82f837300ae061c155807b1299006e00d90eb21ee438c87a90f30c360aac046401b82ea1ca436286c70a961ac401e91132212006c887400380064204842906520e241ec03a8057030e029a459c8b3029a0df2459d1e108ba378c56544f38d464b7a22ec4f304b110e621c85cd1cbe176458344579b061394689445188a2117422b91a086a70e1c1a9814d008e222c02e88b291734c6400348b3870e22cc2d3893723c2120c27682591172047408588bd244e00b4040807d001a0a6c0228829063a213245ec6a3182d22e63d088b387760edc457c5eb1be522b64568517258d22b66a485111a1d0f161ea83c4914f463c8ce83d1234d187603a807b200d186e30d861d21e9223e03c807500f640c2112c225149121f68dc830490f71204632487990f22c2418f8c9e90f30c8c1908ac28497092c18f8323145d092e4f0832113a1089651985211981081610280068143146429080a0831b0894125418590f206140c6908c90f337b484444d589aa3e040c38f6e90eb07a4159478d927635f219fc78d147a146c66e416183360cfc0b047b5997a0e8c671423f847e1ed450d47439ab21d0c795485186222142436d19122a2176c8c3486980ba01bc05d4857862242a242ac05d008636fa424c76d06c5211679f851f207121060cf837926791c1e15982c503d21abc08280b526ca1c1a271c0dd08f112f627184bc907701e403a902e906b11ac31b844501aa2032412c65d090a121c97d876481e70674079922c9027194432d85aa901b111472584409013328c32c878e8dcb17cc372480580222d2a31ec1eb059e41bc216863d05451fae50a87f48fcf173456147bf86462b3211fc23f0f6b0d3c1ab8a308f3347f409340bf817e2dfa3c6c5190a4229923b3c34f066d1d8e2e68b1e8e7f1d9c28f851714491ce64e492e08e5b1f9c3f540698ca219240344721863a2f9a38dc31d02b103d607a88948e331944034c6570cba01a238ac35726651c261ab92188e03143c6bf46ff89da478237dcc4d1ad51bb608591b6897719c425d43fb8b6a0fea372c673203514161ed8504880715c420142858ae20a12156c6450559032e06e80ca844f1a0411346e38bce21ea343c4f10d0d1b7616989d88d831a0442b46bf8bd21c2235bc07514c11a962418b268c7f066492f463d81ae1cb2061c05d23350236061808c8c1b17b479c460b8b9a3c9a1c8c38707220c1221ad2e3248d0fce027921e809b01341c4843507710f860cd92e48413082440283e107b20f4c7de420984120fcc1f683e51f890fce8c083f31f7508261049182855b193432d86530559182608e81c48b3b152409045978ba219ec1e185610416165a251c2d706f90a962f482d3054a1c220accaeb0b3a2fd40ac84ef178905665fb859d17ea4834251815917e6183c5f682610bfa16fc1e1919e8b3b16743cc8bb68b4722cc1bc459d89ee21e443e83210f1a2e6a2cdc1170289165627b87628b1317bc91145498bde356a0accbd31ed205642358ba915e619940ac846b0a9216242c6c1a30b174a7c4bb45898a8605642a984830ec605642358a0482b31524317815917ea152429285f30aba134c5fb8e5b0c6e176455282d911c5) (ReplayFast.packedGroup 6 0xad434280fd1481215618e8e38856b21542e685d3193a21542e685d31a3a174c2e687210ba617341bc837d10ee1db412b82f125620d7c15a8e0c90ef0da40cd851f1b8e29ba42ac8550b9a1d44342897705f121562e6897b10aa21dc45e885712d522f643b832110ff147c5134869864221a242bc66711360454897865710ad21564bd85d90b9a2154958877715be147c4ed48558b9a17643bb8adf10fe22f44be851706ae1a3457d88550a3a2b524beca91160a065c45e497b8b9a0be44aec5d90b9a1ddc4ae47e786421f9a4bbc8790e33199c0f4839702061c648f8496f89ca31a243bc32110ed25ae1908517191d25a668e85171add25861908ca092bb0c74550495b972a14645c6495781a606024a9cb4f1dd125361d48a1e9297012c02781809287159c6e183872501247e2ec891e923317ac48c43f38ba6250a087c5eb00ae247408783f2927b121c49e49458a4233aa4a1c5c117dd24f60f881e1005924e60a292350ab914161bc85570a0a157249bcacf0a422752499c51d13a524be2b4856b022124b605a82e29257145c57149298bb2174c2e08b0c88af139c22b492588ba1b1c353434780260ecc1a383f39bf2198c006834b0cb2194c32683f2829f17040a74921800e083248fc5c11545015602a8c7709b2319a36cc5e51bc21b641c146b19e860a7a1a3c00d068e0e0c1d986b08383196c0e04919801a0d1c1d4859e838307041c14915a46a00bc216490989da071a211c6910845241e332811709ee1bb4185855d215e23de356818091df147451c48eb8b823262471c61710f923860a081430086474a46cc5170a3a2b4a467c0b50a81049600493088223049408843af890a117436383af0615231604880ba917b1734559487f8bb221fa459c5110a2e30aa43fc5cd161521f62f38f568fcf17643f348778b9a31a21f9c3f3060921a6647851b144d059e076816682230444016456f99361c3c65040f18eda0bc48f881df03da199c34880f1021215ba430c31d251d1226244856e90af0bd438242c389ee0b0a42ac5e708d630fa428c5e727391bde27486f6905f13a42ab47058302380c36f8c3101a61c142ac4829812e05f2412c5251ed1207e12e8eb2900f197444d41078bee041a3fcca570b47168c2ab47f182f618fc0a047e58642429a09fc18102f61abc31f813e8fc3014c22e47db85ae02ea036c11d00da0a6a3ebc76908de4b5a3e2c4830add0b3616680ba8ef31ea416281f303c6197498886348edf045c27b81810aba1ab41854765824604bc185835900a633923b1c2a90a1e10d2394c0530e051c9e12682d5049d1bfe0cd82a10ab210f40be46ef833605ea376c595022e13dc2ab8c0302f5006e06a809e801f003c00d46eb801e21f214dc00f05350fce00783f28dc3003c41246c7801e1bb21f0c00f07c1168e00785a28d8b003c7aa42c3801e0b0a118c00f04610ade00782b686e3003c1b840f1801e03c22b7c00f0add0b4600782d08d63003c3b7438d801e0e32354c00f252918d600789888c37003c97941f9801e07e2303c00f0ddd17e6007926488db003c23645c7801e342a2d8c00f25f5169e00786a88b3f003c3bc454b801e26b229ac00f23a914a600786e08a0b003c37544f3801e481a254c00f2391125e00791ca8177003c05d402d801e00b222ec00f237111463c087748847380c14244178a92100a1a9c1cf18190bde177856304ba0b02150ca630ab1094608a88de841f19848e141b38bde025c15041078d6624bc31140f981ae11da077c0d505c902e608480b3801e29aa030c3a7060d017e007811f24f501762da8422801f003c90e845d0a52247a00fc56505ed00764288a352121003e02f805d028606cc00f881f00c20174127800f03de198c600801d10fe24ac28e8505121100760d9801f103e018402e824f001e07bc07c8e2712f9003e00f84a901de06cc40f82cb00c20174127800f003a080c1a987f100be017409e811d041d007e00f925480c707d42f68c34803f02cc1a9801f09e213b424b401f89a602cc077835309520ae40d9806300c2017400f85f912fa114412882d9049e07bc20b80b91e3e1eb435984f3124a041c31344f380c6017428881070c4e25aa05cc5d30b9a03bc16c81ef133102ce05c80b309e613c42a1855889e713cc43040b3895203bc60080b300c20174007801d0a6a0b64165824f08ee080c6eb874e8a6b06cc18e87f889e713cc3ed45059bae1a5a254c37d01dd125e3eb84a88367018402e89e304323004059806100ba003c00e81b30f16125c13d41b38432018402e81b304f513ce2768e42825f048c0978764896b0da41bc4497852a125c17141b3801e00740fd8c01001e00743938dda835b06cc05181ac892f13ac0ff448b84ba351a22ec4fb24a9114627b9254889b16ec2d84221812e08821e4c5ed0d850d4e02f805d022a04f2128c7c50a3e201a107c51f125503be05c836700c6018402f820f01de09441f1893921490946030805f00ba3e741888f74841f018c030805f00ba083c187830d1ee60f8c84c420f80c2017c0ddc30f061a4272077c06100be038642b9124818717d4310406d8cca21dc15981bb041e197432b86510cb60bd40e784d309ee13e403692fb01861bfc43f84a901f20184070866f0d1203bc3d3876b23b215ea077c51b0fc9038612885af05b2)) (q (ReplayFast.packedGroup 6 0x207e4d6899c8993137c27289a712a20b0c67e44c3a436360217bcd210a2e35ca15fc321192631ec38a8c0a81e30bdc07884c9103e22cc4984067938e1e9c3c086691d7e17dc4d4872d09864b5c15f8cff057a097403348b3801e271c3d3895d0ade22cc760493189922574078899d12c1207e264895d01e2139440f8930899313c407882670991207e83686690bee25bc1908bff165e3a3440f496f864225ba498c95d09e203c4498832118e6132648c8379004e0da41e384c88adf003c4e387a5237619a4190856e933b003c33786890f4e22cc1908cae91671a343b58c4f11651ec6337868d016625842e7862285ef03c430482f7133a290217bc6851d52139427387b102aa17dc1ab8d0d05ee2d42465c11d259e1a9a3f2c7e50642232c16149b58cba4c4411649ad8642124462c84d100be0e9c96a49a7864246ca078c45501e1267608a912f039e266600787930302254c042866f0506495c3444111822216c4159422d85e6044411685f891670c8448a479392a61e4c855825d11651e4e3c9825d1836143c60e4997a59234323c9cd051a21188e697851f1501126e2fb87930f72126c3114995932a318a4c1c983001e310c32387690e5e245426c89958a3e28824c1ca2b1303147c636487b90f6318a2b7c72d0add009e2fc802691b3236456e8519159d02ce6978c2518e6387c5ac40278c6a009c059495d823a309a4a2cd2b1a662d540cb8c20926f068c1b4493394fa27c45168e1f142d02e605c876c92530de40cfc6db033e050a48fc32118f924660f689ee922b0fcc6394801999e147c7a844dd89ba299428a8d4c89bb137428d8a4e8dbb1b74524851b1a251b7628b851f14c903ae0a280eb0285066632e86511b62204a0bbc19902ee04f2358c5e90d621b723a5c2870e9512e625c880091df333465d85131a0110261908409191d23ae19087c490d30c8450e4855863a3c323d5c16103361eac162482f8a0e1474630834f1831017e08f81ed03be017a3f3d07d1e75047e8f882b3023e17e2264c1a3033e132202fc5f900be0b123e2cf3d0a3e3d323dfc3210e7d1c8619087be87e70fcc59745d985e2265c12b43f397fe065c636434797fa065c62e422584d60d7c3a5414f926e147c499400f829e003c112868504ee24a412485d3029e17040078a77044a1a1413b8929128a07bc3f38918829f003c0a7868501fa182c3bb8720829f053c2e085d9044a003c00683f30bca37e41a385f910aa1f140f791bf105d2156917829a905f044418443f3829e1734112800f00da0fca0a7c5c1001e20bc0a788ef148920be520800f11c51f9e17a922e821f0eb408747c586422b1231ec5e90c7918364c1860c8f6b0e7c3da47218b9a003c1f9c32111d508962e08225001e0c741f983210eee2e62112c00f063a247a0dfc123260a04bc1ac8165890e12a2007c2250ba6003c0df85d912f6059400682c30e331a1429b433f8efe156215acbab0a42281a0dfc22502ca003429a4165801e059415a81be849307bc89741bf801e0594112856724ee174c19f808da426045c046406f80de05ea0b2c5cd001e174c64e800f0ba61734112806d0e41003e00781bf142236ec0b284fe83cf19943e241bf801e24540b287190fcd059e1248df51f760f9c7e241658ea2003e112800d10d217948de929b1bf20ecc0b2800f02ce079c492416789fe00342f28df9237a0ecc8df8924801f0594434929b044a19942f28d5b037e46f434280fd001e2154006855b02ba11c4315852906e9003e33285e51ab646f46fc929b001a159c3408c27105e003c0b385390cae396460b416592ba21a411291bd076617946fc929b001a26040b28995132f47e4229499590d2159c112868524ee03f44c9c31d22f926364e4852113e9262629089c8930321a44ae82250ace49dc8de836302ae25f600384ea92bb21a494d822510ee1a14483c0fd063a338243bc1ef053521a64348225120e21a443b8121044a1734396921312c20c8459a8c9b191e31e460393330e62065a434c225122a21a42e685d9001a13dc161910715aa144c578486990ee173443449158b9a0be443bc22500da257236cc4f7220d0ad65088dbb10ed089615a89150bb21b642e98ae312fa07bc89785d30bb22b8c0f78df30bd608924bec9150db2174c18e8bb892f70c84564491592f624542e985d90db20ad489781ef0a222bd24bdc6d90ba6147c2888a58915f07bc45748f791ee15724bbc5251e6125ae1908c94928713c43fc49158db2174c18e8bde90ef0c7466346d9856a4a6c36c88770d0a3cec0f785d925f121de15a929b10ee07bc36c868501fa22f628f824a88a71d2c22991fa90ef1b6434282b501fa147c18e832113e921563188e7910a31b342d646d98ea20ad42f286631ab60ad48de929b0bb21b6442a82d903de1a1407e8a4110a20c7486a4855837e24545708a8d155a09740b484ea8db31d4415a868501fa1b6416c887710a228ca36cc5d9117a0ad494d91bd0bca1b640f382111286192c3c546d9856a179434280fd237a4a6c45e80530ace198c91b81fb10aa1b640de883510fa08e49868696917b1d4415a868501fa22f416c8a41085a1a0494d91bd00a61794006885108e20edc3d780bb078e14e477c48bd856a4a6c8de80530d0a03f443b88bd076e490c36048bd8bca0ea45ae883490ef) (q (ReplayFast.packedGroup 6 0x4a944bb8620892334ec02a921312ba1362243c665244642bc652447f872e2aea02ac32100a90ec62f591f10cb60bd4179832b07520ec4016438d932e4b2467b422d836608b444d43478a3a2d0a184c9f70a2627f20b2ca070a2a2f5202ac68500aa059423f849106120c8c267866f00aa059423f838d09220c240f78257214e009c00786890f5a121c24f8995068e147c2534487947621d447c8dcf023217e41d487c4861313dc08e81c906b24c14185865d090e0eb424e84a90611137620f8377075e328a26cc31d131913262f5841f075a328c94b83ae894f28b400f8a28871b129c0b2847f09920e3402a86850646133e125851f15750e360f7838d20de00440128c11076d129e25384c8899713dc49c830a899311fc0b280550d0a0c7456589f50c7a0e444c4447f80aa132423f8a270a3e31a223fc00f0cde1244264847f09961e9c85386888997158c3b5879d181a0ba43ad410798de041c639447f88fe21ea264c491094f232c0b2449d88aa132a118c1e30461124618e805508fb27d428a92e28667158c199438d871a07bc32d86d682cb01542484163875a058c0d981650609072651d81f501f61fa498283b30bf10156337800f00aa07243338115058a44bc3b6818102f6197432b82e905ea1c144b28595028204f426986af0e0e009c124834708fe3c7c2e787a711b632621a3c3470d421d0c63541c9863a0c8c02a866f001e1a145c881c905f2047c70c847c8393137c34285cf1e76045c27b81c906150fe612284a9057d0d4e0c0809311be165427b8ce506150cee1ab8ebe823f045c27b928680ab19bc0078685023e015419183f90d121e9c3b5833b06a6145c23ecf3b04922aea1fcc00f0d0a319c63b82a9158211f408a82c50566009c12482e9039e3244647856525cd0d4e34285171e7631a41a982b28677045418e8517171d047e8d98117001e1a1419183f905522b0496a811f058a484443a817b0736323c1748c051666051c621825d06761da21fcc31d001e19bc08b86850d121e9c3d6849d07f24c1408f8acb10b6256c1d68867127a47aa1fcc76b022e003c1fc81b309920e6c62188d5094d132696a8970894f0be4249c22d05890fe618e83f907364b5496043f9801e1a146218c7905f221e462d802707f2326222bc1f5147603ec1d583b308ad0ee608f83b888af17e48f8411fa5aa13441d5811e87e70eac2fc43b98e8a048c39492d48723179441a824516b90dc665f85191a210b1e5978c6f18d60b1c5ff436188ca030a1a3cbff04ba2cba0dac5e523ad058e3c7841f125e219a07dc81b02c606d432d80fa845b1974116433d89ee1fe205cc2f101710cc627b859a85ef182c19841898046062215fc2450b3d06fe26881be80db21dc03642b788d64bba122c5691299089603b861c83f30cf403441b3890a4c420c4c01506e10336066818882ef2154454416394760ada00fc677003d047e0fc811e81e314545d240b38a2e31b2013c027016623e432b8da28167009c0ad802703d21ea450088ea80cf09c40d94027804e159c0f792af253637cc2f587a90f2a0acc44283870c263992013c0270eee1764013800f0166215c078816309a619bc033868910fa1e9c2f987b1104a396a033c3b500cd058e88388ea81e3047416184f70022009460883b9061502ce1b1800f0d0a02cc078866f0f7e045489781cf09b613f4344908322f61e9c396876b0af633fc249906c81e302cc01380f10f7e226c08a912f0ea60bd42d886c1048a06040bd8177118903c634283b506423e6c03340b3804e047405980f109a2129c53d87de81e303c4370931100bd03c619084908167003c30489a710d2134433786890f4e1dac08e889b225e1b848f5805f039e0e6c1c8857b06ca33a439684ce80cf003c33786890f4e1a34059832107e6147403340b386c6003c4b0882f0e9a02ca03fcc5d0a4228aa033c3471659009e033807f04ce01b448c8027005600a4078816306f219bc00783690346155c26986890f4e1a344a2851f057e045437740f180fe01b403386dd225e073c08a82f713321a1422b407f80ce003c078866f06c2132434487a70ed61a3426c82f104ae226c0e7807f044913660078c9d0d42147c4998115225e073c0bd8c0d028e312c3b38caa89931324350436189b20d8416144d9a42219bc00784d9193a1a243d3876b0d1a13744998195a25e065496a44dd8a3625aa26cc11d09a60d6440384dc81e3019c30486a10a2203c2264c4d9123d01fe007807e85ef048436e42bf942e29f44f881971509089668e851f14dd03c61908c8880ff04ac60683a31a55019e078806704ce2464013802b005201fc0b1c2f1256208940b1920a80ff019c03682f70cde003c03f86890f5a1acc313868509fa290408a928680ff003c48b8cf880cf176417b8219001e132403382bf00fe19bc2b7906d074622ac0e7912f0642260a03fc363023a0b0c27b807f00fa134445a8b25156a1fb215fc00f0cde1a243d291bb057d132626f87e5134d0bde337800f0c46132403687f70d121e9c3d6876b0d660bdc313c37d06f20ae41b4862703463bfa17bc00f05ee29042618353225d188e00782f12422095c44d81cf0fee1a243d3876b0c463034690851f14e51fde26f84e519f913262648961103e26741b1811d058613dc03f807d09a21fdc4608b251569) (ReplayFast.packedGroup 6 0x35406e837f14a60664337826102ce0e6c6d484d9092214cc03584ed07ba1ae41998b4722ae44dc86d80e90799061626d84fd2272067c186917a81470acc08c91f105e6095c1d4406b830a077401a81b703b6102c12986b9014601aa0eec311212a0f748494185830a183401a825303b6077412d832905921b3c81342538de2102c20786b90562133a09bc13704a607bc0fa829d833e0a741ba4253826e07d4029868509fa0df40f782e301ba0cfa09bc13703d207b40298027001e054c342866706f2182c8fc830304a61a0c36842538d0a009c007866702a61a0c307838f02ce1a5c2f8843109b221b41eb8490826f014c1be83790c16013c31380c786fa003c311405380a613540638c350bd62112063c0530566095c063813b026e06c61bc855506d104de02991f1056604640638a4d015e04ec09a84d509b60df412380f704ee042685a8311227103de3098812818f0dac02984d504ae0acc08c91f105e60bf4063821904a6093c19682d70596369c2bf8411042e026437486bd0c3a099c10c865b0ca20dac2a2837906d2184c714818304720dbc07b81090dc23e3c7c485db1f1904260d882b101821c747b585db1ec503de36e84d8818f47c4179821104f62b9428f89e080a71354029806306fa07bc1bc82e301622a24305810907f22112029c6a103da07a407b837d06f200bc121860b23f20c0c494836b06f2182c2a282fd04320cb42bf86e909aa04dc0298277097a183c87b90b71fae031c6fe405386d60de4305813706fa128c04c854505fa086419684110d7a15fc37486a7004a014c1d283870c0e02ec3d5818309520ac4370c0bf07de403a353d1e10749014e0a9854504320dac33382fd0ada1a9c02983870749014e012832d08221af42bf86e900a60e9430982390bfe13640c186dd817e0ac480c40f789aa03da353c38f0b5d1a86544837d06f2182c02784d50872188c313c1ff05c600ac06e83bb23c2059a311c1530529014e0b382390b42014c26c461d89fa24a22cfc2b300860ec652680ae875324741d883a90fba18d214ec14310821b6a029c16704720a74029859e853b0904114829d227a176c899460da1f60f7487e4295852a1e2a305c2c50b6303d409e459b8e56001a26ac37114810ac606381b082cf059c15844cf817e133a254c4d50952166c06081b080a71af4208832c80a3014402982b28b3f02fc2cf83e907ea411a2cfd05b07de410a2cdcf5f06223d82299c0bf09db13b41fa83e3209913b624883dd20b513667e68fad0bb63f5a267d01507ba4042254cf7106223e1a24ece111c09124e2898af68923467c8c985db22a5121e0d3817f07a2064a23fcd411aae14b46c8447d8bee47fa230c499074f0e9c249444f8cb60e62206d2b516f5102612e8b56875f147c2888a5a86e30df427d844f005e24a21b6c46119e101766918d1b00ba34ba185c30b00db01b43d4435394fe0c2e28f8d2c861329b4540805d14e90b1e1be8379125a0da2025c867083e0eb42f5930511e6012c37583770132035c5ae920281e30c2429080f085870b0c4fe851113f10b0e28f8515176509f6505851f177908c64eb851113a908b63b5878118864aac5734163822e0d4a08fc4010a661032083d213023d01fe1b6827c80ab0c8403f81070462058c02a8c6d0a3e08b4515423180aa0c8462e8513190d058e20f811d02c508b61248ec880ff0c8403f40b386e2147428b8cda80ff015464d807f0165074e1ab8eae80ff0154337807f166e041c0e98d8518d9074e46e811d0c1213dc1618c7b06162b1c1cd81d309be04aa059c055192602cc02a8c93045a146c515422d80aa041c118811d11ba08b2118c05518ba041c11882c70a3a31b2163c05511ba0b0c76442318a32324a03fc32100aa01fc0838409058e23745158981023a13dc3538231002a0eba118c11d09ee1a9c0d98231075d10261908055058e28ac28d8c92872304743bc407f86420b1c02a807e858f0c8402a810714023b22083ce5d00ab0c8402a868507221824083840908fe11f419182c7117a01541c88609020e102423f847d06460b1c013851f145a27945068a2904ba13943a1447d8812015424883910c1212a439f440988120e4402a811504924ac423e84f1027d11f61c8840904920154304923a8813041c02a849107221824337840908fa11fc2548323058e173c43f42c79576009c48a8b5b058d11fe08385d9072111f62048055090e0e42204c39100aa045420484f125621fc2204c391225e073c007866f00aa18243428f9b19fe1022083c4910722041c1d8ca3b0761041e007805509220e4412885ef0c121274254810710fe003c1c88055092218242f7849d095211f4083c66f18de041c63987bd0e1e0c8c23f8e8c893b0154248839104a2121e304873e88fb19bc2e743b183ea0ec21c8c391063a11f21c8c39100aa19bc00786852426121c27885371e76138424e8f00890f015490984ce820f041c63443918922015424384ed121213641c884ce8adf1a1407e44ed8922015400784a9099e19bc34284ed09060c1c1cd856e89b3124426c80548af70b3c3064487890e1a14735448780aa12442f384ed09060c1c93684868adf0aa417c84e70c8d136690984a9099f1a143f344a989e2441a248c3210921129e1918ab889231244629449d8f4a46ec3d686b30bee))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c09b85b922cd042626d84fd22ca04248a441378a2e35e2098cd2d1a4e180469a412fa2d2453c084c3a303b9029e6c88d8b0c023632051c0a3032a244c3b440a3931e3142033cced0a3235e202ec02b00a2009c08880a70212019c13a824501460e6c09b812f00ba0d8c8bf914f03be076a097c4b90e5a16e409740a380a2029c0888109014604c20efc5b90b9210346c94131804e0d8c122805504a606ca051c11125aa014405382450212009c39681df0746028c8c8805d8262145c3c6893b00ba130a0eecd2d0812308a0edc969042e145c60f8d211a3624045a94131852a349476a406783d2019a097c1df03ba145c0ed410980a2089c05388af0222009c02a8363241a1f8c059838725aa136c27e841925d217248bd40b386ca226a053c111014e0e1c14e40a782220924088802706c604bc00380a70cce0a9a053c12f00560144088802725aa04c447c91f104de07bc053847306c6042439681df01460e8c43680b2814f15b476c80a70b510a9e1da812310ea4ae2098c65d089d0426098810922c20f9c8b54131a2e204c48bb412f87120a7408840a78d0213f4097405182220144041cb1700bd01460888083070e4b54805802700aa1f8c1b18051078e185a041c02706c6020c0038111014e1e2c153843f26c90a9e088889b022a197432d8a550732017a041c0a70c26020c91f90b881070444041805f004e01541c492d5019d094e0a8826c814f029c4d582a70222246444d81150cba196c96c83b50732295435440a7804e044415380550fc60d8c013889b0cb6280402a865d022a092405392d50732061402f800d22cd04be239812f04a5029e05383b4854f0444041805f07120a7696a8cb6852b34cc6948d2e84cf147c541425b8b82173468c4111822202e612b8455017200ac1cb82f1004e09ac229425384b61c8c129918b07b2461212dc8a7078a46241ed918284a70f941e99198849b34c42fb8d34836709dc155405189fa136c29d805122f106160c281b31a3d063638b818c8223044446588d7004e087e02a81ff875e342428a8a4a83bf141c1aa8e8c8223044452041b3873e0e8c673418587420e8c6614111804e0d8c08e87a9058a077c32882f502aa48943f187eb022206cc66b4155804e0152098c3d122cd04261ed83d522c5028e25c85b90e5901762fe8d7480a728fc28a8cd280a3313415386fb0a4e3512013c13100ba0144098802700a60df4278815b005e250415991f1026a099c40b85390e4d0146029805102622a24897405380a604c2028c13101460174098802704ce48bc0f7879f092e194432d813b026a13340288342814704c4051815b00b9028e0988a89004e48741be845904ae47c409882b3008617e417986510cba4c0c01380d9029a09bc360806d027604d413b8817099a042430a847900a21f0c16a8443034612fc05183e510da0552098c185113604c40ff4217986e35b45b78c451ae504c618182f105ea0614013813d02624a9a0ffd12f030907761c687931a2e49a42fb8d4683b735bc3c68c3916e6122c6be4185830a195c8f8802703ba13bc0ff81e903ea1d440ed418586fa061414a81ff86fa11640ee802709e214120c2c1dd004e0de42788143026206120fcc6930b3507760368a4080a301441b741db8872054a0d8cb1d0ab9067e10f8e111c2a12720ccca710a2a355a035c4b30b5d009e0138aaf00d5009e08a8026830b095c1b4416183461bfa09bc4d102460e9a097c3b5100a1b24091812f0fc20d62035c06b004d04662f2877a80d7045403540e9952617445bc402780da009a063ca7f0a2a358a051d1af19e234c454a8d82809f3f54114913a804f009c02780539512014a027c0270cce01ac027811923e21944179826d0cb61b5c32b836b0ea21ddc1be837905ba08440b0809904f61b7c1da81cd0146003c2498ad6814743bc86b90470d9e3f02027c02700d61ddc027406b8c160de2027c0270ea20a7405186170cce009c1be806b0ea239e406380a3009e18bc2ac85e512c603a40b340c788d618b434b929f0011028e013875106fa39e4181804f0cce028c0638629026e08e48f085a100120e4a09bd30d0f15031e2d6862f0bca07fc01591e0814718b431586970b5a08e4004406b89fa009c1be920d04da192c3a8804f04c2185c0358167224e03a2035c6670de5014e15980430eee0ec2013c02700a610941be80a306a50176544859e804f031c029806b06e201748f8824f05e6085c013813680bb01ac1b880c7039e07bc029818500ba009c1a9418594fa147c695405d80ba147c184414f94fe146c6bf40c79252031c02991f105e6084413d89dd0a3e2b82074c75d0775031e269805301d21a1427e837d06f20d3406382e301ba003c2ac8525025a0c8c58940c7818e03a209bc30b14fd03a6029835309f601ae523805380a601ac54491f105660bcc08c8a4d015e009c05182170499028e54482b30232095c52680af027604d40078685048e04240d884da80d7014c09b91f105e601ac013809b842e093a035c13723e20bcc108827b00d6028c0a7406b80a604dc159811923e20bcc007836b06fa0844035827b076a026c0e6837921de411c7e081610d9e435a035c2b3023247c417982f505d2195c12b800f0d0a0dac33382fd042209ec0c2854506f21e2c6d180f503f205843ee870d0c6a) (ReplayFast.packedGroup 6 0xcd2152c6bf12960a921cfd2610806362a1ccc6730bee49d21cbc66306561a4c32f40b385e202ca1cac31b06462f221c9caed063a2a6a158c2b125422f220ddcbe10b6a2f6a070c1bb01c10e3e1bc8a5703461f6a1c5c52900fa10121bfc1fd1d56036e06d85c286eb252c0fd40db81b616f47758b2281b72c242de8b788013005c01580db04220dd4004930086eb005c014802b07fa186c12f817f07aa054a0fcd26f0001036e34886af015e036c92281f883bf1a140ef418d942214fc1de82cb03d600840c64091921249cc20f83ad012a045c47e86eb02f602440f089651d35077e0ef928e80a3156c028815c83eb07d40ee437186ae0b021adc2cb03d60d6a1b7c19706ae38721b6d06b05cd0da611582411f390d960909270857f0a6c02a407f83ae0bb412e89b30ed21dc4397850300fe0cd2151c2a30de6138a05ac0b505cd091601e8a13016507de1ca8414832309140c891ad005a07dc15f41e58bda15ac0f2832a86c31964247845c86b70884129429d86b20a7213ac4f7124a117413a432789ee0c9a1acc117075a3b421a3d33d0a850cfe06c8788867713a40e343318a3a33b2061c6890f5a1acc061405780ae15ac93b432d88a2177a02bc2450d8e015a194d27304a5007e2df801e864f0184404893d19450c2e1568d3706950c2630d84448577088c8af41d5996e092c68b92690bde025c0ea82bb089106be25b81af0bb90c1e28d89de832b17d40ca43058bee1a742e490c4860711b42ac42f588c6315a00fc01f06c10bce29583fa85bb08e43668446803f11a400f4137826e0d1c5a842d7a35e0db46c140bd817a111a12dcd790a1e357205bc0b704b50446088850f0a222b72164d28d22290b0e2fb8158854f48a45ee429d822e255c198412b873604aa14dc02703df003c0f7837d0ea20b2c14d822c850b025c0be82cb053a1d020f7c0a103de0b0c3fc84d306f2023415384a3105a066c14284b483df0284161808d03dd0b0e05082c3067a0b2207bc5f70e1e11f407b87b885930b0c0508117242605ec4b2814109a619bc09082d707360b24377837885af191c38d42c3814207bc1bc87f9069a134c16181e91ed221bc14a42c38142100c0f780a10ff2134c1be82b906f212d40d1855908be0b0c18e82168587269478f424ba5864aa20f7c1ef0eee092a0f7c37d05720b0c18e92691a2e26a40f7424b8492145c12542c982f648ac182429d8e761f3a089c64b0df90256089809483d33da423585e714ae0b647bd837b0a52024420240d1833a0a82050c00f01a202840edc6850e4200f427040d1804e0c7472780a18d0a02840ed80a125c60c74190851513e90286013831d19c2009c06884d3014207a4334831d02b205742ad91070a4a117c56888830b450346013831d03d20dac050815901a20a7436c822c853b0dac18e815901a20b240b240d1867603420f4c29d004e0c7433481e904950b2605085e705b211ac7bd85f31e5e48e2161c68510c10a7601e822f863a0b0a068c9c70f5a1acc3d387810cd233fc2fb89a906b6188411780d085370c7414d424b863a2a620f4c5cf02b1028612580a1007a07a419084a684971a1405081e9007a092a0f4c02701430c7405089c922fa028414e866f0eee2eac42f81e9039e14d44558ba281430c8429080a08577117c3db40a1863a0c8c3e689f5100214d4050424b8a42092a158c31d06422e4214ec31d0539021e043840720ad04062b185f702010a9e18e82a685570c7485042a79532147414ec323152d0a6e0ac8917052b0c8c555412f8ac204ba07dc1f501f501862428060836b06d435d427f85a61ac20dfc1bf0ec903b60be818101da4bf209fc11709ee04fa13ac3ab060d096e2a1815c804314fc16580212429077e90981de84a7003c0ee825b063a01541298de884df0b2c351425382b2094c48b8bae84b715bc0f4425397aa245c5ec422d864608b2124c323063a2a7a118c31d06464c2a116c31d154d089e0e88c28842f2f7c5dc41ef9772145c5f041e983ba07a20f6c52502b907a618e80f083bf139c98940bf8bf602fa0eed12f004e1a140edc1db007a092c28f81c283b700f414d805483870c8c97c41b5807a199c0e141b3857609fa0cac7d7181904de28c8517167904c601e83b8825f19e410585bb101e3a0a088cadb0a2e2bba086c1f523e1042611885150a3e2b6a081c3c30a99014e02985210a26296a012c011004a0eec19340c3818648c479240bd817a110207bc45f045902e69338bb48167098c2858366814f332428e8cfa8147037417240838a2a29c2034c3590f42193c98a4067830a096c2e087b480bf485c36d405d87660fca028ca630a8500f6088803d10ae02e4028803d0222045427d87f080a301443078111004e01541b187e3049206ca028c111113601440888115225e05ec4b2813d111603da028c1110cce0144348845505e2095c3b6805f03da04342444051807a044408a84f10fe100f608892b10222020c02e803d11f201a4081403d804e044402e825301fa014402a87e3004a00ac1b1826f02120e241c3838b0166019c97480a3026204dc2dc803d1f61028e8bf914f0b7204dc0ee406782460d6423082c502f60ba40a38957025e029c05185b900cd04be8bf917307c63ee2084c02b04de009c02a836325aa06d412987e325d204bc08482270262)) (q (ReplayFast.packedGroup 6 0x13602684e9038e1bdc0ab8087041901360e285ef0dee0c1c026842f19e90c1e0e280870b1107160e2811d06071ce4289843485f70be44a442f583d62b2a0e5c6750cf6351208dcb6305362d7a05ec977039502de05b8534809713741ac806100960eb42f5811b01790b3e3fc8054858b0b2c5bb42c183d20a6c0bb422d8b920e8417a405f80be2bfc183822d00be2bfc08b892a845b08b458a91a9059d08b6116827f84fe0b0458a82cf024635dc16242cf80be02e2160c321004e2b2213fc9df0a2a2bd2114c41f064d080633685ce834319ac16040df81be13fa02bc41f00ad00860108bf88267190c41b869325da0dd41498e0f03362e0410081712635017e02f8b1512f608a402fd21d09f615742ab805f23a6238400981a1026508a6013822d162906ee27d87f882030da47db8229224903de0818c76812309fc0528be10ea20242052c1590172024407b8bdb0bda48cc5d380a5244503de13f829b17c60b3c5e08be50cc219ec0dd80f702022e9a07bc0910bde356c5f2812506ae03da0ddc5710c3206ec9068bdc859f09fc14d81fb17c509fe09e82a8844f15842fe87b90f761ef43b585870b3107ee1e580b88123024409e8be28123338434281a717b602e4048808c83b30d5c06741a785360aa20b2ccb10a6e00f418f8b1482bb041412b412582ba2e1c0b281251561059601e8b8702bb04f418e8c3a827b044c3474125804e0c7c602411389f202e207acdd5013f3ccc040c3d71e4101f600781e880370c6c5eb40118bca0044325874e8023044c2f2801109ee01f41c1834b00460edc00d80270ea21ddc91b401b8bca01f4089801109ee20744be80810bca01f41a58113002213dc01183b7103a0e0c3d784f109f6006c33180fd024a197c34585b08103179403e8113002213dc40e8081010f4c1c00340818cc6004427881130bca13dc3d7807d00360d2c8fe803d070613ec01183b701fa39bc09e8ef303d632e4135865f01ea099417d407d8ca613aa011d2ff0705004600885568037004408985e50cc6006c1c1906f0ca6196c326804702ba1be200dc5e5005e044c33186970d46162a008c02300221a3c07e401182264a7c00d8543004600442f281130cc6068c30b8007036218c2008c01b0efe044c008863d013e17940ec8023007a4a7c8de825900aa021c04081a30342001c91187990281006e2f281130cc6006c216847100fa14a42c5407d822613bc07e80110c7a006c2168e77253e021c1be80548037004408984ef01fa18f429c929f05b21b1400d830280470044089929f0bca154c31b8165059e069c03e853900461b120d3c553034d01f608985e50cc616342a1401182264a7c008807d0346248203ec07d0a8500460ec807d002217941a380810c6e06842a988e083b30de4856893681031dfc05d407d87fe179433187b308e2044c94f85e50cc60e0c08281250d2d0046089929f03b213bc008807d14762b2a03ec113253e07642778011004703f403e8302802303f4058808104fe01f40088023004e07ec1298975121a26ec41188890fea089c426432b8a2a29fa134c1590c022fea089c46b034e03f423585e50cc60cac94d8697022619543298657014a0e5c9368268865711ac2f28cf5244218da181c055010f003442687f5137624340438974859315941968592858319c433b8d44856b15a419542ab86be0dea14fc1e907862bb2137c66308b509a62f3844519a2203209bc5f70bde04da10bc1eb142215ea0f7c115225e252c38141d5853e05f4134834082cb0b64216404982fa012406b81d48043085c0b282b50d0a14dc0f78be702ca08b4010808c82cb05945f381ef83de1c620b2c16525a22f820b2c35902c9097e02583ad0bd613dc08d806109ba02f65ae80bc84bb17dc665422184ba08820d7d235035d080e01580170405096e6e980b2849709741778370841f0b8c1be420797c60c6c58041d5887a081c44b41af885a00bc36b41a78bca40320cace251c461a5a09bc563012e112422f81ae822319842ce40b98172069a067c25d019d037e0f782aa819f17dc19a82c10a6218e43e0870e817304441398a41196e009c12581370bce17ac06f92690f2602e41c681d7063a033c90688ad0b6a065209bc02704961dec18e80ce8223069c520813712a6064408880cf05360e32088c9530cc2290409b81a70b3a083c0c8838d04b6044410d80b90b96009c0ea421b85a6086a12dc26f0e8104de0d3813702b6236418d80271db9070e79d803d0385069e1648319034d08862b18eb30c760b0210dc22124f21f3a0d3c24b007a0c7c088419389ae12ba0b8c20d014b194c6a58653032220dc2f68cd924ee0d2c12d9221014a10ec357842d02e2069c0a9861f07b60fc40c9821b0d960004683851f14b1096e12d833f24f9096e0a9812507fa10bc12f83db034d049600392430249064652b819083d307a40bb825b007a2c3a12dc1e9063e329a0f4c3a703d2056c12d41e99aba07a428a8a7884b70c6c58741e9874e096c5be82fd066207a46c5904906061c7c3978b7d1b2a0e7c1d28c4686070bac4d7831b06022c3c07f837906fa1bbc1c783028663096c198833d1a4d0dbe33a836e83d307a41d3c02717e107a66ca9261188e09746ae8d99074a1cd429884a10f820c6c58781e91b2e12f43c2850112210e96176825d16d2) (q (ReplayFast.packedGroup 6 0x143c4524077804e1d2403b9317111901d60438071053601d403cc07100f201ee18e887280f301c401e80cc80eb01c414d807504e61e9c03c875903261d3a03cc07105361e0403d80790f0a3cac2af89a303ea284414a407580e20a6c3d3878100f601e4054878513461e0403c8f2b0abe03bc2f580271e961604038807501ad03be0388253039e1e0403c807b0f0a213c2c0807580ea01e414140a980e21e9c2c088470e3601c401e81dd1032073c05440d7863a209a066c323102102a603a80790365021e038808710b20c8c01e8802810f0c74038c071015204f40664071810e035c01e80710632055c048408791ae021a06bc31f0152145440540a9827a01c43e880a900e204f418c87d0819b145446640a98f9600f418f87c6810f0714038c13d00e223940438887007a0c7c4104087827a01c418c88e480e304f406680f90152044403d8075010e0d8c06b8071024a20ac45f8355207e045445b82bd01de456208ad0b90a322262038c1110152035c043807700ea01e408a884f069e0cdc39a807109421d844e284eb13461cf44de4115822202a406b836300f60d44876807700f2205439a8071022a20f42878838822b01d403c83730501035e468850f119902a603b80a90a4a035c08a8893262e1cc4384411581ae02a4292807700f2045401e81db034d045606b80a90a4a01dc03c831903b6214a06bc0d70152395c45f88e906ba198403b807506c60d3c80282910d2d035e0548e5700ee01e406b88e9117e0d8c1a790c881af02a472b80d7112601dc03c836306ae432206bc0a91cae01dc03c836306aa4322054c0790152035c0cf82710229067e03c80a901ae067c449836306aa452a0cfc07901ae02a41b18357229504561b1914a81af3a4490e80d7033e04540ea894e822b01dc03c852b0ce2227c88f88c881af02a408a81c706c60a2c03c90e901ae451c2a789910c0226120e3c07500f20a2c192902c822b04441b28114837f10cc44b411580ee01e4866811500f201dc86781bf13221a641b190c8837f01dc03c86b7022200142a390ca822b01dc03c90cd0222045206bc43301ae11d20cfc07700f223444c88125223e19c474841158be61adc03b8079000a432c08a854f2175045603b807b00f223444c88125130a20545ad85e08223067c08a822500ea01ec03c903101f2044481f927f07c1044603d811500ea067c0df9059038e044482a869919a906fe0fd819f00ea01ec08a80f9044a0c9481f863f1ffa044482a81bf095a412c130807500f6169418a9028838f01ec08a8075033e03e4112863f1ffa044482a8dff032217bc85c84450e224c7c81f81c720b218440fb81bf0d9a12b482541f78cfa01ec03a8ffd1bfe19841e583152052169470b89b10545071e0cf807b00ea045407c931f207e044482a81fb03ed045608880f9033e08cc0e386b700ea01e46f88325205a045485c8612822b01e403a86b70c7e3fec8198df123ea045441d84ad037d071e0cf86b701f20c940cf8111038e2644287897885171a64138c8e9069e22fa119c0f9015107de34c81bf1322075629389788223067c56c81fb0a7903e608880f8838f01d403c903720661a6481641bf9192253c1a8889e833f025c07cc43701f1045631f91f50cc219fc70b81f681f323ec2898954819b198409e8115032627fc8e180cd01f2064c0cf40cd8cc2064c8e180cd253e223a0cfc4f503a9033603a807b033e08940c986c3051e4084145903b04e615140b5895f207e06fc0669012837f01ec03a823320ad067e0c9866123864a7a0c9c35d25da1a44138835d24ba01ec03c8e351dbe18140798ee4822b01ec03a8079022a0d749318df11dbe49bc0798558822b04f43618115032613ec0c0843d0ab9064e27d81930d8606fc0e382c901a603e412c819f0aba1f4c34f42c9822a060207cc0f90ab9071e1da857d130d045608a8193838e13bc27d81930d86198403a807905a60c1c008877304b2157c16488c3120a240c3b0879b1e550b2603c8513126a259c4b683c30cee17d42df82c8860f0c1c469893f064e144c4ac432780ee01ec03a80790852266c3b0870b12b21d7c28689a2860f198403b807b00ea01e442e84170e161d7c18388f111ea143448743078a260c6446642d3860e20fc20b82d2860f1dcc169c8310a2620e20c9c4fb0d86109c37688a10a4a0b4c18387490e661cd42c2807103260c64463419380f201d428e842904b2157c0c988c90ec2251a183c07b00ea227444f851d09ae2264218843d20a50b4e41985111071076e33a8338834f224c18f87fe827b04f446b81a683ab19841e489ff23860754491891b124e23b439e83a10b923c5a0eac07b00f2147447f89050bc6240a0e3c3bf0d85069e0d381c58fe614544b941a79372009c44381a706f20d3409e807b00f207144cf873d0f0e14c43a488bb0d220d7c4e586751d6e270470185e905a619240ea85c7011e15641c58632838b069c0c889730a26242a0d3c9b91096071c41081a700ea01e40e881c50e160a0a0e3c84b137201d403c803d110e071438588710501071609e81c5133e00444e0807b00f211bc3c289ca838b01d403c8756827b071409e850f12e5071609e898a834f009c443412b81720a6c0ed86690142484c0d3803d0e8a4b5455e81cf0255069e342829b12e2069a0abc51b0f95) (ReplayFast.packedGroup 6 0x9dc007844503d218ac3e441059b6a09e46d741039e76144421a40e1810a003434a80e102060b7407783d50201040e33186610cca061415f88ee82033aac13c8ee681df3a7413c8eda81c33a6413c8ed6804b19943318695004a0b7a006c00d01c20034324910302f236e205dcdaf07de3a62006ca6901de0b6c00680bb0cca1a1c05c40f78cc2199c59c40ef81de028c1ff86610cca199c3f340ef8cc2199c3328f3b0a6e198c17d8a690d2a0e8c2e485171e420aa41da8687004a0b32072c6630cc2199c1bf40e18cca02e406bc4f10b4502d606f80da801b015400640b387d23c82006c7550cc61984333800d01ca2194755406380c601c2058c5111e75029600d80a481570e3c1be40718ea2085c565404fa4e613f2021c3ab056900e603883ce803b01c4055401b803a006c10c8de2803b035c08988d70432040a00dc01d06220874115832301ae086400d827b212e04d487182b302721a3c3579077204a05d40c08a0880370074188830d04160c7c06b82190326006c5658b99243a235c12c8ba11722024427c84b1171d006e0c9801d0622088c1158219003603dc42489e3026a428a00dc193003a0c34111822b003608640808e6322b5007600e83790071007601c801d00ca278c11a824100360c7c06b821921ce013c13680b3016244dc06e82e304e602d4149902b0062010a05ac01d048201944f18039009e09b406b80b3016244dc06e8651096a440c30340b18cfe02c487340b391ae009c04840b18a8a153c094913a809f00e4013801d04820d3411d801b0646035c0108bfb0cea056438785f70f2d010e0c1819b035205bc8634039803a01944f1801b043202d41b3801d00ca08d44f1821900360b841438323063e035c0808039173e02cc3f14039803a019412080e10432278c00d80b505c202c411a831f01ae487446b8157172215040488ba10a5644ea00ec31f01ae086400e803900862b2c90e88d717422e44048852b0a7644ea021c039003a3e9410c8043009e00e400e8fa5064604d44b2876d243a0d8c3f19124809f00e400e8fa50646431c027813521ce1db483c836302da44943f1823f02720544907404f807200747d28219008703841b1906b02b900e6013801d1f4a0c7c06b82190d5e40ac021868f027204ec84e90e720f2061c07180c102ea00e41894043803a3e94526801d04323e94357902b01ae0c8c057804321ce060483c81751411007600d80d7025e00740a4801d004e0c8c00d831f0bae32c200ec01b063e035c077819f01de08dc027825706c6007409a82b2809f03bc00d831f0432487446b81050bae233c63e8cb3192a14ac027412f846a278c0978101061e3dcc09e80ef001a006c18f80d704320b8405a8157033f175c5ce415783c607cc90e87470c6904f609781010432278c11a801b06460c7c06b813d05c22e7c3a587e2827b009c00d80d7029104be00d80d7025e04f40a4c5d7004104f64f1821901ae0c7c1918235025e009c07b8b9e825f278c00d821906da03be00d80d7241a009c2e285d717dd006e00d8027025e006c10c80ef023a132c191831f192e239c28c8c5f072204c48e040ef825e0c8c18f80ef18e104be00d8143022103de1b1906b04b5006e06b80f706460c7c00d8b97173e2e84330920d243a19d45cc8b91041615841e18597025e1dd43be8b1b0ed61ad42f4813d171e13e46ad826106c62e0c177835708960c5c252916c827b0e8c226410380362b2a07bc323063e035c10c85e5032603dc5cf920d243a2e6410a8b910616040a07bc32303260c7c07b8011027a325a07bc19300220c7c10c920d04da050c90e82150c96055c130819f029203dc64841498cc614ac631851d029231520cfcca9020632020c9c0270035055e10c920d0d1e08540dc804e8287489408e884281af045410c928905fa006e00d80d70d1e0c6c19181430a2a28220a1c0d706361fe4089413d8a1e006a075c9430022155c29c813d028a050c07584c502ae224423b8909024e39bc48e41578ab6049c104413d86fa036437a82d481df144400d40d781de0c6c191801b01ae044e00d80f98a1e024206bc4f71761013e06b822b043a013c88840d7a27608dc120823d21fe3e8c017911c80370c8c06b8027022a006a06bc31f01ae0c6c5c9879501f1035e191831f1916035c13640f986460c7c1368c8a81af0c7c1918c8b043219fc33e8c751d02035c1e182610a9903be27d8112809f013c89d802f0575035e18f8c84816302c4173401f803e2be406b831b17b1035e00f8af9004e035a00fc0ef1ad6487407c88d71a7a35a46a8920d1abe007c6b24115892a044646b80b881f300f45ec877724d503be01e8f0881af0c7c64640d18d02370a066c01b15ed02b6010831b00bd02a61ca8392814b278418e89ce810f0bec1d18f3a80f70b640bb407986be057c155817b02fa0d144f4826480ef2a0c53f85f7150d01d60be80d11ac101ce6f2926d015901c60388321010e01d40398071007a02a43bb808680e7021c0398075804e01da039c071063a01d403d8087053601e401e80cd03e2078403880731dee1394273886304ea0292066c03d00e2003c194868909ca218a03dc66f00e101de0388323063a1fea03ac08700ea01dc0138071053601ea03bc02700ee42b403880a9863a220203bc7a70d1a01dc45b8011024a)))) (q (q (ReplayFast.packedGroup 6 0x478436680171b7a019c2ff862b14c60b7412782930405005e014803500f600a40178035001a1b3411c83c1002a00ac33186610cca1a54333844100721aac7518573030a005c0224039801a00d43668037002a0fc41f38f191d7204e41888e3c806b00dc0148015000600ac33186450c8219842d782770eaa18ac01a8dc11e5200bc04580e2806b198c330801504ee00a416c8034806f00a400a8003005600e4012800d0cc6199433387d9048e090c6e080411b5e0f6c1da818f1b92106c21d82d1019636840c185451b5600ec0d586d502d6049c6d24029802a00e4331866108721d5400780e8802b0054015814d1ba9005601c800d0cc6198433380150052098479980350596046c1e182c116ed00d600686610cce03841584029802a003433186450c82198433286670b5e4a047658029070e3c8400b80350596021a01ac02b1baa036400682e506220de444a8e48802f00e43aa82d900aa03da00ac02b001a191432080152502375400b814a802b000c015800d04c23ccc6ea86af005e1c4c08940038056003433186610cce000c01a82f71baa3d6406c80af002a005c10980331d963ccc2c880df03d100d6001802b0cca00dc5018247006a37540208189013500de001800d04c2000c01c86630cc200dc13b87c90eaa07a42e68b76806f000c01c86630cc2199c7998f591d9616440bb82c10589000e01586630c8a190433086670b56419c01a80031baa10e4007875503fa036c6d7400381b202bc00b8002806b1a54006802b0cc619843328247048637646ea8daf001e00d416e83b5030a36f201ac00f0056003411c8dc50cc6198436982891b7a36d42b985db1b1900ae01f800d0d2a00dc16e86d3047200d4388802b05961994330821e806b00fc0068695047200dc16e86d308824784042802b0cc6199c1018034806f198c33283b500ca00dc545805b07ea019c78a40378cca00ac01c86610eaa0b6402380550a3a2d5a015c03f001a1914320805901ba4784130802b006e11dc31582110b5500de01f800d23c2198411c86650d9a01f401b84fd0dc6191401582610c82084430985aa80b3003401f82390d2a016407282dc80b3016401c86630cc219941da805b08721d54435405b81663d2202cc00d007e08e433186610cca106c1da80590eaa10e47a08f49083a3c8202cc6650cc2198c20d83b50cce07f405d8085016a10aa023c039001a198c3308665167a2d345a28b4904022cfa01fc01b00ca00e43318665007e0ed420d80471c6210ec05f8e06808f198c33283b5083600e41fa83e31e5210ec05f8dfa807f0194020809e8073003433186450c82199433382730072080c0fe802f1d9a090c940803300b100e6139800d00b602040238039007e47843668017006a36846d78dbd001a198c33086650cce37542b983eb1b9a13f42a9869f1ba2011423f4035801a00fc8f080170d9a037410c86610cca00d403e803709fa154c04e83ef1c0e3d4c04c8e88813b1994006866100fa00dc27e855301ba37dc73d8f1d0133026434f818b02d6028c1b580c480fb0fdc1f68f20806f3c641f78f4e806b00dc01a8e98807f00e401f86ad00b303d4020c0411c763702020c3d507c636f201fce071bf60f8c6d040398cc619143208661048e01ec2d78039007e381c13b86610cce0b6431587c902ed00fe02081be8073190432285af0cc6198401c82770c561f2403e4039801a198433286951d56381c7658f331e821ab402c81b7070a3c841e9803f007101ee123800d0c8a19041308b290b55011e040805b04e6003434a80470202027412380d301de3b0c7a486630c8a190433086671e5216bc2c7807b04ed0276080805b008e09cc04e8dc91e520f8c7a4410180b6020402382730116175404ec0d5001a1a5411c86d30882027400b91e08117003434a930301a6022c077c23901cb1b4c220408b848e198c32286410cc2199c2d7808b1e6609dc16c81770b720bea045c00d0cc2199434a866707b60f647a784fd027615640ca80ab011603861e18176808f003433186650d2a38040708df7076a0b742228dfb07120f741dd80471b4103861f38e068103016c1398081017702ec7a48e070d5e38c46ea86d3016502ee33186610cce003c06d8deb1d461abc574408180b609cc00686630c8a190433086670102038421c862b001e419c2d580db0d9a1f5405d40e184e60392040c00d0cc6198413082f71e66381c35786ad0102375202dc27301c2016c07780e58cc6199c06f80e481df003433186450c82198417b826b1b4e1082033c3ef07ce372202dc08504e6038402d80670201038e33186650d2a3ca41f383f51e2204146e04067801a198c32286410cc2199407180ef1e220fbc1f58dc11e5a091c27e85af04ee0adc033410180b63ccc071c00d20d2478202dc05b07c60f5c0778f2080b7016c042800d0cc2199434a810102263aac01d8dd501de091c7908ecb07a60e040db80399e9e13f409d8553027206547a98e891c92062c07184ad0071044e33186650d2a3d246ea83d11e4204161da818f0312011c184410187be0f541e080850cc61914320866701de36f474c8f19048e04ec2d78eb91c36060473d858f02ea27b2077c665031209aa070c085001a198c32286410cc2199434a80e1076a063c16e80ef02020f8c0c48105067e091c02385af0c36) (ReplayFast.packedGroup 6 0x25e0078a868127003c56b408f801e2d8a045c00f164502260078a92810f003c5044085801e2aa2041c00f162102060078a5080eb003c5724071801e34c201dc00f003e0cac007801f007600243804047801202e201dc00f018e00ec007804702b201c403a8081009200ea040c00f06a6003c53f8521029e097c6774075801e01d453f807d00f633ba03ec00f0806498401a4075801e01d46bf89bb02d614d41a94075801e1514090814e808f003c01e801b162100ee00780391afd003600782d9008a0032018c00f17f60b0c0104023807a07ba000c37d0062007c01d80972656011c011929f0001011e01889fb00771a4c348930f25da05f2018c65702b6226c1be8293026605f2011c691253e24dc0034009867a056c00480470046006c0e6402380120cf402383b5004e056c0dd854504e605ac1b5807d087243bc79181ad00ca1ba437392f125ba008c82380c1011200ec018910b15123f02011cf230d5e008c14b8fc1221603248ae400982b60cf42f68751041a06440338075011e024c3578009076e11dc2ae848709e2478203ec06b054a1abc0bf405b803601c402d833d008e056c5a0405b80e20bf402d81631e75016e17e807100b600dc040405b85fa016a038c07d05fa00d404184d309ee01c4081803500360df4042807905723bac56b822d00bd021603c805881070bf40418181028a100c0694083803e1fe408b80b08103147439c407d85fa012402dc6ed0205012625a83790ff2068c0cd805b0092156201ac07d193e00d4926819901021fe41bc84b502c2016a01ad24d006a01f464f89a101ad00d600f8083249a01f464f801f0a2200d427b8d1e8103006c3bb8b0880fb0dac43c803d05f501ee289801e8007000c0da40798006105a038c003084501ae0018e0280ab000c2ce402f8006470a016c0030b4d00ae00186f28047000c14c40158cf62942007c68502aa00ac0078011120d003e00a80b902aa1c6c011802b1c4219bc1d68155002a00b42f5800f0d0a0c7401080c3054d00560158023002a08a40118055005617ac0168155001e00bc3c1805b0d0a0c740108ec504f9016e0018d5b0d2e0de407684b5126e4c6400f86ef0ab204ec0fc402f859e1c6c18e86850042157422f825d00b500b60158023002a055426984c901720b3c016402382aa00ac00a8253005e008c348806b03d604844c9406b80061a5c2be86f700a1008e01780150056094c0f081f100aa039c13a8155002a00ac017825303d6008a017c0b900060054015825300aa01c4032857d09460de41be81b1005e090c278806b06be2a2c0b3861304c2204c2a5407180aa1a441bc806b896a24dc15040678006356a032c0030d2d016e18e827c805b139418e804113f1008e0468992802b003c0aa871b02aa1ff43428acb002a0a5400d80231d8a017a011c1550e36005434282950cd2003c34487a523761eb424f801b005601c400880fd0492008c4bf860109760c3491c40238bca159c94d91bd246e1cdc01181c1035e00b40a981bd00b602a4372885080b7000c91b8737005a06f42b381e704de1a0403580d1095613040a040158d0a0554565802b09be08c400a80a88057016c0158685008a070a02dc05b0142045c02d812b014213dc966816311ed016e015868505f200f443c402b863a00aa02cc0030eee0de4251882d26324ae2023c00311be470c9598828808b144400f402b804e00ac14d8be70ba62fac48b81588083145400f402b8eee00aa01cc50f003d00ae01380de804b089c770401f803e00ac8f48111003f009401c8041007a0c743bb829b179e011c3488041007a00ac3bb8bd505362f3c00f80450ee6041c5d2851d1765011601e802b0122077c23292850089011e01e8bd500560d6c590801f170a0bbc1ab80cf02b1011605c8cc51c422f42020c01b063a009c54e40398036009421a803d157d00d62ab80790a85009601a84c724a20094015833d086900d601580391ace00d407e8d56806b00d46458319063e2f5c01e8af6806b007c01a8c3305de00e46b385e70056471c6b1856304362dac0cb87330b06009c5eb81d70af23a846844039800600e46ab85eb1ab6007c6b185f7005600e46ab819116d60dbc61940178b92005a01cc5c9003e00ac01c8035004a30cc5eb82ed16d6007c0ec8d62807304dc6b14035800600ac20b92611aad00ae01c80350056235c21a403f800646c201cc035005600e46418319012100e628d8035005627f418c8a22806f000c2a44035806e04540158bd7006a0c6c0ad8af6806b045401a80370072355c5b5802b17ae007c2e48d6303ae19d4606876b093500e608a802b006e033401b81150072334c01f8d4f045207fa01fc037022a48f201cc037022a148452d4037805608bc01b831d0056338201bc0350ba600dc015831d01e2000c00f85eb0676356c5df8b8509be0d5c0f6812c806f02840158bcc806b045401b80351ace02846aa4035806a0c7408a802b0eee033201bc115006e359c0089240806f0c7401ac02b022a2f545eb80a1179e00ac0088ce0804b00f4012402b805600f40128143007a006c0844029807a00a2015c027007a006c55f4029803609fa012c01b15ed005e09b8402802b13c4075400d849a34b2001c0030cc21994333810280070df433186950cce0034012802b000600540148037006a)) (q (ReplayFast.packedGroup 6 0x4c0c680108027001c077860f08e603d403191aa800f0014004805f0eee014400280090452001a008c08d0029001600280110ea217b4004805f0616004a008c00500e6001407b800b0012017c03480170c1e03bc8898011055a34dc1a1401181ee01a4004805f0022467c1e180df03a2023a00bc00900be002c91b80330027006c008c0f700d2002402f8013020218548cf400d80ae0022002c005000e002c07b80350012017c00d80ad0152041405f810105e5001603180f7001600243a880b5006a158402f85770ed21dc400d80a92376148c05f802b000a041438a801500b20262005c06d0013009c02280150012011c005800d002e014a006c00b0012004430c82c6801700240088619001602e41be83790156156401d8943057200341a6845f0c263c3c3b980110c4a1e448dd80a7003e0e6428880a08023006c00880210eee0022008c027010a0044010c0210171009e0138008804300dc00480210bd6019c0248014804300a4010800f022500de038851d01a5002600480148017003c05c400980120bf408140098016002401b80c68013005c02080090bb1002e022803d0016014e00d806f00e9002e197804501da0944005803d00b60424177803d00360224067803a8017002c08140118172004403240238a2a0332005c053002a002c0114053807a006c03a8079002a014c05c4079807a01be28e809280d7016400a405f8796484c00a40558076022c04f80c7020e092a00cc01901c9013609181c8808b01140624037807a045200ec037003a03a201bc055003b005c00f8513001e007200bc07d0013017c02c8009002e057c1b3401780b2005c01b847b0b2900de02c8009002e013400f869100d605cc01a806f04c60ba408880370076158c2d987bb0a2601e2037c0590012013400f869100d605cc01a82550076158c01b806f09421ef428980d901620e640694017803e144c28880a100761a440358173006a01c400b80dc80f302c403d8f0b01ad01be2ef8b8900f5017e0be805902e601bc178805e80df05cc02c8349051a47c402fc00f007d016602a80e8805b143c0514007800e00b42db8059005e03bc3078f5a80b3017c016c007006a00f40ad8065011600b403c8014800f001c00a815b00b101960078014800f001c02fc0270b6e03dc01a8005016a22c43b88523003600ae05a808505d60c02009c05f0bfa02fa003c0090029001646b801501fe0604002855902f6004c5b08006802749bc45c400781fe060400285590012019421e806e800b02ac07f800502f6060400380090d5e01fc93180f3040a05a40d285db0075001e3fc8553084d001607f800506fa05ec0ce8a5709e5001607f817b001206042ac869f000a004c1be802b0a12001a03fc37d00ca035414b820e80f7034c2fb80b080ef0304049407381fa0052034c5bf0b8a017a031c0f70b7200d2018c0eb0146149c057402d806200b2030c11900c5012e27b804a807f00fc010801f0072024400a851301b6014e2358072807f007c01d809f007e00d400a85110a26031406d8025026d010606d851d018900fe0b8807b01b500b601d80c706de027a012c10f0b9200d200ec0bd01b50056029801f01ce03c427b804b006a007401685150102026c24082ef002a172488380ca802b00ec01a802d002a03c4073833307363b4408e8087014a2d9418c80c902b6027200ec03f01e20094073801d05e2009c12284f7023a01a200ec041010e032c0788057006a172401d8563005a02040718691083612340738545012e01dc00e839d00c21da42bb81d7005e0322030c673237611bc1cc869b15ce14bc08f401d8ce617242b18575096e351c182876908ce0abc8dd83990d360074200402d804a03c40738c2709d21a9424186f70d02014c030801f0a2a038403f810b005901fe07880e7003e145406180350dee0e6c04d803b0236013404e80c900fe1824043411b81ce03c4029801f0a2a026c08d803b018600d437b839b184e03fc013808705da1c94064802f0ea201dc102411b81e2039c37b91cd0ab5030e07880e70dee0eb40294025804a014a05ec03d0185009608d80f100ae03c407b80e7006a048427486f70736007c28a8097024e16e407380bd0049048601a80f70242007c28a8081003e14542dc852d004a049e01f80ca8243010404b411b81ce007c28a809b0236238c065411b803e145404b80f7023639a401a822703a5044e08980708237015c078411580360262060c5190181030e00d80928107006c060405b803602fa01dc03b0186006c18c8083007a0562007c00f00b500d60078034802b003c00a4113801e099a03bc00f00ed044600781ca8213003c0b24107801e09a2082c00f040d0406007829e81ef003c0f44053801e014a07ac00f05ad029e00780a681e3003c0ff40ef801e12f2076c00f0fc50066007801881d7003c92440e9801e4942073c00f24810396007890c81c7003c3f740e1801e1fd206fc00f179103760078cc281b7003c5d640d9801e332206bc00f18bd034e0078cf081a3003c66f40cd801e299a065c00f1505032600789f2818f003c5c540c5801e2eea061c00f195903060078b00817f003c58c40bb801e2dd2059c00f1b0502c60078cf2815f003c6a240a3801e361a050c00f1a69027e0078bfa813b003c517409b801e286204cc00f156d) (q (ReplayFast.packedGroup 4 0x24001800508ae000c003800900960004181400780060024003841f0031001e002800300120034002800300c20014005803f0002001c004805f08e603d4007801f01d614ec8d283190c05003e0038003000a17b4004800f0086004424c81e50d8d004607a8473003e002c002803f0012017c075853b221a0bfc83f400f8002001417a8002800f000400280030012017c1bb8007000a000c004800d81f60174086400b800a000c0008009002a0134270400786c2328c17a804e800b001400f80150a1e000c0008009053a0aa2002c01502620022001c015000200240018005007e1dbc3b140058012045c00d801d007a226c268813f136a01da001c01500020bf4007876280030024000805f016d000600f802d003e002c07c80030a1e14540668001005e03a2001c0070012017c00f8031000a000c28780b301761c2401185130f7203443468025262e051c71080352546104a003c01f00d6143c0924005800600240038551006a476c2f38005001a0b643d1803b0be600e41bd80a3024a0d34110400d8072020a003c01500121d4404640058ea200e405d400380061ddc0024003800e01ac00280f700761594005800900be068430780ef0022003401a80631eb61a0c00a8285022e025402a908505d60bfc451911308f6000a008c009000a) (ReplayFast.packedGroup 0 0x2000c05c4001892a0002001c8d70003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34931 : (runProg 6 (evenMask 217) (s34931,get4 s34931 0) p34931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h64 h76 h80 h87 h91 h94 h100 h103 h109 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s34931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4136,Z6919,(R u1 Z5 1)⟩,⟨Z914,Z4946,Z914,Z914⟩,⟨Z1874,Z5512,Z1874,Z1874⟩,⟨Z2836,Z6082,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4303,(R Z7165 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5053 u117 117) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5624 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R Z6328 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,Z4535,(R Z7499 u116 116),Z459⟩,⟨(R (R Z1313 u30 30) u58 58),Z5176,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5762 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3517,Z6572,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4655,Z7798,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R (R Z5849 u117 117) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3803,(R Z6764 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4183,Z6953,(R u65 Z28 65)⟩,⟨Z974,Z4982,Z974,Z974⟩,⟨Z1928,Z5548,Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),Z6160,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z298,(R Z4389 u109 109),Z7229,Z298⟩,⟨(R Z1127 u94 94),Z5082,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u110 110),(R Z5642 u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6380,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4571,Z7598,Z484⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5200 u109 109),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5778 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3564,(R Z6622 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),Z4688,Z7834,(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),(R Z5351 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2656,Z5954,Z2656,Z2656⟩,⟨Z3839,Z6812,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,Z7005,(R u65 Z62 65)⟩,⟨(R u28 Z990 28),(R Z5013 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1971 u110 110),(R Z5576 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2949 121),Z6208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4420 u127 127),Z7320,(R u7 Z336 7)⟩,⟨Z1203,Z5120,Z1203,Z1203⟩,⟨Z2230,Z5714,Z2230,Z2230⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4603,(R Z7641 u116 116),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1487,(R Z5260 u109 109),Z1487,Z1487⟩,⟨(R (R Z2452 u103 103) u127 127),Z5805,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3642,(R Z6666 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z4723,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u36 Z2674 36),Z6002,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3886,(R Z6861 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R Z7036 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5037,Z1044,Z1044⟩,⟨(R u36 Z2041 36),(R Z5607 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4460,(R Z7407 u80 80),Z387⟩,⟨(R Z1230 u87 87),(R Z5153 u117 117),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u36 Z2253 36),(R Z5737 u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,Z6476,Z3445,Z3445⟩⟩,⟨⟨Z646,(R Z4632 u109 109),Z7769,Z646⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5281 u117 117),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u57 Z2509 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3742,Z6718,Z3742,Z3742⟩⟩,⟨⟨Z894,Z4919,Z894,Z894⟩,⟨(R u36 Z1827 36),Z5400,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6036,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4094,Z6888,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R Z6933 u80 80),(R u1 Z16 1)⟩,⟨(R u27 Z919 27),Z4950,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1885,Z5516,Z1885,Z1885⟩,⟨Z2850,(R Z6096 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z268,Z4308,Z7175,Z268⟩,⟨Z1105,Z5060,Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5629 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6342 u80 80) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),Z4546,(R Z7520 u116 116),(R u76 Z469 76)⟩,⟨(R Z1339 u94 94),Z5181,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2308,(R Z5766 u109 109),Z2308,Z2308⟩,⟨Z3524,Z6588,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z4666,Z7808,(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5336 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5854,Z2613,Z2613⟩,⟨Z3818,(R Z6781 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,Z6965,(R u65 Z32 65)⟩,⟨(R u28 Z978 28),Z4986,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1935 46),Z5552,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2908,Z6172,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z309 7),Z4393,(R Z7263 u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5086,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5646 u127 127),Z2196,Z2196⟩,⟨Z3322,Z6392,Z3322,Z3322⟩⟩,⟨⟨Z493,Z4580,Z7605,Z493⟩,⟨(R u28 Z1409 28),(R Z5231 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,(R Z5782 u127 127),Z2404,Z2404⟩,⟨Z3579,Z6634,Z3579,Z3579⟩⟩,⟨⟨(R Z779 u12 12),Z4699,Z7847,(R Z779 u12 12)⟩,⟨Z1744,(R Z5369 u117 117),Z1744,Z1744⟩,⟨(R Z2660 u116 116),Z5968,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,Z6820,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),Z7015,(R u65 Z66 65)⟩,⟨Z1008,Z5018,Z1008,Z1008⟩,⟨(R Z1976 u110 110),(R Z5580 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6226 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4435,Z7334,(R u7 Z340 7)⟩,⟨Z1208,Z5124,Z1208,Z1208⟩,⟨Z2237,Z5723,Z2237,Z2237⟩,⟨Z3382,Z6440,Z3382,Z3382⟩⟩,⟨⟨Z603,Z4614,Z7656,Z603⟩,⟨(R Z1498 u94 94),(R Z5264 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2458 46),(R Z5818 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,(R Z6682 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R Z4730 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5388,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2678 36),Z6010,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z4056,(R Z6867 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4280,Z7056,(R u36 Z160 36)⟩,⟨Z1054,(R Z5041 u127 127),Z1054,Z1054⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨(R u57 Z3019 57),(R Z6288 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4467 u127 127),(R Z7425 u80 80),(R u1 Z405 1)⟩,⟨Z1235,(R Z5157 u109 109),Z1235,Z1235⟩,⟨Z2269,(R Z5742 u127 127),Z2269,Z2269⟩,⟨Z3471,(R Z6488 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4636 u109 109) u117 117),Z7775,(R Z651 u109 109)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R Z5288 u109 109) u117 117),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z5836 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,Z6725,Z3775,Z3775⟩⟩,⟨⟨Z901,(R Z4929 u109 109),Z901,Z901⟩,⟨(R u36 Z1831 36),Z5406,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2813 126),(R Z6044 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4103,Z6893,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4167,(R Z6939 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4971 u109 109),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1895,(R Z5520 u127 127),Z1895,Z1895⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6112 u80 80),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z288,Z4369,Z7206,Z288⟩,⟨Z1112,Z5067,Z1112,Z1112⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6352,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z476,(R Z4552 u127 127),(R Z7564 u116 116),Z476⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5188 u117 117),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5770 u117 117),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3531,Z6602,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z4671 u127 127),(R Z7817 u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5343,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z5862 u127 127),Z2632,Z2632⟩,⟨Z3826,Z6793,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,Z6976,(R u1 Z36 1)⟩,⟨Z982,(R Z4990 u127 127),Z982,Z982⟩,⟨Z1953,(R Z5563 u109 109),Z1953,Z1953⟩,⟨(R (R Z2926 u116 116) u128 128),Z6182,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4405 u117 117),(R Z7276 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5108,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5650,Z2212,Z2212⟩,⟨Z3326,Z6404,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z526 76),(R Z4588 u127 127),(R Z7616 u116 116),(R u76 Z526 76)⟩,⟨Z1461,(R Z5239 u109 109),Z1461,Z1461⟩,⟨Z2423,Z5786,Z2423,Z2423⟩,⟨Z3591,Z6644,Z3591,Z3591⟩⟩,⟨⟨(R Z783 u12 12),(R Z4706 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1757,Z5373,Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z5976,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3868,(R Z6837 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u127 127),Z7022,(R u65 Z70 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5027,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R Z5586 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6236 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4443,Z7363,(R u7 Z344 7)⟩,⟨Z1222,(R Z5140 u109 109),Z1222,Z1222⟩,⟨Z2241,(R Z5729 u109 109),Z2241,Z2241⟩,⟨Z3388,Z6448,Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4620 u127 127),(R Z7665 u116 116),Z615⟩,⟨Z1557,Z5270,Z1557,Z1557⟩,⟨Z2472,(R (R Z5822 u109 109) u127 127),Z2472,Z2472⟩,⟨Z3663,Z6700,Z3663,Z3663⟩⟩,⟨⟨Z875,Z4908,Z875,Z875⟩,⟨(R u36 Z1819 36),(R Z5392 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2682 36),Z6018,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z4071,(R Z6876 u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4287,(R (R Z7080 u80 80) u116 116),(R Z190 u100 100)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5045,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2076,Z5615,Z2076,Z2076⟩,⟨(R u57 Z3029 57),(R Z6300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4519,(R Z7474 u80 80),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5166 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2275 76),Z5750,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3493,Z6512,Z3493,Z3493⟩⟩,⟨⟨(R u46 Z656 46),(R Z4642 u109 109),(R Z7780 u116 116),(R u46 Z656 46)⟩,⟨Z1614,(R Z5294 u117 117),Z1614,Z1614⟩,⟨Z2560,Z5841,Z2560,Z2560⟩,⟨Z3783,(R Z6749 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z906,Z4934,Z906,Z906⟩,⟨(R u36 Z1835 36),Z5410,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2821 u117 117),Z6056,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4114,Z6897,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4175 u117 117),(R (R Z6944 u80 80) u116 116),(R u65 Z24 65)⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5541 u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2878,Z6136,Z2878,Z2878⟩⟩,⟨⟨Z294,Z4379,Z7220,Z294⟩,⟨Z1121,Z5078,Z1121,Z1121⟩,⟨Z2177,Z5638,Z2177,Z2177⟩,⟨Z3231,Z6370,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z480 76),Z4564,(R Z7576 u116 116),(R u76 Z480 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5192 u127 127),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5774,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3547,Z6614,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),Z4682,(R Z7825 u116 116),(R u71 Z742 71)⟩,⟨Z1706,Z5347,Z1706,Z1706⟩,⟨Z2639,(R Z5868 u127 127),Z2639,Z2639⟩,⟨Z3830,Z6806,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4223 u109 109),Z6983,(R u1 Z40 1)⟩,⟨Z986,Z5007,Z986,Z986⟩,⟨Z1962,Z5569,Z1962,Z1962⟩,⟨(R u57 Z2939 57),Z6198,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4412,(R Z7294 u80 80),(R u71 Z327 71)⟩,⟨Z1182,Z5116,Z1182,Z1182⟩,⟨Z2223,Z5710,Z2223,Z2223⟩,⟨Z3352,Z6418,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z581 76),Z4594,(R Z7628 u116 116),(R u76 Z581 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5245,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2434,(R (R Z5792 u109 109) u117 117),Z2434,Z2434⟩,⟨Z3609,Z6652,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),(R Z4715 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),Z5379,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2669 36),Z5988,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3882,Z6855,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4263,Z7026,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5033 u109 109),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z5601,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6252,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4452,Z7383,(R u71 Z366 71)⟩,⟨Z1226,Z5148,Z1226,Z1226⟩,⟨Z2245,Z5733,Z2245,Z2245⟩,⟨Z3425,Z6464,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4627 u109 109),Z7699,Z623⟩,⟨Z1568,(R Z5276 u127 127),Z1568,Z1568⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z5828 u109 109) u117 117),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3689,(R Z6710 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z885,Z4914,Z885,Z885⟩,⟨(R u36 Z1823 36),(R (R Z5396 u109 109) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2686 36),Z6026,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z4084,Z6884,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4298 u117 117),(R Z7105 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5049,Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u103 103),Z5619,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6316 u80 80),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4526,Z7492,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5171 u109 109) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2284 76),(R Z5757 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z6524,Z3501,Z3501⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4647 u109 109) u127 127),Z7791,(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5301,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5845,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3789,Z6758,Z3789,Z3789⟩⟩,⟨⟨Z910,Z4942,Z910,Z910⟩,⟨(R u36 Z1839 36),Z5415,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2828,Z6072,Z2828,Z2828⟩,⟨Z4126,Z6901,Z4126,Z4126⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4139,Z6920,(R u1 Z6 1)⟩,⟨Z915,Z4947,Z915,Z915⟩,⟨Z1876,(R Z5513 u109 109),Z1876,Z1876⟩,⟨Z2837,Z6084,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4304,(R Z7168 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5054,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z5625 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6332 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z460,(R Z4539 u117 117),Z7503,Z460⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨(R u46 Z2299 46),(R Z5763 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3519,Z6576,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4656,Z7799,Z705⟩,⟨(R u1 Z1666 1),Z5327,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),Z5850,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3805,Z6770,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4184,Z6955,(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R Z4983 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z1929 46),Z5549,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6162 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4390 u109 109),(R Z7246 u116 116),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5083,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z5643 u117 117),Z2189,Z2189⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨Z485,(R Z4575 u117 117),Z7602,Z485⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5206,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u46 Z2370 46),(R Z5779 u117 117),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3566,(R Z6624 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z4691 u127 127),(R Z7842 u116 116),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z5363,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2657,Z5956,Z2657,Z2657⟩,⟨Z3854,Z6815,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,Z7011,(R u65 Z63 65)⟩,⟨Z997,Z5014,Z997,Z997⟩,⟨(R Z1972 u110 110),(R Z5577 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2950 121),Z6212,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,Z7323,(R u7 Z337 7)⟩,⟨Z1205,Z5121,Z1205,Z1205⟩,⟨Z2232,Z5715,Z2232,Z2232⟩,⟨Z3373,Z6430,Z3373,Z3373⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4604,Z7653,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1495 u94 94),Z5261,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5814,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3644,(R Z6668 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),Z4724,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1773 36),Z5384,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2675,Z6004,Z2675,Z2675⟩,⟨Z3955,Z6863,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4275,Z7037,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5038 u117 117),Z1046,Z1046⟩,⟨(R u36 Z2042 36),Z5608,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6276,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R (R Z7409 u80 80) u116 116),(R u1 Z389 1)⟩,⟨(R Z1231 u87 87),Z5154,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2254,Z5738,Z2254,Z2254⟩,⟨Z3446,Z6480,Z3446,Z3446⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4633 u109 109) u117 117),Z7771,(R Z647 u109 109)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5283,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z6719,Z3754,Z3754⟩⟩,⟨⟨Z895,Z4923,Z895,Z895⟩,⟨(R u36 Z1828 36),Z5401,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6038,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4096,Z6889,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4159 u109 109),(R Z6934 u80 80),(R u1 Z17 1)⟩,⟨(R u27 Z926 27),(R Z4951 u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1888,(R Z5517 u117 117),Z1888,Z1888⟩,⟨Z2851,Z6100,Z2851,Z2851⟩⟩,⟨⟨Z269,(R Z4310 u127 127),Z7185,Z269⟩,⟨Z1106,Z5062,Z1106,Z1106⟩,⟨(R u121 Z2125 121),(R Z5630 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z6344 u80 80) u116 116),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4547,(R Z7544 u116 116),(R u76 Z470 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5182 u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2310,(R (R Z5767 u109 109) u127 127),Z2310,Z2310⟩,⟨Z3527,Z6592,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R Z7810 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5338,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z5855,Z2619,Z2619⟩,⟨Z3823,(R Z6786 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4199,(R Z6969 u116 116),(R u65 Z33 65)⟩,⟨(R u28 Z979 28),(R Z4987 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1937,(R Z5559 u109 109),Z1937,Z1937⟩,⟨Z2914,(R Z6176 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z315 7),Z4396,Z7264,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5087 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5647 u117 117),Z2198,Z2198⟩,⟨Z3323,(R Z6394 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u12 12),Z4582,Z7612,(R Z515 u12 12)⟩,⟨(R u28 Z1412 28),(R Z5234 u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2407,(R Z5783 u117 117),Z2407,Z2407⟩,⟨Z3583,Z6636,Z3583,Z3583⟩⟩,⟨⟨(R Z780 u12 12),Z4700,(R Z7848 u116 116),(R Z780 u12 12)⟩,⟨Z1746,Z5370,Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z5970 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,Z6822,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,Z7016,(R u65 Z67 65)⟩,⟨(R Z1017 u92 92),Z5019,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5581 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z6228 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4436,Z7338,(R u7 Z341 7)⟩,⟨Z1219,Z5125,Z1219,Z1219⟩,⟨Z2238,(R Z5725 u109 109),Z2238,Z2238⟩,⟨Z3384,(R Z6442 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z605,Z4616,Z7657,Z605⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨Z2459,(R (R Z5819 u109 109) u117 117),Z2459,Z2459⟩,⟨Z3656,(R Z6684 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),(R Z4731 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5389 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2679,Z6012,Z2679,Z2679⟩,⟨Z4059,Z6868,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4283 u109 109),Z7059,(R Z162 u12 12)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5042,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2070,Z5612,Z2070,Z2070⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4468 u127 127),(R (R Z7442 u80 80) u116 116),(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5161 u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2271,Z5744,Z2271,Z2271⟩,⟨Z3472,Z6492,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4638 u109 109),Z7777,Z652⟩,⟨Z1606,(R Z5290 u109 109),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z6730,Z3776,Z3776⟩⟩,⟨⟨Z903,Z4930,Z903,Z903⟩,⟨(R u36 Z1832 36),(R Z5407 u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2815 126),Z6046,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4104,Z6894,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R Z6940 u80 80),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z4972,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1897,(R Z5534 u109 109),Z1897,Z1897⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6120,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z290,Z4371,Z7208,Z290⟩,⟨Z1114,Z5071,Z1114,Z1114⟩,⟨(R u46 Z2154 46),(R Z5634 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3197 126),Z6356,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4554,(R Z7566 u116 116),(R u76 Z477 76)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R (R Z5189 u117 117) u127 127),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5771,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3534,Z6604,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R Z4672 u127 127),(R Z7821 u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5344 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z5863 u117 117),Z2634,Z2634⟩,⟨Z3827,Z6797,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4215,Z6979,(R u1 Z37 1)⟩,⟨Z983,(R Z5004 u109 109),Z983,Z983⟩,⟨Z1954,(R Z5564 u109 109),Z1954,Z1954⟩,⟨(R Z2928 u128 128),Z6184,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4406 u117 117),(R Z7285 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5109,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,(R Z5651 u127 127),Z2217,Z2217⟩,⟨Z3335,Z6408,Z3335,Z3335⟩⟩,⟨⟨(R Z545 u91 91),(R Z4590 u109 109),(R Z7621 u116 116),(R Z545 u91 91)⟩,⟨Z1464,Z5240,Z1464,Z1464⟩,⟨Z2425,(R Z5787 u127 127),Z2425,Z2425⟩,⟨Z3593,(R Z6646 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R Z784 u12 12),(R Z4707 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1758,(R Z5374 u109 109),Z1758,Z1758⟩,⟨Z2665,Z5980,Z2665,Z2665⟩,⟨Z3875,Z6849,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4259,Z7023,(R u65 Z71 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5029 u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z5598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6240,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4447,Z7364,(R u71 Z361 71)⟩,⟨Z1223,Z5141,Z1223,Z1223⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨Z3413,Z6452,Z3413,Z3413⟩⟩,⟨⟨Z618,(R Z4622 u109 109),(R Z7671 u116 116),Z618⟩,⟨(R u27 Z1558 27),Z5271,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2485,(R (R Z5824 u109 109) u117 117),Z2485,Z2485⟩,⟨Z3665,(R Z6702 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z877,Z4910,Z877,Z877⟩,⟨(R u36 Z1820 36),(R (R Z5393 u109 109) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z6020,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z4072,(R Z6879 u116 116),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z194,Z4291,Z7087,Z194⟩,⟨Z1076,(R Z5046 u127 127),Z1076,Z1076⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5616 u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3030 57),(R Z6304 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4522 u109 109),(R (R Z7477 u80 80) u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z5168 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2278 76),(R Z5752 u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3495,Z6516,Z3495,Z3495⟩⟩,⟨⟨Z657,(R Z4643 u109 109),Z7781,Z657⟩,⟨(R u28 Z1623 28),Z5295,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2576,(R Z5842 u127 127),Z2576,Z2576⟩,⟨Z3784,Z6751,Z3784,Z3784⟩⟩,⟨⟨Z907,Z4935,Z907,Z907⟩,⟨(R u36 Z1836 36),(R Z5412 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2825,Z6060,Z2825,Z2825⟩,⟨Z4115,Z6898,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u117 117),Z6950,(R u65 Z25 65)⟩,⟨Z971,(R Z4978 u127 127),Z971,Z971⟩,⟨Z1924,(R Z5543 u109 109),Z1924,Z1924⟩,⟨Z2885,Z6138,Z2885,Z2885⟩⟩,⟨⟨Z295,Z4380,Z7224,Z295⟩,⟨(R Z1123 u94 94),Z5079,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u110 110),(R Z5639 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6372,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4567,Z7577,(R u76 Z481 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5195,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5775 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3548,Z6616,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),Z4683,Z7827,(R u71 Z745 71)⟩,⟨Z1712,(R Z5348 u117 117),Z1712,Z1712⟩,⟨Z2651,(R Z5869 u117 117),Z2651,Z2651⟩,⟨Z3833,Z6807,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u109 109),Z6986,(R u1 Z41 1)⟩,⟨(R u28 Z987 28),(R Z5008 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6200,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4415,(R Z7295 u80 80),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1195,Z5117,Z1195,Z1195⟩,⟨Z2224,Z5711,Z2224,Z2224⟩,⟨Z3353,Z6420,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z587 76),Z4595,(R Z7630 u116 116),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5246 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z5794 u109 109),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3610,Z6656,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R Z4716 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z5380,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2670,Z5996,Z2670,Z2670⟩,⟨Z3883,Z6856,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,(R Z7029 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z5034 u109 109),Z1030,Z1030⟩,⟨(R u7 Z1996 7),Z5602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6260,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4453 u117 117),(R Z7390 u116 116),(R u71 Z367 71)⟩,⟨Z1227,(R Z5149 u109 109),Z1227,Z1227⟩,⟨(R u36 Z2247 36),(R Z5734 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3427,Z6466,Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4628 u109 109),(R Z7703 u116 116),Z625⟩,⟨Z1569,(R Z5277 u109 109),Z1569,Z1569⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5829 u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3719,(R Z6712 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z888,Z4915,Z888,Z888⟩,⟨(R u36 Z1824 36),Z5397,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2735,Z6028,Z2735,Z2735⟩,⟨Z4086,Z6885,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4299 u117 117),(R Z7126 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5050 u127 127),Z1088,Z1088⟩,⟨Z2083,(R Z5621 u117 117),Z2083,Z2083⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6318 u80 80),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4527,Z7494,(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),Z5172,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u76 Z2287 76),Z5759,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,(R Z6526 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4648 u109 109) u127 127),(R Z7792 u116 116),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5304,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5846 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3791,Z6759,Z3791,Z3791⟩⟩,⟨⟨Z911,Z4943,Z911,Z911⟩,⟨(R u36 Z1843 36),(R Z5417 u127 127),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2829,Z6074,Z2829,Z2829⟩,⟨Z4127,Z6905,Z4127,Z4127⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4140,Z6923,(R u1 Z13 1)⟩,⟨Z916,(R Z4948 u117 117),Z916,Z916⟩,⟨Z1877,Z5514,Z1877,Z1877⟩,⟨Z2839,Z6092,Z2839,Z2839⟩⟩,⟨⟨Z247,Z4306,(R Z7172 u116 116),Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5055 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5627 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6334 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),Z4543,(R Z7510 u116 116),(R Z461 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5179 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u46 Z2300 46),(R (R Z5764 u109 109) u117 117),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3521,Z6580,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4659 u117 117),(R Z7801 u116 116),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5332 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z5851 u127 127),Z2611,Z2611⟩,⟨Z3806,Z6772,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4188 u127 127),(R Z6957 u116 116),(R u65 Z30 65)⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨Z1931,(R Z5550 u127 127),Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6164 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4391 u109 109),Z7258,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5084 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,Z5644,Z2193,Z2193⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨Z486,Z4578,(R Z7603 u116 116),Z486⟩,⟨(R u28 Z1405 28),Z5222,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨Z3568,Z6628,Z3568,Z3568⟩⟩,⟨⟨(R Z754 u80 80),(R Z4695 u117 117),Z7843,(R Z754 u80 80)⟩,⟨Z1729,(R Z5365 u109 109),Z1729,Z1729⟩,⟨Z2658,Z5958,Z2658,Z2658⟩,⟨Z3858,(R Z6816 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,Z7012,(R u65 Z64 65)⟩,⟨Z999,Z5016,Z999,Z999⟩,⟨(R Z1974 u110 110),Z5578,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2951 121),Z6216,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4428,Z7329,(R u7 Z338 7)⟩,⟨Z1206,Z5122,Z1206,Z1206⟩,⟨Z2233,(R Z5717 u109 109),Z2233,Z2233⟩,⟨Z3375,Z6432,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4608 u117 117),Z7654,(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1496 u94 94),Z5262,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R Z5816 u127 127),Z2454,Z2454⟩,⟨Z3645,Z6672,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R Z4727 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5386 u117 117),Z1791,Z1791⟩,⟨(R u36 Z2676 36),Z6006,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z4050,Z6864,Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z141,Z4276,(R Z7051 u116 116),Z141⟩,⟨Z1047,Z5039,Z1047,Z1047⟩,⟨(R u36 Z2047 36),(R Z5609 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6280,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4463,(R Z7411 u80 80),(R u1 Z392 1)⟩,⟨(R Z1232 u87 87),Z5155,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u36 Z2256 36),Z5740,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3469,Z6484,Z3469,Z3469⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4634 u109 109) u117 117),Z7772,(R Z649 u109 109)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5285 u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z6722,Z3756,Z3756⟩⟩,⟨⟨Z897,Z4924,Z897,Z897⟩,⟨(R u36 Z1829 36),(R Z5402 u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2809 126),Z6040,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4098,Z6890,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u109 109),(R Z6937 u80 80),(R u1 Z18 1)⟩,⟨Z940,Z4966,Z940,Z940⟩,⟨Z1893,Z5518,Z1893,Z1893⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6104,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4311 u127 127),(R Z7189 u80 80),Z270⟩,⟨Z1108,Z5063,Z1108,Z1108⟩,⟨Z2136,(R (R Z5631 u109 109) u127 127),Z2136,Z2136⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6348 u80 80),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z472,Z4548,Z7558,Z472⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5184,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2321 u61 61),Z5768,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3528,(R Z6596 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),Z4668,Z7812,(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5341,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z5858 u117 117),Z2620,Z2620⟩,⟨Z3824,(R Z6787 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,Z6973,(R u65 Z34 65)⟩,⟨Z980,Z4988,Z980,Z980⟩,⟨(R Z1947 u54 54),(R Z5561 u109 109),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2920,Z6178,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z316 7),Z4400,Z7267,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5105,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5648 u117 117),Z2207,Z2207⟩,⟨Z3324,(R Z6396 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z520 76),Z4584,Z7614,(R u76 Z520 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5236,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2413,(R Z5784 u117 117),Z2413,Z2413⟩,⟨Z3585,Z6638,Z3585,Z3585⟩⟩,⟨⟨(R Z781 u12 12),Z4703,(R Z7849 u116 116),(R Z781 u12 12)⟩,⟨Z1755,Z5371,Z1755,Z1755⟩,⟨(R Z2662 u116 116),(R Z5972 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3862,(R Z6827 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,Z7017,(R u65 Z68 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5022,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5582 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6232,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4439 u109 109),Z7340,(R u7 Z342 7)⟩,⟨Z1220,(R Z5126 u127 127),Z1220,Z1220⟩,⟨Z2239,(R Z5726 u109 109),Z2239,Z2239⟩,⟨Z3385,(R Z6444 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4618 u127 127),(R Z7658 u116 116),Z606⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2461,(R Z5820 u109 109),Z2461,Z2461⟩,⟨Z3658,Z6688,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),(R Z4732 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5390 u109 109),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u36 Z2680 36),Z6014,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z4060,(R Z6872 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4284 u109 109),(R Z7070 u80 80),(R u76 Z181 76)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5043 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2071,(R Z5613 u117 117),Z2071,Z2071⟩,⟨(R u57 Z3021 57),(R Z6294 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4515,(R Z7455 u80 80),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5163,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2272 76),Z5745,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3473,Z6500,Z3473,Z3473⟩⟩,⟨⟨Z653,(R Z4639 u109 109),Z7778,Z653⟩,⟨(R u28 Z1611 28),(R (R Z5291 u109 109) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),(R Z5839 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,Z6731,Z3778,Z3778⟩⟩,⟨⟨Z904,Z4932,Z904,Z904⟩,⟨(R u36 Z1833 36),(R Z5408 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2816 126),Z6048,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4108 u117 117),Z6895,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4171,(R Z6941 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4975 u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5537,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6124,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z291,Z4372,Z7210,Z291⟩,⟨Z1115,Z5075,Z1115,Z1115⟩,⟨Z2164,Z5635,Z2164,Z2164⟩,⟨(R u126 Z3204 126),Z6360,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4560 u109 109),Z7569,(R u76 Z478 76)⟩,⟨(R u27 Z1358 27),Z5190,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5772,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,Z6610,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),Z4675,Z7822,(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5345,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z5864 u117 117),Z2635,Z2635⟩,⟨Z3828,Z6803,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R Z6980 u116 116),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),Z5005,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,(R (R Z5565 u109 109) u127 127),Z1957,Z1957⟩,⟨(R (R Z2929 u116 116) u128 128),Z6188,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4408 u117 117),(R Z7288 u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5111 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,(R Z5652 u127 127),Z2220,Z2220⟩,⟨Z3339,Z6414,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z574 76),(R Z4591 u109 109),Z7622,(R u76 Z574 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5241,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2426,(R Z5788 u127 127),Z2426,Z2426⟩,⟨Z3594,(R Z6648 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z4708 u127 127),Z811,Z811⟩,⟨(R Z1759 u100 100),Z5375,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2667,Z5982,Z2667,Z2667⟩,⟨Z3880,Z6850,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4260,Z7024,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5031 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5599,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6244,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4448,Z7366,(R u71 Z363 71)⟩,⟨Z1224,Z5142,Z1224,Z1224⟩,⟨Z2243,(R (R Z5731 u109 109) u127 127),Z2243,Z2243⟩,⟨Z3415,Z6460,Z3415,Z3415⟩⟩,⟨⟨Z620,(R Z4623 u109 109),Z7672,Z620⟩,⟨(R u27 Z1560 27),Z5274,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5825 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3666,(R Z6704 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z879,Z4911,Z879,Z879⟩,⟨(R u36 Z1821 36),(R Z5394 u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2684,(R Z6022 u116 116),Z2684,Z2684⟩,⟨Z4080,(R Z6881 u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4292,Z7091,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5047 u117 117),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5617 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6306 u80 80),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4523 u109 109),(R (R Z7481 u80 80) u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5169 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,(R Z5753 u109 109),Z2280,Z2280⟩,⟨Z3498,Z6518,Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z4644 u109 109),(R Z7785 u116 116),Z663⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5296,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5843 u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3786,Z6755,Z3786,Z3786⟩⟩,⟨⟨Z908,Z4939,Z908,Z908⟩,⟨(R u36 Z1837 36),(R Z5413 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2826,Z6068,Z2826,Z2826⟩,⟨Z4116,(R Z6899 u116 116),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4180,Z6951,(R u65 Z26 65)⟩,⟨(R u28 Z972 28),Z4980,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,⟨Z2888,Z6144,Z2888,Z2888⟩⟩,⟨⟨Z296,Z4383,(R Z7225 u116 116),Z296⟩,⟨(R Z1124 u94 94),(R Z5080 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u110 110),Z5640,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6374,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z4568,Z7585,(R u76 Z482 76)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5197,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5776,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3550,Z6618,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),Z4684,(R Z7828 u116 116),(R u71 Z746 71)⟩,⟨(R u36 Z1715 36),Z5349,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2652,(R (R Z5871 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3835,Z6809,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4227,(R Z6990 u116 116),(R u1 Z43 1)⟩,⟨(R u28 Z988 28),Z5009,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1966,(R Z5571 u127 127),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4416,(R Z7298 u80 80),Z334⟩,⟨Z1197,Z5118,Z1197,Z1197⟩,⟨Z2226,Z5712,Z2226,Z2226⟩,⟨Z3355,Z6422,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4596,(R Z7632 u116 116),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1484,Z5258,Z1484,Z1484⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z5795 u109 109) u127 127),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3613,Z6660,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4719 u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5381 u127 127),Z1763,Z1763⟩,⟨Z2671,Z5998,Z2671,Z2671⟩,⟨Z3884,Z6858,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4271,(R Z7032 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5035 u109 109) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5604 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6264,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4456 u117 117),(R Z7398 u80 80),(R u71 Z370 71)⟩,⟨Z1228,Z5150,Z1228,Z1228⟩,⟨Z2248,Z5735,Z2248,Z2248⟩,⟨Z3441,Z6468,Z3441,Z3441⟩⟩,⟨⟨Z626,(R Z4630 u109 109),(R Z7710 u116 116),Z626⟩,⟨Z1577,Z5278,Z1577,Z1577⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z5830 u109 109),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3722,Z6713,Z3722,Z3722⟩⟩,⟨⟨Z890,(R Z4917 u117 117),Z890,Z890⟩,⟨(R u36 Z1825 36),Z5398,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6030,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4088,(R Z6886 u80 80),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4300 u117 117),Z7141,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5051 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z5622,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6320 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z4528,Z7496,Z436⟩,⟨Z1288,(R Z5174 u117 117),Z1288,Z1288⟩,⟨(R Z2289 u100 100),(R Z5760 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3505,(R Z6528 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4650,Z7795,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5305,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2605,(R Z5847 u117 117),Z2605,Z2605⟩,⟨Z3792,Z6760,Z3792,Z3792⟩⟩,⟨⟨Z912,(R Z4944 u109 109),Z912,Z912⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨Z2830,Z6076,Z2830,Z2830⟩,⟨Z4128,Z6911,Z4128,Z4128⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4150,Z6926,(R u1 Z15 1)⟩,⟨Z917,Z4949,Z917,Z917⟩,⟨Z1879,Z5515,Z1879,Z1879⟩,⟨Z2840,(R Z6094 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z267,Z4307,(R Z7173 u80 80),Z267⟩,⟨Z1103,(R Z5056 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R (R Z5628 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u28 Z3091 28),(R Z6340 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z467 76),Z4544,Z7513,(R u76 Z467 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5180,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u46 Z2304 46),(R Z5765 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3522,Z6584,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),Z4662,(R Z7806 u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5333,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z5852 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3809,(R Z6780 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4191,Z6959,(R u65 Z31 65)⟩,⟨Z977,Z4985,Z977,Z977⟩,⟨(R u46 Z1933 46),(R Z5551 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6168,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4392 u109 109),Z7262,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5085,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z5645,Z2194,Z2194⟩,⟨Z3320,Z6390,Z3320,Z3320⟩⟩,⟨⟨Z491,Z4579,Z7604,Z491⟩,⟨(R u28 Z1407 28),(R Z5227 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2402,Z5781,Z2402,Z2402⟩,⟨Z3570,Z6632,Z3570,Z3570⟩⟩,⟨⟨Z774,(R Z4696 u117 117),(R Z7844 u116 116),Z774⟩,⟨Z1743,Z5366,Z1743,Z1743⟩,⟨Z2659,Z5964,Z2659,Z2659⟩,⟨Z3859,Z6817,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u117 117),(R Z7014 u116 116),(R u65 Z65 65)⟩,⟨Z1002,(R Z5017 u117 117),Z1002,Z1002⟩,⟨(R Z1975 u110 110),Z5579,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2952 121),Z6224,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4431,(R Z7330 u116 116),(R u7 Z339 7)⟩,⟨Z1207,(R Z5123 u117 117),Z1207,Z1207⟩,⟨Z2236,Z5718,Z2236,Z2236⟩,⟨Z3378,Z6436,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4611,Z7655,Z599⟩,⟨(R Z1497 u94 94),Z5263,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 Z2456 46),(R Z5817 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3647,Z6680,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R Z4728 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z5387,Z1805,Z1805⟩,⟨Z2677,Z6008,Z2677,Z2677⟩,⟨Z4051,Z6865,Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4278,Z7055,(R u36 Z157 36)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨(R u36 Z2049 36),Z5610,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6284,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R (R Z7421 u80 80) u116 116),(R u1 Z398 1)⟩,⟨(R Z1233 u87 87),(R Z5156 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u36 Z2259 36),Z5741,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3470,(R Z6486 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4635 u109 109) u117 117),(R Z7774 u116 116),(R Z650 u109 109)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5286 u109 109),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R Z5835 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,Z6724,Z3763,Z3763⟩⟩,⟨⟨Z899,Z4928,Z899,Z899⟩,⟨(R u36 Z1830 36),Z5405,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2812 126),(R Z6042 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4100,Z6892,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R Z6938 u80 80),(R u65 Z19 65)⟩,⟨Z947,Z4968,Z947,Z947⟩,⟨Z1894,Z5519,Z1894,Z1894⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6108,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z287,(R Z4312 u127 127),Z7202,Z287⟩,⟨Z1109,Z5066,Z1109,Z1109⟩,⟨(R u46 Z2149 46),Z5632,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6350,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4551 u127 127),(R Z7559 u116 116),Z473⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5185,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5769,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3530,Z6600,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R Z4670 u127 127),(R Z7813 u116 116),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5342,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z5860,Z2623,Z2623⟩,⟨Z3825,(R Z6792 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,Z4204,Z6975,Z35⟩,⟨(R u28 Z981 28),Z4989,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R (R Z5562 u109 109) u117 117),Z1951,Z1951⟩,⟨(R (R Z2925 u116 116) u128 128),Z6180,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4404,Z7275,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5107 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,(R (R Z5649 u117 117) u127 127),Z2210,Z2210⟩,⟨Z3325,Z6400,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z523 76),(R Z4586 u127 127),Z7615,(R u76 Z523 76)⟩,⟨Z1447,Z5237,Z1447,Z1447⟩,⟨Z2418,(R (R Z5785 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3589,Z6640,Z3589,Z3589⟩⟩,⟨⟨Z782,Z4704,Z782,Z782⟩,⟨Z1756,(R Z5372 u127 127),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z5974,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3866,Z6830,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4251 u127 127),Z7018,(R u65 Z69 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5026,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6234 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4440 u109 109),Z7342,(R u7 Z343 7)⟩,⟨Z1221,Z5138,Z1221,Z1221⟩,⟨Z2240,(R (R Z5728 u109 109) u117 117),Z2240,Z2240⟩,⟨Z3386,Z6446,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4619 u127 127),Z7659,Z609⟩,⟨(R u27 Z1554 27),(R Z5269 u109 109),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2463,(R Z5821 u109 109),Z2463,Z2463⟩,⟨Z3661,(R Z6694 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z864,Z4905,Z864,Z864⟩,⟨(R Z1817 u103 103),(R Z5391 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,Z6016,Z2681,Z2681⟩,⟨Z4068,Z6874,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4286,(R Z7073 u80 80),(R u76 Z184 76)⟩,⟨(R Z1074 u117 117),Z5044,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2072,Z5614,Z2072,Z2072⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6296 u80 80),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4516,(R (R Z7466 u80 80) u116 116),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5165 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2274,(R Z5748 u117 117),Z2274,Z2274⟩,⟨Z3489,Z6508,Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4640 u109 109),Z7779,Z654⟩,⟨(R u28 Z1612 28),Z5292,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),Z5840,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,Z6748,Z3780,Z3780⟩⟩,⟨⟨Z905,(R Z4933 u117 117),Z905,Z905⟩,⟨(R u36 Z1834 36),Z5409,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2818 126),Z6052,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4113,Z6896,Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R Z6942 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4976,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5538 u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6128,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4377,(R Z7213 u116 116),Z293⟩,⟨Z1118,Z5077,Z1118,Z1118⟩,⟨Z2171,Z5636,Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6368,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4562,Z7571,(R u76 Z479 76)⟩,⟨(R u27 Z1367 27),(R Z5191 u127 127),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5773 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3546,Z6612,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R Z4679 u117 117),Z7823,(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5346,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z5866,Z2637,Z2637⟩,⟨Z3829,(R Z6804 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4221 u109 109),Z6981,(R u1 Z39 1)⟩,⟨(R u28 Z985 28),Z5006,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1960,Z5566,Z1960,Z1960⟩,⟨(R (R Z2930 u116 116) u128 128),Z6192,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4411,(R Z7292 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5113,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,(R Z5709 u109 109),Z2222,Z2222⟩,⟨Z3351,Z6416,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R Z4592 u109 109),(R Z7625 u116 116),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,(R Z5789 u109 109),Z2427,Z2427⟩,⟨Z3596,Z6650,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R Z5378 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,Z5984,Z2668,Z2668⟩,⟨Z3881,(R Z6854 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4262,(R Z7025 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R (R Z5032 u109 109) u117 117),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z5600 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6248,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4451,(R Z7375 u116 116),(R u71 Z364 71)⟩,⟨Z1225,Z5146,Z1225,Z1225⟩,⟨(R u36 Z2244 36),Z5732,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3422,Z6462,Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4624 u109 109),(R Z7680 u116 116),Z621⟩,⟨(R u27 Z1566 27),Z5275,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5826 u109 109),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3671,Z6708,Z3671,Z3671⟩⟩,⟨⟨Z882,(R Z4913 u109 109),Z882,Z882⟩,⟨(R u36 Z1822 36),(R Z5395 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2685 36),(R Z6024 u116 116),(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z4082,(R Z6883 u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4295,(R Z7093 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5048,Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u103 103),Z5618,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3032 57),(R Z6308 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u109 109),(R (R Z7488 u80 80) u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5170 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z5754,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,Z6520,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4646 u109 109) u127 127),(R Z7789 u116 116),Z683⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5298,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5844,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3787,Z6756,Z3787,Z3787⟩⟩,⟨⟨Z909,Z4941,Z909,Z909⟩,⟨(R u36 Z1838 36),(R (R Z5414 u117 117) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2827,Z6070,Z2827,Z2827⟩,⟨(R Z4120 u127 127),Z6900,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4182,Z6952,(R u65 Z27 65)⟩,⟨Z973,Z4981,Z973,Z973⟩,⟨(R u46 Z1926 46),Z5545,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2897,Z6148,Z2897,Z2897⟩⟩,⟨⟨Z297,Z4387,Z7226,Z297⟩,⟨(R Z1126 u94 94),Z5081,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2187 u110 110),Z5641,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6376,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4570,(R Z7586 u116 116),Z483⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5198,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5777,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3563,Z6620,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),Z4687,(R Z7832 u116 116),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),Z5350,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,(R Z5872 u127 127),Z2655,Z2655⟩,⟨Z3837,Z6811,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,Z7003,(R u1 Z45 1)⟩,⟨Z989,Z5010,Z989,Z989⟩,⟨Z1969,(R Z5573 u117 117),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4419 u127 127),Z7307,(R u7 Z335 7)⟩,⟨Z1198,(R Z5119 u109 109),Z1198,Z1198⟩,⟨Z2228,(R Z5713 u117 117),Z2228,Z2228⟩,⟨Z3357,Z6424,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4599,Z7634,(R (R u76 Z594 76) u80 80)⟩,⟨Z1485,Z5259,Z1485,Z1485⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z5800,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3620,Z6664,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4720 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),(R Z5382 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2672 36),Z6000,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3885,Z6859,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4272,(R Z7034 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z5036,Z1038,Z1038⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R u121 Z2964 121),Z6268,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4457,(R Z7404 u80 80),(R Z386 u80 80)⟩,⟨(R Z1229 u87 87),Z5151,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u36 Z2250 36),Z5736,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3443,Z6472,Z3443,Z3443⟩⟩,⟨⟨Z628,(R Z4631 u109 109),(R Z7730 u116 116),Z628⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨Z2507,(R (R Z5831 u109 109) u127 127),Z2507,Z2507⟩,⟨Z3733,Z6714,Z3733,Z3733⟩⟩,⟨⟨Z892,Z4918,Z892,Z892⟩,⟨(R u36 Z1826 36),(R Z5399 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6032,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4092 u109 109),Z6887,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4302,Z7164,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5052 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),Z5623,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z6324 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,Z4531,Z7498,Z440⟩,⟨(R u28 Z1302 28),Z5175,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u46 Z2296 46),(R Z5761 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3506,Z6532,Z3506,Z3506⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4654,(R Z7796 u116 116),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,(R Z5307 u117 117),Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R Z5848 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3801,Z6761,Z3801,Z3801⟩⟩,⟨⟨Z913,Z4945,Z913,Z913⟩,⟨Z1873,Z5511,Z1873,Z1873⟩,⟨Z2833,Z6080,Z2833,Z2833⟩,⟨Z4135,(R Z6915 u116 116),Z4135,Z4135⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34931 ok34931)
