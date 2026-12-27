import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s25933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870490002604060) (lf 57349) (lf 57349)) (node (lf 100617059360931) (lf 1116992771602710582) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 8559982887014198624278) (lf 5436465223) (lf 5436465223)) (lf 141303956054201)) (node (node (lf 385035) (lf 981890277923356683) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 101165405528090) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357895706) (lf 6493992592248802672672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244315)) (node (node (lf 10256632915856606773254) (lf 136347898544139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 7674593206973476683784) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859747) (lf 855785095410728998) (lf 1859747) (lf 1859747)) (lf 3342667)) (node (node (lf 10671579287) (lf 1032292) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 6272586616372495335436) (lf 106115691421881) (lf 106115691421881)) (node (lf 893005) (lf 8191246185913173721150) (lf 893005) (lf 893005)) (lf 3187075))) (node (node (node (lf 1204363) (lf 1008900880973791243) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 105561572687936) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 6494019608349008805910) (lf 16040714443) (lf 16040714443)) (lf 17181802684)) (node (node (lf 1695903) (lf 9328951372) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 7453115184498247565320) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 8191264183819008819232) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 87421711769747) (lf 11543756844) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751532957909018) (lf 936849886690279432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777123) (lf 8781695105466144456742) (lf 131407277777123) (lf 131407277777123)) (lf 3277145)) (node (node (lf 106113677910173) (lf 981870487385358364) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8560036924712169029644) (lf 5033746499) (lf 5033746499)) (lf 7449976937) (lf 1105931))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 136347495727180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 7674755344256643710998) (lf 5839151123) (lf 5839151123)) (lf 3547567)) (node (node (lf 11879456909) (lf 136348502523990) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 8559964864919107715080) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008928926708908190) (lf 7305703376888051138596) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391797)) (node (node (lf 18143888187405) (lf 12483280954) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 8560226073697495678984) (lf 12953559197) (lf 12953559197)) (node (lf 8781695141208057757862) (lf 7674701315354766327856) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993)) (node (node (lf 2886000675) (lf 94564711497772) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 8781541968785162420236) (lf 14027382921) (lf 14027382921)) (lf 811059) (lf 1105996))) (node (node (node (lf 42333143932933) (lf 981886982677020730) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119232770189) (lf 8486511200076538052698) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038389123694614) (lf 7674611231267590848538) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3260687)) (node (node (lf 10403094675) (lf 1117015860944044039) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 6125057697579801018376) (lf 169328146415636) (lf 169328146415636)) (node (lf 12986944728738332016672) (lf 8191246171619522560036) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375425)) (node (node (lf 846764701413179532) (lf 15033172054) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691405487) (lf 7305577262904345001996) (lf 106115691405487) (lf 106115691405487)) (node (lf 16644907238) (lf 999907981276201030) (lf 16644907238) (lf 16644907238)) (lf 3375473)) (node (node (lf 3020202019) (lf 8486367065097252634678) (lf 3020202019) (lf 3020202019)) (node (lf 43435877294147) (lf 855785094202769428) (lf 43435877294147) (lf 43435877294147)) (lf 8523800663) (lf 16644137080)))) (node (node (node (node (lf 548869) (lf 85771235917852) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 102261292892218) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 6272631657866327261206) (lf 6375989323) (lf 6375989323)) (lf 1153058410315055288)) (node (node (lf 1187979) (lf 105562445217856) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 101166210834470) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 6494001599448057430048) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)) (node (node (lf 100615985488019) (lf 10469605404) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603340847750594596) (lf 972878685722574886) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3490125)) (node (node (lf 14966579351) (lf 774704904525938716) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 8191048000041778364428) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315497005) (lf 8191327255104513048646) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1035933474257403968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 8191147084731138834454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14093884496544902398014)) (node (node (lf 1140957193) (lf 9060728908) (lf 1140957193) (lf 1140957193)) (node (lf 401455) (lf 5903624711100845686792) (lf 401455) (lf 401455)) (node (lf 69825498701915) (lf 8560289137286418513952) (lf 69825498701915) (lf 69825498701915)) (lf 3522857)) (node (node (lf 120407060603027) (lf 12214517814) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 1071957875511640072) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777095) (lf 909828291207708714) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 123705863938193) (lf 85770363502620) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 8191120057635816423436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449747505) (lf 10469212171))) (node (node (node (lf 9664798854) (lf 100062269456391) (lf 9664798854) (lf 9664798854)) (node (lf 24741897609229) (lf 1035947767908483158) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777875) (lf 6125039693076896153626) (lf 1777875) (lf 1777875)) (lf 3227913)) (node (node (lf 14026940553) (lf 1008926169741606923) (lf 14026940553) (lf 14026940553)) (node (lf 483379) (lf 828747002958528520) (lf 483379) (lf 483379)) (node (lf 122610177917086) (lf 8191147092427720228900) (lf 122610177917086) (lf 122610177917086)) (lf 3359031)) (node (node (lf 10478164982626875817996) (lf 123158187999296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244527) (lf 8560289124092278980616) (lf 35738356244527) (lf 35738356244527)) (node (lf 1908841) (lf 8560226095687728234544) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 11208532131) (lf 8486511174787770613804) (lf 11208532131) (lf 11208532131)) (node (lf 1777873) (lf 8781650055176219508748) (lf 1777873) (lf 1777873)) (lf 2023635) (lf 14630871130))) (node (node (node (lf 81000834017446539126980612) (lf 102263910334522) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1035947769519194202) (lf 130304007577741) (lf 130304007577741)) (node (lf 189122443157590) (lf 891813891624452122) (lf 189122443157590) (lf 189122443157590)) (lf 3178773)) (node (node (lf 12013723795) (lf 123153758814219) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7010501413119470108680) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025113761) (lf 8560226089090658467876) (lf 123710025113761) (lf 123710025113761)) (lf 3506497)) (node (node (lf 4228128799) (lf 1032278) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 8191020978444014092300) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906463915) (lf 1071967774337515594) (lf 15906463915) (lf 15906463915)) (lf 3482023)) (node (node (lf 3020201989) (lf 100062269636662) (lf 3020201989) (lf 3020201989)) (node (lf 14698537163) (lf 8191291198819703324692) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 774704900767711243)))) (node (node (node (node (lf 548875) (lf 85770362912779) (lf 548875) (lf 548875)) (node (lf 2617548809) (lf 981886981804605498) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 7969732112650693017622) (lf 7449862223) (lf 7449862223)) (lf 1007707)) (node (node (lf 1695889) (lf 9060401228) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 122058139721822) (lf 11879702695) (lf 11879702695)) (node (lf 122060489244826) (lf 828759099197227040) (lf 122060489244826) (lf 122060489244826)) (lf 3178785)) (node (node (lf 100066162565254) (lf 126454307012636) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 7305703361494888349704) (lf 12886417590) (lf 12886417590)) (node (lf 61029942616103) (lf 8191210143922015158310) (lf 61029942616103) (lf 61029942616103)) (lf 3211601)) (node (node (lf 53328528777233) (lf 837755299309240348) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 828750301761896460) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927759) (lf 8191327257303536304202) (lf 7449927759) (lf 7449927759)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 837769595309211702) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 8456421452) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436448785) (lf 936849887629803542) (lf 5436448785) (lf 5436448785)) (lf 141303889002688)) (node (node (lf 2214731785) (lf 119856096297046) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 6051207670890045292552) (lf 4362477613) (lf 4362477613)) (node (lf 69825364418639) (lf 7674593222366639472676) (lf 69825364418639) (lf 69825364418639)) (lf 3260715)) (node (node (lf 6862900449933387776138) (lf 126456051843126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 7674737322161552801800) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143526599) (lf 891813893100847152) (lf 131407143526599) (lf 131407143526599)) (lf 3162463)) (node (node (lf 1008894837821505680) (lf 8486322023603420708908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 855785093665898508) (lf 15503843527) (lf 15503843527)) (lf 1657385143260479536) (lf 11543863340))) (node (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 1117015860944044118) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106587207) (lf 6493992588950267789338) (lf 48934106587207) (lf 48934106587207)) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 1117012562409111563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840787) (lf 7969687068957837836296) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018337) (lf 936849888569327652) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 86322065875085) (lf 704588) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956063) (lf 5682263784414951669772) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121032807) (lf 891817192172601406) (lf 8121032807) (lf 8121032807)) (lf 3359079)) (node (node (lf 11476983971) (lf 94566456524844) (lf 11476983971) (lf 11476983971)) (node (lf 1777801) (lf 8191029990041315360788) (lf 1777801) (lf 1777801)) (lf 1728691) (lf 819207))) (node (node (node (lf 94567664820362) (lf 1116994971498381370) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707655931444491223180) (lf 123153758847072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843417) (lf 7674737332057157451802) (lf 1843417) (lf 1843417)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 136347495727115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8560027915313891016712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1013431976446263456) (lf 8781695104366632828964) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 6272568601973985820684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15235375275) (lf 1071971072872398928) (lf 15235375275) (lf 15235375275)) (lf 3252619)) (node (node (lf 1351842) (lf 100064014549046) (lf 1351842) (lf 1351842)) (node (lf 51132727140365) (lf 6051225692985136201750) (lf 51132727140365) (lf 51132727140365)) (lf 136356019617974) (lf 864776894657298443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563100622859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 1035930177333149754) (lf 7046750217) (lf 7046750217)) (node (lf 14966989007) (lf 7305658333195195957270) (lf 14966989007) (lf 14966989007)) (lf 208915397443676)) (node (node (lf 1302663) (lf 123151745384459) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 6051162634893771505672) (lf 12819226795) (lf 12819226795)) (node (lf 6510321755) (lf 909828290536620064) (lf 6510321755) (lf 6510321755)) (lf 3293473)) (node (node (lf 85231410240267290920763402) (lf 119858310889516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 8560081958509419560968) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 7969930279830390702118) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 10625756950164884652048) (lf 85768618475548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933595545776) (lf 8560027917512914272268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503584176538181550126) (lf 8781650092559614853200) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441023))) (node (node (node (lf 319495) (lf 100064618528822) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1035951066443415628) (lf 12550774955) (lf 12550774955)) (node (lf 123159329751184) (lf 7969849206241004863510) (lf 123159329751184) (lf 123159329751184)) (lf 3318163)) (node (node (lf 5436088337) (lf 9060515926) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 7010438362724686807048) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424395685918) (lf 6494019616045590200356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440941)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 7674755336560062316552) (lf 12953559227) (lf 12953559227)) (node (lf 135805726941351) (lf 999900284157935664) (lf 135805726941351) (lf 135805726941351)) (lf 3318163)) (node (node (lf 1008911880453062800) (lf 864785693166534700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1908935) (lf 7453340366678639755276) (lf 1908935) (lf 1908935)) (lf 974947) (lf 12482723851))) (node (node (node (lf 1400971) (lf 102259682131979) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 8456536150) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 7969741122048971030554) (lf 47834326425623) (lf 47834326425623)) (lf 3326221)) (node (node (lf 1812127763) (lf 119856096591962) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 6493974564656153624584) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 1071957877390688292) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 720662262378037388) (lf 15435874380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96111964126363120197550110) (lf 6272559594774731063308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 860261) (lf 1071961177267748926) (lf 860261) (lf 860261)) (lf 3260783)) (node (node (lf 15235113123) (lf 8486340043499488362550) (lf 15235113123) (lf 15235113123)) (node (lf 15638077577) (lf 6051252713483388846100) (lf 15638077577) (lf 15638077577)) (lf 8121147495) (lf 15435874315))) (node (node (node (lf 385041) (lf 105558217064459) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 126452293746788) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 8560226083593100328986) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 10537312403) (lf 9329164388) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 828753600028393480) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 7674638259462424887334) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 7674521151578461880332) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757540335786) (lf 1044957171689521246) (lf 129757540335786) (lf 129757540335786)) (lf 3449251)) (node (node (lf 3691307043) (lf 8486511180285328752694) (lf 3691307043) (lf 3691307043)) (node (lf 12249124504285601153036) (lf 828747003898052630) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 206716307161176) (lf 85770967367708))))) (node (node (node (node (node (lf 90117) (lf 1008892084880637963) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 864793388808405050) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 828750302432985110) (lf 6376005711) (lf 6376005711)) (lf 136904835801273)) (node (node (lf 385055) (lf 1008911878707740736) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 792723702625468452) (lf 3154468903) (lf 3154468903)) (node (lf 104576584816600607743361050) (lf 7453223284083444187168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277083)) (node (node (lf 10256777031044682629126) (lf 100066027552796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 7969741112153366380552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603340847951945826) (lf 891813892429758502) (lf 1603340847951945826) (lf 1603340847951945826)) (lf 3375437)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 828747003226963980) (lf 106115691421857) (lf 106115691421857)) (node (lf 892973) (lf 8191327250706466537534) (lf 892973) (lf 892973)) (lf 3219847))) (node (node (node (lf 1335435) (lf 94567060504620) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847972) (lf 1008911876358930496) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14966972615) (lf 828759098526138390) (lf 14966972615) (lf 14966972615)) (lf 69826438225983)) (node (node (lf 1695919) (lf 126453166161996) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 8559919828922833928200) (lf 1450033) (lf 1450033)) (node (lf 6241755165) (lf 8560226086891635212320) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 102815008792731) (lf 102266795671606) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957843482) (lf 972878683709308936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108608643271) (lf 7674638261661448142890) (lf 128108608643271) (lf 128108608643271)) (lf 3342681)) (node (node (lf 123705863954589) (lf 1008892085149630492) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 828755799320117260) (lf 6644359235) (lf 6644359235)) (lf 7449976913) (lf 100064618266635))) (node (node (node (lf 1630343) (lf 1008906381149601846) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 8456536140) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 8191291199919214952470) (lf 1794259) (lf 1794259)) (lf 3383707)) (node (node (lf 14026940557) (lf 9060728918) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 5903651732698609958920) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269373598) (lf 7453277329477995986980) (lf 123160269373598) (lf 123160269373598)) (lf 3424565)) (node (node (lf 51129505521685) (lf 12885524544) (lf 51129505521685) (lf 51129505521685)) (node (lf 12684992669) (lf 8781587002582412951560) (lf 12684992669) (lf 12684992669)) (node (lf 9076843046387410583718) (lf 8191246178216592326704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145)) (node (node (lf 3422871587) (lf 94566456328236) (lf 3422871587) (lf 3422871587)) (node (lf 15638143175) (lf 7969903243938975268876) (lf 15638143175) (lf 15638143175)) (lf 679987) (lf 1106006))) (node (node (node (lf 42334217805837) (lf 1008908580172857402) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 9150593986731289870426) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 8191120065332397817882) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 6272631650169745866760) (lf 20669825044) (lf 20669825044)) (node (lf 123710025179345) (lf 8560181053094384680996) (lf 123710025179345) (lf 123710025179345)) (lf 3408193)) (node (node (lf 1302559) (lf 819286) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 7453151215494289850380) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040960227) (lf 1044943977549987910) (lf 16040960227) (lf 16040960227)) (lf 3408241)) (node (node (lf 368677) (lf 864791192469504054) (lf 368677) (lf 368677)) (node (lf 99739700883462732043010058) (lf 7674737328758622568468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631) (lf 1106046)))) (node (node (node (node (lf 548871) (lf 1116978477548142603) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 102261292974138) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 6493992586751244533782) (lf 7449731147) (lf 7449731147)) (lf 1121531562716496056)) (node (node (lf 1187975) (lf 1035933476740448320) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 101166479269930) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 828753601639006240) (lf 122610245001371) (lf 122610245001371)) (lf 3473693)) (node (node (lf 819742003734659206) (lf 10469687324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 7305676339897124077576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603340847951945764) (lf 999900283486847014) (lf 1603340847951945764) (lf 1603340847951945764)) (lf 3539277)) (node (node (lf 14966841503) (lf 774704906270769180) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 8781343810401557757964) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941677) (lf 8560289158177139441734) (lf 1941677) (lf 1941677)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 1116987273641295883) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 105561572802624) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 8781442895090918227990) (lf 1712209) (lf 1712209)) (lf 17249018081)) (node (node (lf 2214731789) (lf 8456339467) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 7305577260705321746440) (lf 4362477615) (lf 4362477615)) (node (lf 69825498701911) (lf 6494001601647080685604) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 7305766411889671651336) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777063) (lf 936849888971980842) (lf 131407277777063) (lf 131407277777063)) (lf 3473755)) (node (node (lf 123708011454621) (lf 819749695282135084) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 8781415867995595816972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315726417) (lf 10470121500))) (node (node (node (lf 1138699) (lf 100062269456395) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 1117012562409111638) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728661) (lf 6272613645666841002010) (lf 1728661) (lf 1728661)) (lf 3260681)) (node (node (lf 11879587985) (lf 1008926172627337306) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 7010456377123196321800) (lf 417811) (lf 417811)) (node (lf 1843297) (lf 8560081973902582349860) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 10478164980977407000588) (lf 12885721152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 8781650052977196253192) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274597) (lf 8191327243009885143088) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 11476967587) (lf 1008900882987483180) (lf 11476967587) (lf 11476967587)) (node (lf 1908945) (lf 5682272796012252938260) (lf 1908945) (lf 1908945)) (lf 2023603) (lf 15033491552))) (node (node (node (lf 81000834017453136398098442) (lf 1035930177937129530) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 1117012562812010586) (lf 130303739076749) (lf 130303739076749)) (node (lf 189124053770326) (lf 936849887898239002) (lf 189124053770326) (lf 189124053770326)) (lf 3195157)) (node (node (lf 14161207443) (lf 123154631475296) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 7305649318299359805448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622460577) (lf 8781587017975575740452) (lf 123709622460577) (lf 123709622460577)) (lf 3522881)) (node (node (lf 6375612447) (lf 123159932829786) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 8559955859918876213260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040878283) (lf 972891881070067792) (lf 16040878283) (lf 16040878283)) (lf 3539313)) (node (node (lf 6778363941) (lf 1035927976699068470) (lf 6778363941) (lf 6778363941)) (node (lf 119860593516682) (lf 8560226080294565445652) (lf 119860593516682) (lf 119860593516682)) (lf 16712130791) (lf 819740903416971292)))) (node (node (node (node (lf 286739) (lf 819749693805658123) (lf 286739) (lf 286739)) (node (lf 7046750245) (lf 1008908577824047162) (lf 7046750245) (lf 7046750245)) (node (lf 100949364644900102929465414) (lf 8560027923010472411158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007675)) (node (node (lf 1302667) (lf 5771984907) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (node (lf 122060489179290) (lf 8560081971703559094304) (lf 122060489179290) (lf 122060489179290)) (lf 3211553)) (node (node (lf 819742003734659206) (lf 136349911810076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 7674638242969750470664) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731273252903) (lf 7674737338654227218470) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 53330676293661) (lf 864776897073512476) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 7453205258689818394636) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735119) (lf 8781650089261079969866) (lf 8523735119) (lf 8523735119)) (lf 3359103))) (node (node (node (lf 1105927) (lf 837769595577647158) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1008926169741606988) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292496) (lf 999900282413105174) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195139)) (node (node (lf 3288473609) (lf 123154362794070) (lf 3288473609) (lf 3288473609)) (node (lf 532529) (lf 6124994647185017716744) (lf 532529) (lf 532529)) (node (lf 105785658228184424664186958) (lf 7969741127546529169444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 12214845494) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 7969885227341442498568) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143526567) (lf 909828291610361904) (lf 131407143526567) (lf 131407143526567)) (lf 3211615)) (node (node (lf 1008911880453079196) (lf 819749698637578284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663250566) (lf 891813890684928012) (lf 126457663250566) (lf 126457663250566)) (lf 1657385142991847472) (lf 12214919222))) (node (node (node (lf 614411) (lf 100064618856502) (lf 614411) (lf 614411)) (node (lf 90673421184014633310388236) (lf 123153758814294) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232775721031) (lf 7674584209669826576410) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 8191047997842755108872) (lf 12550856883) (lf 12550856883)) (node (lf 53332689952801) (lf 972878685588357156) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 88521223348365) (lf 14630469708) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 5903624713299868942348) (lf 34638576148527) (lf 34638576148527)) (node (lf 860263) (lf 936853188446388286) (lf 860263) (lf 860263)) (lf 3408231)) (node (node (lf 12013854883) (lf 1116987274044571692) (lf 12013854883) (lf 12013854883)) (node (lf 1908873) (lf 6051225691885624573972) (lf 1908873) (lf 1908873)) (lf 135255098540210) (lf 1106020))) (node (node (node (lf 774704907479523466) (lf 102263642112058) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486540) (lf 1035951068054077536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950553) (lf 8191246166121964421146) (lf 16711950553) (lf 16711950553)) (lf 3211543)) (node (node (lf 1220629) (lf 136348770959460) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8781388844198808289288) (lf 105015777091735) (lf 105015777091735)) (node (lf 1153045214564909216) (lf 828755801064947750) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227975)) (node (node (lf 4228112407) (lf 14630764634) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 6493929530858903093260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130857723248842) (lf 999917876880851032) (lf 130857723248842) (lf 130857723248842)) (lf 3375481)) (node (node (lf 11544076450) (lf 8265123229802647207990) (lf 11544076450) (lf 11544076450)) (node (lf 59928820162573) (lf 6125012669280108625942) (lf 59928820162573) (lf 59928820162573)) (lf 2039929) (lf 85770967285788)))) (node (node (node (node (lf 1138823) (lf 94567328825388) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 1008911876090331200) (lf 3288637449) (lf 3288637449)) (node (lf 16040730831) (lf 7674593214670058078230) (lf 16040730831) (lf 16040730831)) (lf 2105581)) (node (node (lf 1433735) (lf 123154631229516) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 6124949611188743929864) (lf 16040452267) (lf 16040452267)) (node (lf 6241869901) (lf 936849888300892192) (lf 6241869901) (lf 6241869901)) (lf 3326241)) (node (node (lf 85232590831888008332066826) (lf 123156845821996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 8781442887394336833544) (lf 34638576115739) (lf 34638576115739)) (node (lf 108203214782563847118798918) (lf 8560226090190170095654) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215)) (node (node (lf 87046201075363972919820304) (lf 1116978477548535836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545760) (lf 6494001588452941152268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911055) (lf 8560289168072744091736) (lf 16040911055) (lf 16040911055)) (lf 3473791))) (node (node (node (lf 581639) (lf 100064886964278) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1117015860944044108) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 8191210135125922136086) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 5436219409) (lf 6711590923) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 7674521149379438624776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195727) (lf 7674611236765148987428) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)) (node (node (lf 18143888236565) (lf 12483067962) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 7969903241739952013320) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 1044936280431722544) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 1335331) (lf 8486367059599694495788) (lf 1335331) (lf 1335331)) (node (lf 1630345) (lf 8191210129628363997196) (lf 1630345) (lf 1630345)) (lf 974899) (lf 12483387450))) (node (node (node (lf 1663115) (lf 102263641784378) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 126452293746774) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 8191102050933888303130) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 3422740499) (lf 123154362826848) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 828750301493461000) (lf 12550824083) (lf 12550824083)) (node (lf 12986944728738600517712) (lf 8191210142822503530532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 846764701413228692) (lf 16643981388) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96114251527134608856825886) (lf 6493920523659648335884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8121032805) (lf 909835988728627270) (lf 8121032805) (lf 8121032805)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 837769594705231926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143113) (lf 6125039689778361270292) (lf 15638143113) (lf 15638143113)) (lf 8121147479) (lf 15436177510))) (node (node (node (lf 647185) (lf 105562176667712) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 136347898544228) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 8781587012478017601562) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 10470203538) (lf 1117019160754192486) (lf 10470203538) (lf 10470203538)) (node (lf 105015642841239) (lf 7010510420318724866056) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 7969786164642314584102) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 10805829783) (lf 15033417824) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 8781325796003048243212) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857051963562) (lf 1071978769453793374) (lf 130857051963562) (lf 130857051963562)) (lf 3473785)) (node (node (lf 6912598055) (lf 1035927976699265078) (lf 6912598055) (lf 6912598055)) (node (lf 12249124504285802504204) (lf 7010456384819777716246) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 141303956300009) (lf 85767678558219))))) (node (node (node (node (node (lf 155653) (lf 85768618082311) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 864793389747929146) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 7010483406417541988374) (lf 7449747535) (lf 7449747535)) (lf 1153058410315186392)) (node (node (lf 647215) (lf 1008911876090232843) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 101166076616740) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825607806998102042) (lf 8191093047033168429088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293467)) (node (node (lf 10256777044239291965446) (lf 102265050841116) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 8560036922513145774088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134568226422340206628) (lf 909828290939273254) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391821)) (node (node (lf 14966579355) (lf 15436071014) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 7010456379322219577356) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693645) (lf 8781695118660283990078) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 1335443) (lf 94564711235595) (lf 1335443) (lf 1335443)) (node (lf 1333122667527831560) (lf 8486511185782886891584) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16040714439) (lf 7010555464011580047382) (lf 16040714439) (lf 16040714439)) (lf 14093884496544902529118)) (node (node (lf 7600842271574581133446) (lf 136347495530507) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719405) (lf 5534689829625983565832) (lf 3288719405) (lf 3288719405)) (node (lf 1826911) (lf 8191327234213792120864) (lf 1826911) (lf 1826911)) (lf 3408169)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104749883086422042) (lf 999900281473581064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608643239) (lf 855785095679164458) (lf 128108608643239) (lf 128108608643239)) (lf 3359067)) (node (node (lf 123708011454623) (lf 8486511165991677591580) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 7010528436916257636364) (lf 1630279) (lf 1630279)) (lf 7449944145) (lf 10469212167))) (node (node (node (lf 1122313) (lf 1008906378532012043) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 126452293746764) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 8191327228716233981974) (lf 1728659) (lf 1728659)) (lf 3178761)) (node (node (lf 10805715081) (lf 8456421387) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 6051225685288554807304) (lf 1466419) (lf 1466419)) (node (lf 1008928926708908190) (lf 7674638258362913259556) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473717)) (node (node (lf 51129505521677) (lf 12885606464) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 8191327221019652587528) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 8781541988576371720240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 6644097059) (lf 981879283478380588) (lf 6644097059) (lf 6644097059)) (node (lf 14564253833) (lf 8191264172823892541452) (lf 14564253833) (lf 14564253833)) (lf 13651140118577370775602) (lf 1138774))) (node (node (node (lf 80999653353768227677749252) (lf 1008908580441292858) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1035947767908565082) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 7674638252865355120666) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 14161191059) (lf 1117015860944044043) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6493992579054663139336) (lf 1499191) (lf 1499191)) (node (lf 123710025179297) (lf 8781541981979301953572) (lf 123710025179297) (lf 123710025179297)) (lf 3440961)) (node (node (lf 2214846491) (lf 15435874390) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 7674512144379207122956) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040960203) (lf 1071965575314260038) (lf 16040960203) (lf 16040960203)) (lf 3441009)) (node (node (lf 6778363941) (lf 981884780365316150) (lf 6778363941) (lf 6778363941)) (node (lf 12175202411205714526218) (lf 8191246162823429537812) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7986798679) (lf 1032203)))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 102263037804602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 828752501456273430) (lf 6375989319) (lf 6375989319)) (lf 1153058409375531192)) (node (node (lf 1302673) (lf 105562176995392) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 101166881923120) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 8560036935707285307424) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 86871553228934) (lf 119857237147676) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 828759097586614280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 1318945) (lf 819740900799725596) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 6051252709085342334988) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 8781650087062056714310) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833034) (lf 1035933475868033088) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465229) (lf 855785094336987158) (lf 5436465229) (lf 5436465229)) (lf 17249018049)) (node (node (lf 3288473613) (lf 119855827861590) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 7969660047360073564168) (lf 4362477613) (lf 4362477613)) (node (lf 69825364451415) (lf 828753601907441700) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 8191210127429340741640) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805324288199) (lf 999900283755282474) (lf 135805324288199) (lf 135805324288199)) (lf 3490139)) (node (node (lf 123708011454609) (lf 819749695953223724) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 8191147079233580695564) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7047094321) (lf 11543830572))) (node (node (node (lf 106507) (lf 100064887078966) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 123152013983830) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777813) (lf 828750302701420570) (lf 1777813) (lf 1777813)) (lf 3326217)) (node (node (lf 14027071633) (lf 119853479051275) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 7305604282303086018568) (lf 3959873587) (lf 3959873587)) (node (lf 53332690051153) (lf 855785095276511268) (lf 53332690051153) (lf 53332690051153)) (lf 3424567)) (node (node (lf 88521223397525) (lf 136352327729216) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 8781695088973470040072) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 8781623053369664536624) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 12013838499) (lf 1035922479141126188) (lf 12013838499) (lf 12013838499)) (node (lf 1712265) (lf 5903633724897170210836) (lf 1712265) (lf 1712265)) (lf 1859795) (lf 15033171979))) (node (node (node (lf 95118293082253) (lf 1035930178205564986) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1035951066443448416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1549304248956297302) (lf 999900282681540634) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3227925)) (node (node (lf 12013756563) (lf 126452897726564) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 7674584199774221926408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345375905) (lf 8191327236412815376420) (lf 141302345375905) (lf 141302345375905)) (lf 3547567)) (node (node (lf 2080595991) (lf 14630551642) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 8781316788803793485836) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16040878251) (lf 999913478834339920) (lf 16040878251) (lf 16040878251)) (lf 3359091)) (node (node (lf 11544076450) (lf 100062269718582) (lf 11544076450) (lf 11544076450)) (node (lf 59928820162635) (lf 8191327227616722354196) (lf 59928820162635) (lf 59928820162635)) (lf 16712130743) (lf 837755296490422283)))) (node (node (node (node (lf 548883) (lf 837764098019508268) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 1035930175722520634) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 6494001593950499291158) (lf 14027448523) (lf 14027448523)) (lf 1007725)) (node (node (lf 1433739) (lf 119852807847947) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 5682227753418909384712) (lf 16040468655) (lf 16040468655)) (node (lf 120410617757850) (lf 855785095008075808) (lf 120410617757850) (lf 120410617757850)) (lf 3244321)) (node (node (lf 1269787) (lf 10470015004) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 7969786148149640167432) (lf 16644513974) (lf 16644513974)) (node (lf 61029808365639) (lf 7969885243834116915238) (lf 61029808365639) (lf 61029808365639)) (lf 3260753)) (node (node (lf 53330676293649) (lf 981870486714155036) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197695665) (lf 6125057699778824273932) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523735087) (lf 8560262142076933308496) (lf 8523735087) (lf 8523735087)) (lf 3383707))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 119853479051340) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206735) (lf 1071957876451164182) (lf 15101206735) (lf 15101206735)) (lf 3227907)) (node (node (lf 5435957257) (lf 123151745466379) (lf 5435957257) (lf 5435957257)) (node (lf 401425) (lf 6493929528659879837704) (lf 401425) (lf 401425)) (node (lf 105784551419033653416149022) (lf 8560036937906308562980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405)) (node (node (lf 8043618172539944263818) (lf 105565599039546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 8191246156226359771144) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 127008828350631) (lf 936849889374634032) (lf 127008828350631) (lf 127008828350631)) (lf 3244383)) (node (node (lf 8265006124671624773776) (lf 837764095402262572) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1712327) (lf 999900281742016524) (lf 1712327) (lf 1712327)) (lf 1657384043480219696) (lf 12214951990))) (node (node (node (lf 1155211) (lf 100064014286859) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 126450683117654) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 7969732114849716273178) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 1543675923) (lf 119855828156506) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 6051252706886319079432) (lf 12282388643) (lf 12282388643)) (node (lf 53332555800657) (lf 999900283352629284) (lf 53332555800657) (lf 53332555800657)) (lf 3440955)) (node (node (lf 103914654638229) (lf 15033172044) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216705591) (lf 6051198665889813790732) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121032807) (lf 972881985465417790) (lf 8121032807) (lf 8121032807)) (lf 3424615)) (node (node (lf 15235080355) (lf 837769592020877366) (lf 15235080355) (lf 15235080355)) (node (lf 15638143185) (lf 6125012668180596998164) (lf 15638143185) (lf 15638143185)) (lf 2023543) (lf 1138788))) (node (node (node (lf 139275) (lf 102263037575179) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 1117015861346893920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040025) (lf 7674755346455666966554) (lf 2040025) (lf 2040025)) (lf 3227927)) (node (node (lf 1946329107) (lf 9060728932) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 6272640657369000624136) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564843680) (lf 828759099599880230) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 6375596055) (lf 15033204832) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 7010438364923710062604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130857723248810) (lf 1044953873154637912) (lf 130857723248810) (lf 130857723248810)) (lf 3408249)) (node (node (lf 1409189) (lf 981884781036519478) (lf 1409189) (lf 1409189)) (node (lf 12249124504285802504266) (lf 6272586621870053474326) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1693419988264484952) (lf 85767007469579)))) (node (node (node (node (lf 1204359) (lf 981879282806915083) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 105559827775552) (lf 7046832165) (lf 7046832165)) (node (lf 13893198023) (lf 7969741119849947774998) (lf 13893198023) (lf 13893198023)) (lf 2105533)) (node (node (lf 1695879) (lf 9060515916) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 6272523563778688778248) (lf 12819226791) (lf 12819226791)) (node (lf 6241869853) (lf 999900283084193824) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 11543543852) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 855785093397463048) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798886) (lf 8191327237512327004198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841)) (node (node (lf 10625756967207516225552) (lf 85768618557468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595480224) (lf 828753600296828940) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911023) (lf 8781695136252470034526) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 1122439) (lf 981884780365135879) (lf 1122439) (lf 1122439)) (node (lf 12550791339) (lf 123153758814284) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 7674737329858134196246) (lf 6107619411) (lf 6107619411)) (lf 3449251)) (node (node (lf 9731940489) (lf 9328951382) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 7969669054559328321544) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195679) (lf 828759099465662500) (lf 123710025195679) (lf 123710025195679)) (lf 3522861)) (node (node (lf 18143888236557) (lf 126456320278586) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 7969930263337716285448) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266394310) (lf 1071957878195994672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457)) (node (node (lf 2617548835) (lf 9150449846254446313516) (lf 2617548835) (lf 2617548835)) (node (lf 14564335815) (lf 7453376395475658784780) (lf 14564335815) (lf 14564335815)) (lf 1007715) (lf 12886007872))) (node (node (node (lf 1155085) (lf 102260353220619) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 136347898544214) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 828755800259641370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 82814444134824463330082835) (lf 123152013983755) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 20669939748) (lf 7674566185375712411656) (lf 20669939748) (lf 20669939748)) (node (lf 12986944728738600517664) (lf 7674737337554715590692) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 846764701413228684) (lf 1032268) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96114251522628260181950494) (lf 828743704692031500) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 991337) (lf 936857586492899398) (lf 991337) (lf 991337)) (lf 3309935)) (node (node (lf 1351717) (lf 864791189785149494) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 828750302298767380) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 8121147447) (lf 16644104312))) (node (node (node (lf 90119) (lf 105558888153099) (lf 90119) (lf 90119)) (node (lf 3288719399) (lf 936823497538797576) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357961290) (lf 8191327230915257237530) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162395)) (node (node (lf 1237015) (lf 126452897923174) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7305658325498614562824) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892579) (lf 8560081975002093977638) (lf 1892579) (lf 1892579)) (lf 3195211)) (node (node (lf 12819112095) (lf 15435874404) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 6051225687487578062860) (lf 175926223028256) (lf 175926223028256)) (node (lf 1941613) (lf 1071984267011932264) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 6912663591) (lf 100064014663734) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 7674539171474529533974) (lf 1695823) (lf 1695823)) (lf 136905775456441) (lf 85771235803164))))) (node (node (node (node (node (lf 286725) (lf 85768618082315) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 8486367067296275890234) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 6125057705276382412822) (lf 5302214727) (lf 5302214727)) (lf 1153058410315186360)) (node (node (lf 81605370723245044590002182) (lf 105559827677195) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1044925281758674980) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 8560027928508030550048) (lf 122610245066955) (lf 122610245066955)) (lf 3326235)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8781397851398063046664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603338648727339044) (lf 936849888703545382) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457357)) (node (node (lf 12819095703) (lf 16644030584) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 7453178237092054122508) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693613) (lf 8191291226307494019142) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 89070240874630) (lf 94567328940076) (lf 89070240874630) (lf 89070240874630)) (node (lf 1400875) (lf 1008911878103760960) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 7305703369191469744150) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902529086)) (node (node (lf 1187857) (lf 136348770959436) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 5682263782215928414216) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690034775) (lf 8560262115688654241824) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 102814874558611) (lf 12214435894) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 1044936277747367944) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805726957799) (lf 891813892698193962) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834057990211) (lf 7453250294686092181516) (lf 47834057990211) (lf 47834057990211)) (lf 7449944113) (lf 10470088732))) (node (node (node (lf 1188959098322862084) (lf 1008906381418037302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 119853479051350) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 6051252716781923729434) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 11879456905) (lf 9329164374) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 6125012661583527231496) (lf 450611) (lf 450611)) (node (lf 123160269275294) (lf 7969786163542802956324) (lf 123160269275294) (lf 123160269275294)) (lf 3522869)) (node (node (lf 51129237020685) (lf 119859653066816) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356244535) (lf 8560262102494514708488) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 8191291214212866113584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 3422904355) (lf 1008900881242652716) (lf 3422904355) (lf 3422904355)) (node (lf 15637995657) (lf 8781559983183671934988) (lf 15637995657) (lf 15637995657)) (lf 2023651) (lf 14630838362))) (node (node (node (lf 81000833945388945089052676) (lf 102261292744715) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 119855223963738) (lf 130304007577765) (lf 130304007577765)) (node (lf 1549304248956297302) (lf 855785094605422618) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3424531)) (node (node (lf 10403111059) (lf 123154363039840) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 828752500516749320) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345490641) (lf 8191291207615796346916) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 2214846487) (lf 16643981398) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 7969660049559096819724) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040960171) (lf 999910180299456586) (lf 16040960171) (lf 16040960171)) (lf 3457393)) (node (node (lf 827429) (lf 1008906378532192310) (lf 827429) (lf 827429)) (node (lf 12175256455500754599946) (lf 7969930269934786052116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986798647) (lf 1138814)))) (node (node (node (node (lf 286731) (lf 85770967695388) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 981886980059775034) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 7674584207470803320854) (lf 7449731143) (lf 7449731143)) (lf 1040507)) (node (node (lf 1433745) (lf 105561572507659) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 118759604838488) (lf 11879702699) (lf 11879702699)) (node (lf 122060489244874) (lf 828755800662294560) (lf 122060489244874) (lf 122060489244874)) (lf 3522845)) (node (node (lf 100065692762246) (lf 10469802012) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 7010555456314998652936) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 35736342732817) (lf 8486322014807327686684) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 6125039685380314759180) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523735143) (lf 7969930299621600002122) (lf 8523735143) (lf 8523735143)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 94566456066059) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 123151745466444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223437) (lf 891813891356016662) (lf 6510223437) (lf 6510223437)) (lf 17248821441)) (node (node (lf 5435957261) (lf 119852807929867) (lf 5435957261) (lf 5435957261)) (node (lf 401453) (lf 5682272789415183171592) (lf 401453) (lf 401453)) (node (lf 69825364451407) (lf 7305658340891777351716) (lf 69825364451407) (lf 69825364451407)) (lf 3244331)) (node (node (lf 120409073868947) (lf 12214632502) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 7453376393276635529224) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108608413863) (lf 855785096081817648) (lf 128108608413863) (lf 128108608413863)) (lf 3539291)) (node (node (lf 864779649745649808) (lf 819749696892747820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 8560081960708442816524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657385143260479568) (lf 11543085067))) (node (node (node (lf 221195) (lf 1035927978913873974) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1035951066443415638) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14497235092) (lf 7010483408616565243930) (lf 14497235092) (lf 14497235092)) (lf 3178765)) (node (node (lf 14027202705) (lf 1117012562409111559) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 7674539163777948139528) (lf 3959840803) (lf 3959840803)) (node (lf 53332690018385) (lf 891813892295540772) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 88521223397517) (lf 12885934144) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 5534689831825006821388) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047274597) (lf 8560289146082511536176) (lf 7047274597) (lf 7047274597)) (lf 3539301)) (node (node (lf 15235063971) (lf 1116987273641754668) (lf 15235063971) (lf 15235063971)) (node (lf 1908953) (lf 7674521155976508391444) (lf 1908953) (lf 1908953)) (lf 1859763) (lf 15033524320))) (node (node (node (lf 85771571798154) (lf 1116994970222805003) (lf 85771571798154) (lf 85771571798154)) (node (lf 8707709976289488486564) (lf 1117015860944076896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 189124053827673) (lf 7674701303260138422298) (lf 189124053827673) (lf 189124053827673)) (lf 3326229)) (node (node (lf 14161240211) (lf 126453166162020) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 7969732104954111623176) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564909264) (lf 8560289139485441769508) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162439)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 6051207673089068548108) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040681643) (lf 1044949475108126800) (lf 16040681643) (lf 16040681643)) (lf 3424627)) (node (node (lf 11544076450) (lf 1116992771199778870) (lf 11544076450) (lf 11544076450)) (node (lf 44535388921869) (lf 5903651740395191353366) (lf 44535388921869) (lf 44535388921869)) (lf 16577781943) (lf 837755301926486044)))) (node (node (node (node (lf 548899) (lf 864785690750451723) (lf 548899) (lf 548899)) (node (lf 7046832167) (lf 102263037919290) (lf 7046832167) (lf 7046832167)) (node (lf 14027448519) (lf 828753600967917590) (lf 14027448519) (lf 14027448519)) (lf 893021)) (node (node (lf 1695883) (lf 119856096297036) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 5903588682303826657288) (lf 11745452199) (lf 11745452199)) (node (lf 999919527894007962) (lf 891813892027105312) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644571321) (lf 8191147077034557440008) (lf 16644571321) (lf 16644571321)) (node (lf 56631493189671) (lf 8191246172719034187814) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 10625612834976808796176) (lf 1008892084881031196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 6493992581253686394892) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291535) (lf 8560289163674697580624) (lf 69826438291535) (lf 69826438291535)) (lf 3408255))) (node (node (node (lf 188423) (lf 100064886882358) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 123152013983820) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 7305766419586253045782) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 3288604689) (lf 123154631229526) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 828744803935240200) (lf 106114751783085) (lf 106114751783085)) (node (lf 105785658228184424664121374) (lf 8781397866791225835556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391789)) (node (node (lf 8043618172539877081226) (lf 12482871354) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 8560181037701221892104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805726941383) (lf 972878686393663536) (lf 135805726941383) (lf 135805726941383)) (lf 3277151)) (node (node (lf 1008911880453079184) (lf 864785692227010604) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1777863) (lf 7305766414088694906892) (lf 1777863) (lf 1777863)) (lf 1007735) (lf 12483354682))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 136347495727190) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 828753601236353050) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 1812111379) (lf 119855223881739) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 6125039683181291503624) (lf 12282388627) (lf 12282388627)) (node (lf 53332555735073) (lf 1044936279626416164) (lf 53332555735073) (lf 53332555735073)) (lf 3473723)) (node (node (lf 103914654638221) (lf 819276) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705567) (lf 6124985642184786214924) (lf 69823216705567) (lf 69823216705567)) (node (lf 8121032805) (lf 999903583229689918) (lf 8121032805) (lf 8121032805)) (lf 3457383)) (node (node (lf 12013887651) (lf 837769592960401462) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 828747003763834900) (lf 14564335753) (lf 14564335753)) (lf 8523817079) (lf 15436144742))) (node (node (node (lf 253969) (lf 102263910547514) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 1117019159478976612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950553) (lf 8191291202118238208026) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 1243008891726479364) (lf 8456536075) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 6494001586253917896712) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214162190496) (lf 7305703377987562766374) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293511)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 7453160222693544607756) (lf 1581121) (lf 1581121)) (node (lf 130857723052202) (lf 1071975470918910040) (lf 130857723052202) (lf 130857723052202)) (lf 3424633)) (node (node (lf 1368103) (lf 1008906378800791606) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 6493947550754970746902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 206716307161192) (lf 85771235721244)))) (node (node (node (node (lf 1335431) (lf 1008900883591462956) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 105561572606016) (lf 7046733833) (lf 7046733833)) (node (lf 14966972619) (lf 8191102048734865047574) (lf 14966972619) (lf 14966972619)) (lf 1941693)) (node (node (lf 1433759) (lf 6711509003) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 6493884492663606050824) (lf 16040452263) (lf 16040452263)) (node (lf 6510321741) (lf 7969903254934091546656) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 136350985551916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751532957909034) (lf 891813890416492552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214755541699262988326) (lf 8560289140584953397286) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227993)) (node (node (lf 10625756967207516209168) (lf 8265123215508996046876) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602263833815416992) (lf 8191102043237306908684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407076245678) (lf 3539327))) (node (node (node (lf 1237127) (lf 981884780365135883) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 126450683117644) (lf 12550758563) (lf 12550758563)) (node (lf 5839151171) (lf 8191246163922941165590) (lf 5839151171) (lf 5839151171)) (lf 3482023)) (node (node (lf 10805715085) (lf 126452897726550) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 8191029983444245594120) (lf 97318457409680) (lf 97318457409680)) (node (lf 123160269373646) (lf 7010555471708161441828) (lf 123160269373646) (lf 123160269373646)) (lf 3375413)) (node (node (lf 15944730714125) (lf 136351925076026) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8191291192222633558024) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394278) (lf 7305766433879904206896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)) (node (node (lf 2885984291) (lf 864785694911365164) (lf 2885984291) (lf 2885984291)) (node (lf 15638077639) (lf 8191246158425383026700) (lf 15638077639) (lf 15638077639)) (lf 1007667) (lf 12885426187))) (node (node (node (lf 42334217707533) (lf 981886979388424203) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 1008926170010091610) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 7010528444612839030810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 8560009900915381501960) (lf 20669939732) (lf 20669939732)) (node (lf 12986944728738600452128) (lf 7969885242734605287460) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 14630469718) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405495) (lf 7010429357724455305228) (lf 106115691405495) (lf 106115691405495)) (node (lf 16712016103) (lf 972886383511928902) (lf 16712016103) (lf 16712016103)) (lf 3342703)) (node (node (lf 303139) (lf 864791190724673590) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 8523800679) (lf 16643981323))) (node (node (node (lf 253963) (lf 981890277923356679) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 101165137092630) (lf 4228259887) (lf 4228259887)) (node (lf 104576584825608357357961242) (lf 6125057710773940551712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195163)) (node (node (lf 47830836371475) (lf 126453166358630) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 7453232278088559411208) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007331) (lf 8781442903887011250214) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 14966595743) (lf 16643981412) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 6125012663782550487052) (lf 175926222913568) (lf 175926222913568)) (node (lf 893029) (lf 7969885257028256448574) (lf 893029) (lf 893029)) (lf 3539321)) (node (node (lf 88859811120685952352403462) (lf 1035927978309894198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 7969687076654419230742) (lf 5436465227) (lf 5436465227)) (lf 141303956185273) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p25933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8260208208840f0104103420b8082082a120c0590481044e01f811280e70154039410d807e04326d4c0571b5104ce02b81328263015c0984d9f8082367a335c6470f0619ac07b410b807e042a77bc04f01ae04ec08c4ef58d8a1aee3b486ba9de702fc037c05500dd3bc60bd81109c5b00fc7164683809e1a0a777c17f09ca06c2776c4e503650ece02183b28d07047c341822e9dd71394774c17f098d1ac66f484c68d071ac434146dd8e721b72380c6df0e0119f63c0867c9dcf38f40ff4ee584ea3b8e06082c09dc3015c0c28eda9dbf05ec05246ad811a024426446618d5a08ba043c661010d1a8601e86a09dbb033c20b80a49db7033c75bc4190149193e32780688ceb0a54160465f806a021c01a865f0ee219d475b81009db30de40cb4ed780a239ba76ac6ef0c893b4e01a80530c763afa3b5c76b0dda1bac1bf4ed18cfe1bc2749ce9303393b3e1d083e69d9b033c72946fd8f061bf2729c059051e0292379c0871ca6040a32dc0870cb6197c3c087710c8a1bcc023800907513b2e0608ec980820a440524ec582de013c7624ec78122028c15f4ec581b20b9c7374ec3805201a2760c09105813afe1ff803507420eaa75ec0350755199633280869d7700d40814eb9811a027c15f4eb785ca081275ac65b010d390e0438e4303393ace04f82c09d63090c15d4e498032021c72486328d671ce43594eaf81be3ab2087c03f021d3ab601f818902193a9e01f80df1d4d3aae0e582729c7f037c71f4ea9807e3a9e0bd810c8df31b7c37c464f8c9e021a32ec65d010d392e18e80871c960462752c035015201940238ea38c92194a114c31d04513a8624c843d094e11fa3a0c0410e813a7e0c18e9d85260dc2748c09f1d213a6e02882289d330ab41bf4e9786960dea74ac26f04ea030474646d38f121b4a749ce550d291ac63ad86b09d2302341604e8981823a22747c0cb0581196638b86df0cb1195e35987390cad3a3614882c09d171ddc3724e8984ca0afa743c29104093a162fb8e838c321dd43c487868d4f1b143b486a69d03023404c80489c6b00fc06f810e8e830a4471a44dd8e82137273fc5d70bed39f63cb87278f121c9a73dc2b306f51dde3bc87768cc7198c0434e7985920b7a370c37b0da31b8436846298bc212ac3144e7785920b723c9c7950f26389271fc03f030e38fa736c2c91cd939d611586ad810e392435646ab8f021aaa739c1c10a3207fa34fc7710d3d39c634a86498ee21922088c03f022139be01b80871ca6041a736c2dd1c1e0c82735c7950da139a616e8e239c4617da328c7830ca1190e32186289ccf36ac3a34e658f061ab2327c65b0f02193a31dc6f9010e18ec3324e638cbe021a730c0870756197c72fc7710de539761d0845b075d396e06c8e509cb3016c20a80a49caf394c0434e519ca2021a72ac7710ce9394e33a87710cbd3946330852d020119c63c086709c77021c71d86449c9f1d6c3414e4d82da040233fc7830cfd1bbe3c086ee9c9719fc724c7830cb9391e1c483709c8b1a440cc4e439c761a4209ac05702691a8605e80488217037c08546778cee1d6c3504e418ce21e0432246a38f0619aa31cc6390d4538fe179810a9c7b1a8c04386390cc504de02b80e7026d38ee3c0865a9c73023404783749c6f010414e8e3583920812719c041053a072410347678b6218fe31f87669c6336b42fa4e2f8c4e190e3c986430f0b1e1430c4e2d818a01226d7c057026d0dbe2eb8dae86db0dbc04f836c8d9f02841b846418c821b3a707ce0f0da138ae0e981d50ba538a623a8e278abe1812712c5d71c21382670486d09c471dd4360c7890d8118f63bb863d0dca0dea710c2a306f5387e221844e9c27062c70a837089bf186426f8e130f0d38762f6862d061e182270dcddb004d1b8632186e09c33072c0f74e178bc618a2364c7950d91385605184c69c271e2439f4e118c1e18a2707c7950d7d377616f86c38c323774361476f8ede1712392c7250f2a1a22706c72d0e8a1b62705c7950e4938263ca87729c0f06ac27b47198f2a1c62702c7790d85380e14c82409c0311cc31586048ec3183c31285af0f261e543b04dff89b61d063bb87790e8137f62f1834d05d137ee0e681cb066937e601e80c7009137de06f80fa9beb18ac3064df381f637c601281f09bdf0cec19a4ded811a02442604deb867e18826f4c091014206c26f3c009000a000420084570752040c6f2c6f50a5b1d6c33b45238a4614b42e94de3812e02740134de18afe377e28586190e9637763bc878a9bb707340e785d29bb3010c30285eb0765375e062817b035d2f9621380a497a32fb45e8845717c937560bf84c09ba717ac3054dd1818a05ec0d84dcf818a1cc601e804883731e0439841b3837202340d94dcd88ee18326e5c0cb1b930e4c1604dc7852a167a6e2c05b083a0faa276c4ed0c41139e27386209b8318bc31044c380b6370225fc4c3014212fa6e1c17f09d210642624dc1882a0faa6dfc61906f61e1c3c486e29b7b0d0c3104dbb868218826dcc5f70a0a36de3ba87498f121d226dac2511b67186435d87690f1936c621a8437014936be2fb86271b5b1dcc6d5c7950f2536a607781329b4f17742fc4da5888a009a6d1c583056216d26d0c613059a0d1c18f4d9f83a20a5c106447d89321844253843d08f90fd62c0849f07e9) (q (ReplayFast.packedGroup 6 0x404e75d834300dd4046263900f811a10e2806c0cf0871402e28c83aca01303643794d9180a6102437d4ca18442343264fcca11b22134c64f4ca1899e136465050078182097403850058bbe189a801c0cb200305f40524fff87260af27fec0cb1ff705fc0524ff9851e096c7fbc1cb04813fd62bf8fca8f271e4c3b94ff38aae36de2858db70bed3fc61588dbe9fdf16c47f6c63f0ef53d9e7b383a89fd70fac2bd4fe9819a02fc5b24fe780520fbc0334fe588f60f8a7f1c16d01b204627f0c059053202927efc4c316c53f7606a80d916a13f6e0768dae8de700dc3794fd9848e070474d4fd784f606fc122822a9fab060407381129caf059c72b81049fa7060c195829906d53f461a28227065d09a613482c3818201c215ec2c3011e0af2372ce050dc93f3e1af82d3065d3f361cf8f2909ed3f2e27d85049f93163c6874fc78a3a1d443a34fc58e861e727e1c62d0c413f0607081309f7f0a641b94fbd88e6387a7ddc4270b3d0fde217878f07ed3ee606184389f6f0d0c7dac58b0c413ece333863f0b693ec6238844e890b12b4242432386960c8a7d7c62f09dd3eb62ae85f69f573e9c36a8e051cf13ea611c8dee9f4f013c0288f80873706ac1cd4fa58e7e136a7d1c12b09213e862d28624890312a42404f9f8b860c927cec5d70bf13e6e14c83709f3310bc2c083f69ef312847bc4f978886123a7cac12b1f27110c2484f91856209527c7c33b0c413e362ab85f49f1708e42ba4f898f0a0b2473583249f0f0ce43104f859d0617d27c1c239065d1cae383872a9f030b241924f7b80a601347bd4f7f83ca095a7bece830bf13dee21783f69ef3013c026819302913dde75087290eee17e27bac055017e029278fc1971e3e01921aec31d06b93dce0bf80cd1d6d3dc601b845b0f0237940834f6f828201927b6c27f06f20d627b5c4fd0ae53da613f83790cc61b741ac4f679daa011a7b2c18101ce04c26d4c4891b513d8e0328f1f03313d860b982e702013d7e1e7844e8caf0a0c0e086569ebb061c0864f5b819e0afa7acc501004d3d5e23c84c09eab1064263453781c603941d985318a6214dc2e94f5388f21322759c4430929392e75981ae8cc301441428e4a89db0144142831d0cc10e5e14983851e95055e0ab8391872e0e44310415782ae13b41608f51814610e27a7c26900e13d3614980cb07120aea7a5c0cf05813d2609e81969e8f100c37d4f45807e061c0524f4389d206da7a0c02501f53cfe1c686209e7b3a8c0334e458ce2391279dc29505753ce614a82be9dbf00fc76f4f37813e06ba79ac2931d1d3cce1438e629e63101437d4f2f863a05bc08c4f2d870a3cae14982c086c70d8c0524f298526062c76d4be583162f92793c59f1e4b13f42bc4f2389b210ca790c58b04e93c7e32886929e3b109c7814f1b88460eca5f2c2a117c93c6627e8542863f0b2418f4f17827e03da78ac2dd0d821b8c1bd4f1389b20662788c52907653c3e33b81fe8033040c29680189e1b12542644f0b811e02341b84f0988b6041a783c6fb1c893c1609c80fa9e070a842cf4f019ce6066277fc01f03d93bf618c836a9df714341d94edd86320462769c58b04dd09c621280a484db09c430f826c9d9f15fc3864ec585420dc2739ce730d293b0e33580469d7b061c0884ebb818601c275ac58b04e5195e032865704553a963298e738cda03da736c26b00e139760b886fa9c2f0a841b947958eda1d0c26d479181be3a04086478f8e121db23c6c0df02190c2e0a98ef286070c0c2e5830a8cbf010432f464f809a193a321c60f0c851e2e2038ed284530144114478980a63b3a3c3c2891d891e0e01d8e728f03102472e4779809a3a921b7c60f06dd1dc60218edc8edf059c75d476988023af23afc04d1d851d763098e6c8eb7183c70b4047806a011a242c6110909120630884808233013c08c4069809a01a2115c0510455046e027811a823f013c08f43ab80760eaa032c04d00c90f9602983e4875300ec1d443af80760eba1d6c03b07590476027811c83ff00e40ff4107806e041a081c0370205041601b8104820300dc08043e380a60f8a033c04d00cd01ae026806a87eb10bc1fa422f80a208ba1f3c05307cd18963078624863f184c18f44838c22120a23fc61108fd0c9630983248647184c19143218c260c82313c60f0c4d08b6028822c809300fc02447558ef21dba06ec77901b91d2e3bc87548d9b1de436647458ef21d2a386c7890e191c163c487048d6f1e2435b46358ee218d238fc7710e3d19b63b8866c8df71e0475a46ed8f021bea375c6ed0dd51b6e37686da8d8f1bb436346bd8dda1af2354c6ed0d511a3e376868e8e871d143a1472d8e8a1cb2384c7450e111a363a2868c88271da420947578ed21d5a383c7690e0d1d363b4874c8b8b1e542e247518f2a1d4236fc6df0ebd1cee36f873a8e471b7c39147178dbe1c5a39cc7390eb91cde3ad87368e431d6c39046978eb61a5a319c7830c6518663c886188edb1e3c30c470d8f0e1862333c78d0c3118de3c586188b8b1db42e244138e1a104a06ec66701b9006631b80188c6b18d400c46338c66006277cc31d02de0a141ac4e4d81b200dc7264ef782ca3bda743c0411d0d3a863088ea08c53183c3144e298bd638a2701c0591c050fae02d83ea80e30154038420580820812106c0410419) (ReplayFast.packedGroup 6 0x115c8275065995e086c67b5063856620d258ac20f04222c52830cff520bf40d416e505d8082007c0f887d303ce32ca82dc043008200fc00f81f10f861f4c0f38c0708ae32ba82cc55f207d412e6ce904aa0a70844663504b88ea010400f87c320a2412c68e821103e233b2825c4750f8600fc8298c432096414401f8041183e026c10a8f4b1851412e020803f20a6307c23a904b0c5a0c3c81f90578bd6389a82ac84303fa237a81fd03f0f65414e3e1904b0086010422b8d1720a618b418787b303fa38a43eb505380861f0c22b8d8708ea414402080431a2e026c10a8f4b1a854146021803f007a2d1455f84571669413e159887aa09711d46ce803f008601046b98d6d1ac230cc6858457209617ac2f6904d917e07f441c504b9ae6010c6b0803f1866115c04d86090c5a21ec7a582b31a71367604e8099098d36360ff8677020d362e6ce8d8b0a2236326cec5130a323672824cd610a3235ea823c58f0c4941161a6875b20870dec820c6eb0f3d2c661078b18a07f07f43eb503d842e2b92819cad7042e2b62817c09b01160b02816c219044232227e7c3390739208e0f181e710453e3610a821119793db610a8d309e4b007c0f84e838c961bd41d48009008d39260b48f6c9bd717342e881da98bb0cec1984a8b83020432540c52f202929fe6498215191923ae0508091036d236627e853c9197097c15f48c7867a188245ec47b023d22de0b680d9020d22c601b81750cc5229e14181fe912f11341ee4865821a0c32430c3390661213619c8fce908f0104103802301491c963ba87490a0505263928148908318bc6f5483b82fa3f822fac5d70be920de3b185b49067187c038815c9037127c3c783f4902b016c02c8f24901b0e6415185b08ecb1d143b2480983fa34323f7c55911e51a0e31686068497092c19f805500b24094790424b8496202443887c510661774817880d068a3eb43f785dd102a40b402c80570eea1dcc364870d0c2216fc5458a7f15020ba414181c102da0364341480d84961f144198815205e02540448023106d1fbe40d886511361fbc24e880c906f0abc10282bf105b308c67a82e71a5d206e24c880d9d662182404c24b10661f1431687b11002181c2af886d10d2205404a808900460afc0f782af03ca07f465547b58e32117a125c7c50f6a18bc12587fd1003025c04a805b00b2171c2f58bdc8ffb11cc304424b8f6a226c12587c5105a203402a8057114e018c75988d3022e2e0a3f5c1e50a151ed63e287b510021fac1a080970126015402c80571d66057440d84c1176a31b4696831d048e355c1c48d388fd720043da87c51d661ff404b809300ae22c426087ea90033acc3da88b1116e12a446347b58f6a129440087e780b6015c24947b58f6a1f1404b809501260dd42638d5706aa1f9a400c801119612ac46c4801894e12b447547f7874239223f5c11718d91ec604a87ab80460812125c7c50f621eac41d824b0fd63acc420811700aa015c5c18063106d092e81787c50f621eac41d87f71d06025402a80590046015c24e8117059a184c62e8b8317f2092c30c86db06420b9c1028c568fef3acc400880909361fda404c8970c261864363884d101120ee44d88470bba0d0402a805702be03cc73c86c70efe40ca3d5c7b110761eaa426c1eb1ced1eae42687aa912f161c404484d9d66184c02a80570682057c07987c90932407c2c4889690771ec430984a1117a21343c28eb31c16210408b8ea1107522f63d884a10c2622f42c3870d0eea186436d82cd1d663e3419081171b4e11944584f8d9d661ec42508613117a161c38687750bba40f408b8f8ca07b3acc3d884a10c2622f42c3870d0eea177481e8f8d916211947c6503d86aa1ec42508613117a161c3c28e0b1d42231a5eec59f0af522f62ee84a10c26160c38687750bf2119445e4bd797ba2f5c09e8b5ca0770b7c81cc6c70efe17e281bc05500b2409413650358e9a1b12819c5f70aae1f5244dc34100aa015c44d502d8b0e21a2741ceb30f91316e5ec813d16a91b0e3618e7698b33c9c2bb4bf18eea1b0473b47c58f8a0c52450ce831f59226e0d5815c912f161c45047c58c5a1f141a0903103562fc41a09031035618b402a80571d6618840af80f30afa0b1c16f86c71c0a225c30886190936126444d48978afa218446586130c6e127c44b4bf38ab214125f8c833108e0b245f882df0d8e184c7598621108215f48194bf180aa015c079815e8f8b02540118205205e40d43d587b51d66008407d80890e62024c3dd87c9022e1f145f8903718b240e423981b120592fc604487310046015c5f98aaf042207c45f84c5981121cc404b809300ae40dc81c8c5908aa132462d503985ce08443ae503780aa015c5638a9505ce05045658387158540d63d58eb3004203ec04a8023040a40bc3da90350f752f365e58b4f027a2f3281ac2cd00ae1f2416f81170d7e2f2c5ea8e6b05ce0c82759c05b00ae3aca819c4990c3140c602a805702b940be04980210225148629085d2a05b015402b8c4917aa05045bf47678ece199a815c6670e9a140a814c273204f025404482c0a04b008c0f850238c261c32810c5810ed921362c3884ca03f0b246ee4ea38052011c751875ea03b0a5c0e882069c833904080501b8522405280cc1d703b2174a80bc05104f6198a80ac1c9040d))) (q (q (ReplayFast.packedGroup 6 0x43a8a5c0cd036e028421c50fba1f618628a4c2af0b61451e705847ea28b0bc41975143a26a12527dfc3351f7e0cc28a0c2b10b6144fe38687970c493a963c28dab1d4944f61638ddc9bff37fc2fc513b82b6057c05f8070a27316fc16e4d9b855e0942366c5e30d993656156837a994f365465384d31b3544de896832ea26b107c2635127867a449c198817d02b544ce198833300b244b2898c05700b20cca897c089012606dc818512d85b20b6c013470b893e1c2a895cec7073944a6750892aa24f056c0af80bf036d279624f849913c94496217849f0f2940ee2eb903a9f4b129c7d2847c9cb700dc72d4fc5895611947e28ea4a247069c1ce51218b1e1d8288fc5c908921812432c35f05a621927f7c1e305b938c67f78e7e93e712ac2328e3093cf27cc24d89e6a1bf437c35c511d83c643e288dc70d0dc60dfa88cc5d7155339fc6dc87750b822aa282fc5bb20bd291e2548a46a22f127c24c8a34a22b17bc27f85d294a312b42548a50a22728dc24d8a5ea22317642ed8a5a9477173c19744dd89ba17e24d2c49f1349269e1698367065d266e51d899b093e269a51dc4a3094228ea4d1c9a3093e12844cc49a3946e128c4d1510f94e2127c521510d85a617b42e9463d8c7a17da2facdff0be9442e16983369e2b0d3478a510983ce3c52882c6c72209441e2568a4ca20b16ec16e5103894e2962880cb6108b62da287fc2c70bce1712710c3451c4140d681a82e2a1fb0b4c2f78308a1f71bac74c50f9858e0b72837d06f0c3143de19c82d306be0cc287ac5c9092143ce16390f285c340d417050f383ba0b72392c5850e4943c62eb85df14ed43be0c989749f8b3f1426d50ed81420dca523c4ab148d3f0e19f8fc2a1d7038407d50618bb64182874c29921cf060c1b84fa58e4e3e92872c2c705c1438e31586209c13178c1a68626863f0d2c73f8e09063d43462a8904721a21e62867c60f219d411e2ef9046a1c33fd42d8820f0a39437e70282e2a1bb1afc16e4a4f895a293a86dc179073943662ab8db8a1af0ae413b50d5813e06da707cf811c1e39da3c9c7930bf1434e04d8026a1a31ddc73f50058b1e4012867c70d0eea39fa72bc0371cad43362898e30a19715442c78e30a193183c38687750be9431e2bf86189f13184c7c44f7d8c1e175c7be506188ca3df2816c54b20c13d8e0558f628cc305bc33044ed82de13b2722c0b11c893f1e2a58fc68e4b1534392451b8bbe146a741c0b51d0529fe8168a7e9013155440450c581620662808c41920213dc60ba8f7086bb0a141ae4537884a14da3c5c0b50f152fce2bf8bf2a127162c8494f1781ae3c5a45ec1711179402e207900aa0070a4c8014f6f805e3dba242c43d0909120624c84809ef716047bd4229850a08a23c4c4070f111e0e14387828f0300ec3c0477980521de2853c1d3214d42560c29094a18706148425077805e41da545c0e715153fd62a58ff4a1830d343ad50bf8316385a809c0c320253d3e0618f4e8ebf02a43af4dcd8c563732848c525212136a60c28da8a17b126424f8894a177109c856c29b01491c2e21784da87f315f4856858b00a6013438583f8a173199c38383f8a16b183c333470b8e161c1c35e90b4a16f183c30888d6a16b199c307804d00a220bc7bf88f6a16711c427750b1835613d2857c1c9040909566d98254a15b227c856858b103142b62be8051009a07ac12b86b91c0a1af416e85bf0c312fce0f38bf2a157153c0f285871f9542a6148820a8cb7196c00180111ecd429e1778208a14b072410450a38b9e150a850c5d10611229e0e088a6a13f1d942d8509d817a01ba84dc25b1c313f060c28fc0a13313fc0134e318bae38c4312509786ea0dcc19c8334a0f303bc2468daea0cb419410a90789c8b05b47228e4ca12b107c24584c4a12708e413746cd8b1e189c3cc86cd0e960ba42e0851c9f8f13ec7fa858f1f8d42462e385cd1c56423e14882068e4b176427d87250bed42362c28db8a1171bb41f25089829e01ba6d6c6251b5a17e2843c4e31ead42162458132a1073a6c35990169e3f05040558f1ea1031f2c3ee507f82ea41f622d8102a0f7387c26150798422330283bc1410156019a78bc02f1e2d41d62e4844ea0e71bc4838c6fd07c93cfe8178395872a3cfa28dc58f0a3541be36382e2897319ec39d84b8a0db176c2fc506b88b622ca82dc58703d60b8c82cd0350a15414e3c98e7ea09f059c0ce504b8f6e40e681c8e78838707140e185c496331bd472f852d1cc600340814b0596322c12804c6fd0d39151636082e28a8315142e385409d4b175c3124e25869638926f0c3a107c52b0e0b6900895531b0416e4a9783ce39da54aca9515522a4c09e8aa6952b2a5454b813f15852a560a0813b15292d1675280668fd7161c3f54a8382ce1bea44ec4990c851f2e23a87ca8d0717b418786828f97412c2158043007a0f7444e8e1d0f96157c81f905c913b22743e5809b0116007c3de82c103e241741599052913b1f2c01e8d9d16891f2e3e58e1d113a17ac81f905a913b3874316860520b2416a3e5d04b085602640458043008200f400f81b707ba22740f3854903e22a0c63f84d90f95227646d842f11392a0e0f3808b01360b048278a830f9613546f0504f808600fc01e82151562413c5754f15858e3c52834c2b306fd419e22b8c06a09f) (ReplayFast.packedGroup 6 0x113c1e7856f0a811fce307809d0132131c2e4848f199207bc43185d50b96010401f803d003a17bc68a83030bf236b43ba87730efa163436086d31b561d0c67f8339065e3e8c07d844f079e1fcc26d8569072a1c342d58b4899ff3324411904710d5208e67f81150b8e39dc7c082270aea162c4114d15868a1e4a67fc09d0132131c87a47f38942127c3f94cf7808600f459a8519169522e644887251171338e1648320915322a447a849f0b0a4182664c8fd03dd309628c90cc8f6b1e4c17387b520d9307601f82e7186530660588197182739c402348d583de235425584a9115923f63f184ab0f85218e0f78043008200fc3ee87cb0bda17ac6ce862d11c611d460c84ab182623f40fe8863183930662e488c3117e413425488ad0922239c2c588b910463f1a609c043008212ac22d845511fa07f468a4b1b85ca0c52473c099003a3e1c31083410261238e41c84ab10a5237e7f685f691b7010401f85cf0b8e0c22441caf90a322c7a431c453183107be46d81e70afe07bc471855d2232239a40fc33b1f0507be0f78043007e007c3e5855f11b607c42ac81e7182641ac67141ef83de027404d859e83df220c0f788e3103e237c2a988db11ce207c46f85df0b1e1d2c802834510c641540f38fc690c7010401f830f06051d2e27d857f0f2e1e643cd87490e9618fc870481f808601042af854083df220c0f788df11ce17647d687731b561dd4360858f200a0d14421881f1cee079c46d481f903e218c19c88b39a7e08e451d48438aba0abc2c18e3083df157404e809b0132022c0218041003e236c2bf88e71cfe175c3b98dab0d9213f42a388b3098e17bc4218b1b1c623094311835510c634fc15f81ef103e07946644c2591ce010402188db0aba175c73f87731b561b2427e88b30a8e17bc58d87750d82026c045803f007a384461288631a7e0afc8cd8cff19ed34fe2c58f8a99ff15fc1088ff2984b210c04d8099008600f418c82cd06ea0ba4175845b1656084473b4b1b9086239c04d8099008600f4157881f0b1615d411c837510c60b341aa82e91c220bac10a845b1655220e04d808b11060b041598b1b11ce010402185410abe238c2a48e7f0ee636ac61284fd108617bc2a34b1b91060acc045809b0582237c2a98cff03f634fc47185d91f5a1dec3b9863f1b56239c021803f007a411c2c790051a8a30ac58d85b302e6116c20691809a7f0acc021803f0f96239c2c78d4520d630aa67fc8df11060acc045809b0582010467f858f11cd3096172888301360264021803f1166239c1b9834d218234fc22d8c249f8f177c7e3435d82de0d727bdc62f21613dbe19d90929ed302ac7b74f67893e3dea508c60f1421394601b8e509d0705a47b441578186055a58cc03716311dbe741852d0ede00540028f66856f0ae415b80a4a3cb126c31b51e388e213ca8f0c2951ff9477e254875aa1af01b486b51dd80ae016c24a517780ae0154044809322ed476e2e485cb01e1476605e8070a1a7025486951d78cfe191a29cc5390ba547561a081ab02c1474e1a58922a3a3062c1b85127a25a449a7c6c5ef1b4a3e32893d127004d473e04790d4a39b05e46d751cb804e049c89951c989561e528e3c2c923713e9624c8fa4942318443098a10a38b188c66651c382fa3c2c0db51c180ae016419a51bf869636528dec05b004d131626290952377062c19851b986960c828dbcf55092546d60448095057545b6094916ca3670a3c14a85749ebb00940f64a6381aa040a528c3091eba0c12525ca51149612ac53151b1964634dc10a8d08a35f0a7410341218242056c0bd80f09587116c56151ad86960df28d5cd55235335cc3118d76a24f03e40939126a34f17bc7c6d19d0ba5383e0f18e0e961b2c345738f8d195946960f18222a347078c73b51a18612467e07585d2a33b0b548ce51918082026c8b84b0da3222c328cec2d7004d33de67b845b1829466e588845b15692d265a48d4f042a347a8ccc29f040d36b62eb8daca32f061c1b851959a1634e48c9c2151649464610d820f15f1235647388d5094e230a8c7cb271a760854686518d9b4a009c07c844ea317174418251898b023e224eac34b069a27528c3c3471281257e4af896b095a25828c2c9732307129c4b44b0d99ea3e345865181816a196e01d865aa2ff0624181517b8bda45ea8bec0e301ca174a4f7c5d713dd45ee16b8304a2f305f41b8516ba2d633d410c8b0ca2ef06dc0ac4bf197e239fa822c2b3208945d618e8c64a2e70d2c8025171807e02641b88302a2df01b40ae516d888e12422a2c5450ec53ece2c08fb2a22317dc73f9110a2d7085c1108af891431604450476785661d9a1b1c6ab0d210d861b08362a2d3162c420516788460f7282cd05905b92aa60f58aa8a2cb04ac24a51639a6e35ac2d48d76a2c325c424d895aa2bf023c0468372a2bb0a4c1b9515b869a0dea8a3d1470f0945468a8825893df17842f189eea2b341043134e278bd618ac23b8e269c5f1784717505fa0be14123c9c5d70f251ed63da87728a131d1470282dd0b8214227bbc4651eed455e32c8432a10709ec8415155810e1cdc25a4a3d945e12b451e5153822a056a4afc4a90956257a86fc1eb21be095a8a8c6bd0e9d095615882548ed71dac2da514fa29e0dea138c04304e1453e31f86e69eef176c7bb514d81d6)) (q (ReplayFast.packedGroup 6 0x2b321adc62f031a13cc265835b070a43ac564435b86ee1a641ad8fc11bee2aba1adc31922620d6c04c818522651a665658ab901ce03ea1adc0cf08323b240b4819d0d2a1a6434b871f0dba0d6c13c82891db600fc559435b80761294043835b080e103c3078aa71d4a11ba553cad1157a116459d40fd864211242268139117e0ddc26590eb01f923f622b846881fb059c07e813d01562a9c0ce86950c921c7c5e6846908ae0ed45664365864218bc0c68449089a13cc09e8139015622fc1bb84cb1f0e3f0431083b506ca2a9c5ff904f0d2a192438f8bcd08d2115c5664365827237da085c18906ee1a5c0ce81690216319c0c4836511fa3d125ffc377027a04e40558aaf179a192c34b819d02d22fe41c08bed9bee2fea5e8c3a1080e0eaa5e6c029008d2a9e0558ad117fe00a40b38c13033911267d8818d015622fc0a0813d0272017431783770996112422284f31b522a9c01480470c961a5c827819d179a058c0864321831a18bc47a42cd859a0c825a4c189022123f604b8eb3099123d623884f691db01440278b8091c703540b38141005e39cc0ce48d582ce3a4c08048bf831a18bc45f48c3879a13da3f5c2e10fd5230668182e71aa122fe1e683d109ed22e61a188ad8b16438a454c62b09ed224605c8f12911b074414b820490f7082c04f811090e7031c746486b818a06da432c41d0765218680282b32085216e4a28193121520d64a7897b0326245240dc2951d82371a407c4110b31203614f820a8b7336dc2dc905e8fe7107c1f54733896a046c33f87328f97163c7e587b50e920d143b1880c8f8f284c1aa89f68eaf1d5c3cd47b5a00a399c7fa47a38946433a26dc73f0f2e3e8426d47a18a3214446b1479382fa391a38cce2b041117e601580d7027602c42cbc11b23ae011a28ac17508aa298a270c0c9007a062c75b447d880e0e841d4445f81ae059408d41d9848207642b9445d89a205ac862445981ce430a1c5c02b1d850e0e1c583830c410fd60ba8f088387030c037419583ce40b2019c19509c20fd42fc87c30066118c0f7906d0ee636ac3ba86c10be602640218041007e007418b831510ca11f425586291b5a0d142c6830d0b9e151c4358e7703ce23b20cac19509c20fd42fc87c30066118c0f7906d0eea1b042f9809d0132131c020801d062e0c54432847d08c641b43b987191b56176c0218041007e183c25586291b5a0d142c6828d0b2e0c3416281c30a32362c67b8c3f08ba0f540b984411b0e02d43d08e50832b13841fa85f90f86065401941c38086010401f8d17183e145422c85c4832b17e417285f3062900ce23181ef20da1dcc6d5809d0132131c22f8463006607bc04e8099098e010400e819510a6219443986131151065683687731b56010c020803f095618a46d68d611a160d142c68c250606213c27e8546806707bc83687730bb6027404c84c70086010401f80330f6a1f1c47187a310a620d45488dad0f2630cc6b08d0b032a0a34207835108b230940e18ee68f8f07bc83687731b56117e3f180410956117c31447b58136010401f917105a60c221fac3f5013a026426381ef0086010401f87e30c1e1f1c2eb87cb1f3a1dcc6d587b5095618a46c48d1d188a2f443f9828908b2309406a81730202070c78747f98c7207fa3dac7c70fc61f2c1fa809d0132131c3da8043008200fc6c48d1d188a2fb46d68793184a103c1d680d502e61bd429681028f97203c3e3c7e307ea1f2c3e388c08f9707bc25590808f8f1f2c3dace1f11a90fd61fa87e289bb160440d43f587ea1f0a22fcc1d1a150fd61fa88d5013a02642639081003a3c1400e80fb0bc207bc23280411a3a00fc62280431b1211643da905109ba02c40b387c708ca17843c9828908bd13762f081ef08ca010468e803f188a010c6c484590f6a03cc04c808b194a06dc0a6837718fa05b406c84dd02361a143c986dd20720a241ac44dd88ca178424c84dc87eb027404c84c707ea1fe43e581ef0fba1784232844301e6007407d8fa320951fe63e5844301e6230442d87f9101e0b2481d485b803a3c121fac09d0132131c0f780f3003a3c1422184ab091e0f7c3fc82c905be1b1438383f5112113860f784e1104723f43e544e189c21f74407c82303dd138627085f9999242022f8cd5f0a263422270c5f109c221840f7887b09562232270c86111aa21842e484a50922045445681ef032607bc25285d50bf21dd436986c110b612ac270880e90b7172442d8ce30ff1216e2e488c306961fe63fc8fa310b522b62ea85f90efe1bac8344863893e1c32270c5c91f4611f64398e7703ce23d222fc5f90efa1d0c3b987190eea1c9c24c843d1eee11f426d845f009e0ffc72d41958efe1bac3be8743032a138405d837e90c31f8c2f887bd0f260d3443087b29073356428c8d5090630cf419845f18fc620c42f88cc903de218c3e185cb0f8e20e4430c5ef21961f5a41cc7b30f263ddc1a28355022a21843db483190c607bc2328463112217c445684991186183c45c88bf0bde20e4163907501e616046ee45f183de218c2f8882388ca1f0a2f8c5f10fc51fce020803f1a3a0b9c62245f190c617cc3f985f1199217542fc8dad0f261dd42c686c10da6208c1a28b489047208c1aa87b69047208c4184b49813a026426385c9091e172c0218041003a0ce41978fa301f6) (ReplayFast.packedGroup 6 0x3fc200dc05f012a02243f7801b04960aee16090368497092c00d8089012a0aec10f8221006a016c02a804b00b2008c02b81ed073e32f46618c5119822e5c65c820705ea0bc420383a1015214346058cbf075605b4142863a8f57316c5e94607971a311c09f8bd88497006c188824a873f02540448023057607b4414424b8a92092c40086068497025c04a805b00b2186c62c401b8a921a0c125801b0126025c04480950a921a0c3d5805900ae234c84b85cf073e1ec2414c2190442087c65547f7880e1fda23fc43d08fd209e02c805705a637ba3edc13f171d150e2a187db1532091454f47db848e0924572439f8b96428a02fc05f05f30224398405f80be0be404a80930a921f6c1cf88fb11fe21b4341837111160d2c04a8023040e07c457d821315d10e7e3ed805f05f20e7c2a485130a9e0254049802311e623e4434868306e222241a5820715f51f6e02f82f9073e025402c802300ae0b4c6f781f30fb6144c2a7882703c6081c57047db8046016402b82d31bde07cc4268095011223bc41481eb040e0aec81e8ae080bf0be41cf805f0a261f6a43bc3550c85017e04a80970b3e0254011820d00b62bfc20380551536015c563805915ea00ec0498b070a1e15dc2bd858b0b9e20a4451909710ee018c02f866115f521de02b8ac70126008406c811315651ec604b809500b601645ee42f9812a024c02c80570f620be42e585ef212d0be62a488d90a923c643d8809500460be46758097012a016c02c85491e4e186c30387ee8f7704f40cc47b18fde15243dd85eb0f623c623ddc05700b2442c2a48683158a21dc3dd802303e2016402b834b153a222243bc02303e2016402b88f910ee2a760f38a9c958b008c0f88ae9012a022410e82c1161d2a76562831d15c5234e02c805710e30ce419947818f023b4445e4543953a2b8c1268b08873f152466e88d3163e0e7c2a191dd012e024c2644543812a024c02c80570b9217342e8854319ca015c566805916162cac19b887099d70254049805900ae33961789096873f015c566805b073d21c618e887096ff186c40a48d380aa0254044805900461524469868303e22bac5bf82c104d92dfe8da821d1621234e04a8023040a2dfa1cfc493073e234a66ec0950046081c5bfcafd042607c457546178c2e156e2ad8b7e999708e419d8f6f04ea0b7e060806e85970d2c8ac91ac81eb0b2c07a82de999310847814cb592f210bc4ad4ca58916375263ec5850b71319e2ee8e2321f131160f381e3138d30962e082dc983f1bbc38e4c1d825643da60cced508f92e462c38b90980306ac2794bff847221325fdc4cb08712fe62bf84fb20552fde0f5897e97db257c8c2897a97b7162c27e85748d4f1a9c8d24bd58c2636fa5e5c3050612061c8d0810c972307ac2dc4b83846a37ba17cc2f904092dfe0f385b8968f109c8f04b3b884e107c7b54b05830a46ea578cb3b160a2bc259dcb3b042a08446654b3b996a086c67e4b37966e33942028cdc966f10042078cea966b134c0cd4b33806a02cc13d8086965f187c0ae4ad18046007c19e9136959707240f84aa98bae161c5544ac9828200bc05580650b1241da560c0d502ce3c024dac1e71369242e2b088bf1a9d242656089091215039607080e509211d862a5858f0bbe1d82560c14112152af60a0813b16fd281e2e4918a93c328b4503835513c11b866d083470dc12ae655c8cd71a76083c6864ab9957208741098cf4957332f410b8cac95572d5c5ea813d17b5242e5c8813b1705242609f8c4c917f157445f48df91be16d247ac1e703c626ba45fc5590aa629da3d5c7ab01491f4610a8ba08f4b00b4023446f8416081c17b8e2a86b700a4032419f81b2040a07ec7a506ee132c07e80ab033e1a543248aab031a18bc1ad844d09ee22fc02e804d07960ed45e684cb06ee067c34a871f1212063472f86910c5e13cc48588f5030a226c2658909031a18bc27b8ab90fa61f446d88279157a15742374abd957a2ccc59d8167080e1bea55cc5570a9611bc5998bd11675242e2ac890e92132b045a388fd166d1e96317818d06b6113427984f7098603f402e848b11ea242c48a85e1121212f402d8377099602ac0cf86950c921a4455584a5117e1e92541d17d01f51e963d287a7085602ac02683cb1b622f3448782790b0a15643b0859315062b02557cddb03e12ab606c811a8477167411d8574955706341ad862f089a3abc2794aa78d5a029247ac34102b9238e80c82408cdb107c224c48b07d50e7e59a847b165d0d6e05588bf01fa01748ea844909960ddc47188f5031a18bc0cf86950cda3c5c23884f709e60d6c1cf8aae91eb132c1bb80ab01fa067c34a8649179911260c6862f11ea18bc45f80fd00ba47540c684490052478c1bb8aa5031a18bc271839f06b62f2c0b28c18954b059c60c4449831a478c271839f08920ed45554699874211ec1f34449955a2a9422b890a873f138c0c4844f088a04321b2c47902650d6e2798da9089d0c8613f8e42821705a45fd40fd86ca187c190862f031a112409e88bf01fa042c1ce839f1c7e0d6c5578bf707960884600435b889204e4875410b899602ac45f8449089a03f419083650c3e15f4317818d09e610640a2813d0272013406783b506b62f3432590eb06ee1a5c0ce816902160e145f6410b82162fe21adc35b21d6)))) (q (q (ReplayFast.packedGroup 6 0xf2c5b54ecd877e2d82761c21516ad3ade0828ea584322d5a751c56f16b13a4e1738b5e9ce715bc5b14e71816e02cc723cb531b9e2a4a672c163030e060c0c58b4f1fba41f45b4453595f62d7a17bc67b0df20eb2082c08d0e620412084c40f16d904160b1809f1526041480a901d04162d547238b5905ca086c5e98b6d00a20a1c5ad8b4f16ba39cc1788f4b0a6a2d945a98ce5016a05e47ee8e50820b0bdc5b58a93006a058c046809f0a5614bc5b68b61081e04145a78187030205ec5af8b5116a60a3402780b10cba39940848205111a06ec5ac822904860abc15f8b5a8213026404982030212009a082c2f716d614ac5b6852f16c2103c749810516d2062c0bf8e709d272a4c046809f040a07245aa821b16b60b04739ca9316ba086c5ad8393070a39c629a8b52820b2d8422d850d02c60b940824de58cf6372637c8e6685ef2a4c046809f043e08845aa8b5d16b642bc17a82f1169e0bdc6e48b52820b399c6f281049c8f2d5410f821b16d6391c5ad4e6788b60eb229ac2f716d62a4c0588b5f02c6027c01a853505ca42bc446820b16aa2d64297852b16c22db42078bd90c921e9229ac2f716d62a4c0588b5f01422b2c5aa821b16b6391c5b6853516c214bc1d94e47811a027c2958f390582407419f8f208a6b058c146840f0a6a116c5b4818516a23f746d3c04f1ca114d658c8e5700a200445ac83af0a1a407217bca9301622d7c04f8099012614d45b68ceb043e2d545ae81c9215e406c73382f705de0b94286853316c2174c7238b69030a2d44726867b0a5a1be43258027008e111c004876907562d942038fde99d72a4c1108b5a8a6b369c54980b119d62d440c28b6916be027c04c8093043e2d545ae81c9215e391c80d82f705de2d8429a85d301de009a733c09f0a764052723c0b102c6023404f845b081a196c13f828516b62d6471fc25b057d33ae6758a931cce2d842078e3f1c8d399e5498e671c7f072471f4e6799d62a4c7238405076a2d92723c0d9009e058c04f865e99d72a4c143828d05022d645af8b5b19d638fa67fc2e5040933ae3a083691ff103fe0e88b5900a207245aa8b4f19d60a7422d8b69031606ec2868cff1c8e2d8c07f8e4996ca033c10d8b5a9c8f080c0e881d3053a062c356848b212d33fe5aa8b4f08b62da40dd8023003e029420c841f16ca2d8c07f86338e622a4a07fc3a1007600b475f878b0de203fc3194ceb83a22d640e48b550046007c1438b6d19d62f945b4845b14fe2d82675c28716da09ec5ad8cff19d5390e0c381129c7f087c5aa4e2384fe0a345ad8b6d019e106c7644def8522406c1058bd316a936de0658ede9b5b2db46d3c5a716b536866fc8b5a9b3b14346c48b65052e2d64028829116b60a7c5b6803704f2405c37d87390d2216646cac0a3013e188c5b484c7099613a45a98d8d86f206726c4c29116b60a7c5874d8782e600dc173800f1cc639bc34f801303fd003e006800f1b19356613c829105262d5c5af81c105ce353e0ff8677116d31461bc86fb0d22198c36e82e505ea392477c8b4f06322d44728824901a6314268bc16702d234565a782fd16bd33fe2958b6b01220234047808919fe2a4c0648cab16122d9267fc52b043e2daa67ec0e9233d33de2d28b6a99d7033c5b28ce519ee33ac5b04cf781962d4c0638a9302ce014401a80cf16ca029c3b7845b0f4a2da432286490df62f641438b5f1e3a2db2675c091076533961ff840119bb2d8c4328b6099af0e1485f4cc3831615bc7864baf81922d940638b5b078e2eba65fc3c116c932e6286859e995700f406380a4991f096c15e4c5b8632314609c813097bb05a413f86fa97b301441428e6297af09f41418b5b1d9a2d6257bc41b15ed2f4e1088b5d05ea2d5a5d7c5ad16d52e6e073810c972f167c5b64b8f95162d425c6c08f0122167a573c17502e22b9c5a74b7f8b522d6a5b9c21b15252dbe0e881c906763c82595c38516b92c9e0898b4e89c310342708b68961f16a45b64b0b8b522d92584c5ad16b52bfe17a8b5c95f70bc45ae4af789c6131a57ac217042a2dac54985a915e70f645b244e1880e10045b18b6500b61382578d01d16b12ba610d8b5495cf3f545a84ae382c60442293c2651d751486293852095c336543728fee959b13642678c849433134c64749e18b0e16144e1490992122f5a1a3c9e114320d1c4ff4ac793fa28ac1a38a16958b2b144ef835514092b161a6834b13ad27664f0834d0696276254fc88b230e253a445c88b12652a766d389fc849302c40cb4245953a09241228b72953b2dbc1238c0a94ff109429d83b29443059c22b8104941b0354728480180a220024f8c0a91d452496838871091ff0b943c148fb884a0eca47cd01d203609d2479c6f3163223be00a83a891b3236466b8d0d04222c9a46cc8d90432084c57348d9995a087c57c47d18fa2236454f82171535236610c822117351f465d787d11545228e8b5918e9117474c492488994fe40cc56f486d842608645794829905231fc10c8ad49053087c1098ad6902b03b409847ef95e2205441487ef15e220544148ae490d328344f8834714412056578821d043e084c57b47ef842e2b8212bc58904ad1ec61a58bd4803715743f7801b012e1ec41d94801850a39423d8cb7f1c5118ee19c91c0873f162c40a424b8b96173c29e405f8b06) (q (ReplayFast.packedGroup 6 0x203e03d8b4f00f2034c00e8021020a029465580a701962a4c5a981670202394429680030c96011a3acced516da14ec103469985221a160128cfe8c671a7c77d88a68a6b0b9410442f38d0a1b7435981c105ce08a41568ef880f701ec1798b6d053e2d5c047829516b6148e10a863285e70bcc03d80e716a2013c07580e900f214d45ad829116ae1a643ac8df9152608645b5880f0a462d82407cb570072103c32e80b117a62d4a3acc07b0a6a2d6c1488b5701ce2d441498b5f051e2d6418e80e9066e1d645b0851912791d6603d873981460eca34cc0e716a201ec29a8b5b05262d7c1478b59063a0a445ab81c100f21ce229acaf516ae2d7417a8534872f169c2d48af316d50bce03d80a301ce2d4400e802102ca05bc5a98b5f1b9e400c14e8a931d862d6a03dc021003a04141cb80a500f62d7c45e8b570d322db457a8b5b16ba0bcc1c2915e8d33008445e8b57072e1cdc5b580eb01d214842cf43978d3201ec5af88bd16ae058c0de8b6516da2bd45ad839716b91a6603d8b5f0d322d741798ae28d330ff4048807b16be22f45ab803901ce2d4402780790cca1c042058b6d15ea2d6c59582c088170ff4212842708422d845b4869916c501ee45e8b570072039c5a8804f00f205bc03d81bd08160ff42128427084219945b08b6916c61c0434c440b80f622f45ab80eb01d2008420585210e6e2daa39cce65045d1cde082821704322d6c6558a928817167c03d41bd803a008408280a702c6029420d8b6480f7039c5a8816f117a2d5c03c80d3003a00840828b6d037a029c0b180a516ca105c20c8b6116d21464311807b0eb2203a03dc16316ca10645b4841516c611ec03d8e4f0e6e046c25b8139099606446f48b52837b2db453f80e716a2013c03c816f117a2d5c01c840b0cc61ce40de8b6915fe330e28c85111b422d8257fc62300f2203a0dec40b1e362d845a488bd16ae146401c80e716a2013c03c816f0cc618e417288a703fe2d640de8af516aa426c5ad440b881e102c66e4a7f820a29fc2f7811094ff03ac07484fd0ba522f657f88bc8a6b0414088407984f2009403c85350409166e5b280cf019233aa29aca7f16da14d45b08079010a034c08282e505ae330c286859b0a7203ac2238b4f09922da46f283f4998701e413c8bd7804a081a53fc07904f20094102828d19862d7a29ac07917ae14d403c828d14fe2db2661cafb00f12f5e03c8279117b00941024687917a2d8a29cc5330a710ae62648b6880f32d5c1418b5905122d7c15c832b00f20a2c5b681050d0e2da43c9ccc3088e1322343cb5705062d641458b6d0ade2d8c1448b5f05720cac5a8831904fa2d6c082802104f201e46558a93003a400c5a9808501a611ec45e86810d0e192438083e7060300245ed42b996ae09f45ad8105004209e403c828916be0074052828316b2009470182b91f3501e600e8b5717ae2d941418b5904fa2d6c1448b5f05162db403c827901a604142138b691e120dd43c9837105ca0b5c5a98377070a15b426991a1060223545a74f0985162db42108b63084a2d841d0842716d20a0c5ac828916be0214069831906562d4423d88bd0d0e1c041f34bd785162db4082841b17ad3c160bb8ae305e62d7a780c8fb16da0ee467b4edf8ac222fc5b54d4f8516116c28c8d4e9dab1014207840b16ca2d845b1805b0ee12bc60b9803702c63b7c77386450c921bbc3388101001a005476a8b6d14fe2d84200876917b214345784ee782c6011a76fc173006e058c0018009000a00b40808b550cf6395480d86f90a1a1da45b0853b16da3b56202828d1cc53ade01c8b5900a2191437d8b8f96be05cc5a7816f171d399e082810c8a5314a44324def95ea2d6a5edc0b1008d2f4e2c68b5d1b963ffc1478bda91ff23fc0bb816b16be2d4c5958f3491ff058c207803b050e014404386650a5a1be45e988ff0a322d5c85482e51bde2d3c22d88ef07e923fe0288287081e2f4c01d81630cc618e433286f9020a399c5a78def16ae23fc0884bd38076058c33286f9020a14347338b4f021a04445e98df116a93a4e143822a9b8f14346e38b57052242a41608561061e2d726e3c50d0a322db42138dc69c8f2d6c5b585a716d92c6658c83a89b4f18e44534b97972e2a4a6d0c3b916d533961dc8b6082c702d405c8e46820b058c5b0810507762a4a492c925086504160b18b61020a2d5c5cbc3b904322daa0b1c10516ae33945a7818916d2369c549816308a62d9c10c83cf16d5061e02380090755058e0828b5719ca2d3c0c38b5f0512058c0c08b51009e36845b2817b16a602e401c84011cc6397c050809f172d369e6d08b65080233945a7818116a2013c0b1810516ae00e40bd8b530172061c5af82891cc6397c0c48b690142027c1e88b6708a62e5e1d6900b0a1a2e5a672cda116ca10040828b5702c63a4c5a980b919ca116c5b4818b030a2d7c5a88fdd05120b9c6d34ce59b422d947498b53080202e43b78a9319ca0f445b343db87b62daa749cda116ca10040828b571b9e05e40bf817d15262d445b48b5f016a116c3c34ce59b422d94200810516ae115c6728b531b9e05e40be8a9316a22d7c05a878699cb115c6d08b6509b2339433d872308d1368675b8a931daa3682672c10516ae28846728e929dab3b545b58105042e2d5a76aceb707b22a4a75bceb71da3) (ReplayFast.packedGroup 6 0x2d3c0ba845b00f2034c08c800f1cdd0e5e15c8b5b07862d840de8b6d0a320d7408282e5172e2d721aec3c316c201ec5a780d3051e0a4c5ac8b5f05ce19dc1fa42f39b0e2d7c5ae83851d1d06f608f82b916b60a540de807b169e05d41e18b6108b601e406986f2857301ec5a7817507862d8422d807901a639c457a8b6d0de6047e02880531ce62d62078c3c316c201ec5a7803700f2013c0b6835d16b6102c738850d01e22da42068dc90cc903c61798b5f06ba2d6c15c80f116ae0f0c5b084e105e62d7c010835d16b60ae400e81051ce21494052807b169e05b4027803700f2034c32e867f0a660b941ba8319072e047a299c04f01e22d5c03d8b4f02da0d745ad8e7107862d8403c80d31cde115c10a821716ce0f6e1ed8a9285e70d745ad80f116ae01ec5a782e705e50d761ae8b6d01e22d5c03d8b4f02da013c1e18b6100f2034c00e8021020a0a540de8525014a033c5b2840116ba2b0c7288b6905ca0b9c66b8b5e8a4b0d745b6807b169e05b402783c316c200dc03c83fd0842109c3328b6316d21be4292440b86ba2db403d8b4f02da013c1e18b61006e01e45ad8e710a66199437c840b0842109c5b18b690a4b0e8422d83a888172d6c03d8b4f01e22d5c20582e716be0b9415c8115003a0084082852500f62d3c082811506ba2db45ad82b908160b940788b5705ce2d7c5ae853516d239c40b68079009e00dc299865d0cfe034c08283750ade0c6434345358042007485f8375070244b43c983348a6701ec5a780f116ae102c1738b5f05ca2d6c15c835d16da04541e18b61003a0084082840716c615bc292c375225a425a205cb5b057203c45ab83c316c20bcc5af840b09c31384579440b96b60bcc5af8e7106ba2db403d8b4f02da013c1e18b6100f2034c737845b1e3a2da2179c2b91ce20d745b680f116ae01ec5a7816d009e0f0c5b0803700f20074010810505e619743c3853d0dfa116c5ac8b69081602942b78b6307420f9c1cbc4790d590bce1e18b61003a008408283fd080202945b280c915e50ae6738835d16da03c45ab807b169e05b41e18b6101a6041405182a105362d7c5ac82e7063a0bcc29e811f081a11e415c435d81e22d5c03d8b4f06ba14cc5ad8e71072e149454982e714fe2d7a299c35d01460f0c5b080f116ae146403d8b4f02da034c082828f05262d645af81c11ab20c741738d4f08ae1e0c2928b6916ce1a740b1867f16ca421c08f435d87862d840788b570a3201ec5a780d3003a0084082835d0a66029c0b18e71023202945b28b5b05ce106420a8b5f16ba2da45b183851dfa1e02299c0f116ae37bc03d8b4f01e22d5c2928b5d05ce2d7c1ae8105172d14961e18b61081e01ec5a7816d00f2013c01b86650df2198c31c80f116ae14640ff435d87862d8420780f116ae146403d8b4f02da013c01b807905ca04641acc6630cca18e437c81ff83fe005c1d5411987862d8403d8b4f01a600740108105014e058c0528b65083210545b48f7116c503c6012811901e239c48478b5a81e3045408c80f1004a0d6414b829d05222d645af8b5b0a6a14f21acc11917ad03c61e18b6100f600740108025020a0ff4207840d16da2da414f820d014a0b5c07884470d5904660128119053a092e57d8204823301ec08a91db004a092c5b5811902c639c45b28b5b1d0e0a441ec8f4b05ae0c1c549839301622d4a08cc24b16d6149400e8021004a04645ad8f8d1d0d046603d8b4f16be092c5b5852b16da1494299803707862d84207816d00f2013c33186dd0df61a440698e6f06ba115c5b3845b16d2009429e8b5902320c64120858b167604142d484c709c62d9208cc3c316c201ec5a7804f02da034c03c8e6f08ae2d9c22d8b69006e198c36e865d0cfe3a0c1ac811916a60ddc09c8eec8a7b0f0c5b0807b169e013c0b680d300f239bc22b8b6708b62da401b86630dba197433f8f2f063a3be409c8e8306ee3bb45a9435d82da0a5c1488d8916b22d6c5b28d9506b914ce1e18b6116da103c03d8b4f02da013c01b807901a60094172869916b639c4102888d0cba028c5ac867f063a047c23c8fea849704541e18b6100f6007401081050a92092c14f853307fa10042cd80a48a6701ec1e181150a92092c14f81bd0a662d3c0b6804f16c200dc03c80d3003a00840128105010e14b434283f516d2109c2648447234e0812125d1db049614f42e680f08c67105c5b243c380f62d3c1e1863316ae2d741738b5f101e2a4c172810514fe2bfc5ad8b97870a0dca57fc80f15e708545494a7f852622f610a8b5a8c6718cc1e182e5004a14ec2978e871c8d203e1e182e500f62d3c01288bd101e2d7a45ec633003a008408283b1078e2ebc5b580a505420a4c6d6480f85ce2d5c1028d89197d1d6603d8b4f003a008408287588c6718cc1d947599e52033c5af8ec905ce2d5a319c07b169e01e406983fd0846107420b8b6916c62d940ba805302c61bcc03d8b4f08462da422a83b716cd0f0e03d8b4f00f2034c31983fd0846107420b842516d22d8c5b28b6d02ea014c0b18e6f08aa2d9c1e18cf68c670eec549880f16ae18cc5ad82211b4118ce01281050c660a443ac480f87762e5a319c07b169e00dc03c80d3101e0a541488293051e2db45ab8b5f16b205cc02886331cc6058c5b283bf16d6144445386390cf23d8233bc677114d))) (q (q (ReplayFast.packedGroup 6 0xd647468b5686b3041c14b8a931d7e1bc473281c105061e2c33a8b6d171e3a4c1498eb0830f2d845b28401052e2a4c0b1807b006a003c082805b1d922d5c0c3828f16b20b0433a829316da2d7c5c78bd90d3e1e0c17282e7164d0a3e082902f1ca5061e03d810500b63b245ab8b61020e061c5b68295014a00fc5a78ea30517100414b8a9302c600d45ae838516be2e3c1738bd90d3e229a0c3c401052e2a4c0b18107006a0a2c1088b5516ba0e4c1c28b5316be05a41478b591d6e2f6472f818684532cac5af41ff911a1d0413a407b81460afc1fe80a3052e2a4c01a800f020a090c1ac861f0582097c1338b5916aa01440df821116ae2d746e5838516a605845af80b102d201ec14286631d0e1acc5b7822903fd0d6605182c1072a2d7212dc35916bd041e1c48b57020e19d46618b6c820f0e245ab824b16d6041c79c8b6d0a323392083c24b16d63394125838916ae3b445b2824316d60a5c54984011b8e0e5c5ac825b020d0e5e5b48163052e2a4c01a8051050607045958b5f02ee39d21c4c50d04962dac14890a907122d947a58edf07aa38721c4c50d04962dac80e8b59020a0e5c5b68291108e0e245b08297152623fc6e38b68872f0a4479c82c1067e162c47c43899e0218ca138c29504e1092e14b8a9304960104752424b80360a5c549800f0432087c125435d9c56081a1acc38916a50bce5ad8b55051f0a3c71f42b9857e090c749429787a62dac00d803d001e37e45ad8217043a092e5ab8b55041b072401341d18802059c22b81d1002223ca0ffc13116a107460b38457163106f65b6842116c6109c5b480530076058c1fe81c903a22d545ac827b037a198c3598fd6837b2b9c0ba81771a2901ee5ae81ff16b60a4414280511a2e02c41728041020a0bd40de8b4f16ca01ec72b88011fba015c7708771220101ee067810507fa01ec76441ff850a014468b80b1006a0414110821b16ba2dac5aa8c510392010400791bd07722d8c2038b6083f32d740dec2e505ea0bc45a78af116bd047e0b48d8c82330a7c2958846820f08445aa40f1801e399a03cc16b1b210076549801d00f22d6c0208b5716ba026c045821116aa0afc1338f3e803b01ec082801d052a3b6a03dc05b00362d8c5b584071d9901e60208ec2803b2d6c54983fd020a007426381051b61007614f8ec2801f0f0c5b080f116a2003c1fe840d080e2da42248b62801f07fc5b681bd16ae003c5b4801d004201e45a98dcf168e22f45494079820e07fc5b6811f001e2da408c81f900f62d3c03c80d302ce1bca0ffc00f16d2041c08c81f901e22d441e18b6100f62d3c00e81ff16b63b845b2820d16a61dbc6fc8a92841b041c0078b6903fe2d6c0fc807b169e06f45ab811900f20f0c5b0851905e507fe0de8af516ad041e0fc81bd16ae0f0c5b0807b169e01e408381ff16da14646c38b5f052637ba083c0a303f206f45ab800f16d20f0c5b0807b169e034c03b81631ce22d945ad8759052a0a3c0838b6d16b219e428c8da683ff07e40de8b5700f62d3c03c80d305420a6c5af8b5902e60b9c76b41f9837a2d5c0078b6907862d8403d8b4f020a115c5b381f902c639c408c8b6516b6028c2718759052a0a3c2608b6d16b214644539009041907e61e18b6100f62d3c22b8b67037a2d5c0078b69003a00840fc816702e62d4c5af8dcf09ca2a4c0ff821516b63ff41c488ea83ff028c77541f9837a2d5c1ac8b5f03f20a4c1508b5b15ea2db20fcc29700f62d3c0de8b5703fe2d74172835916be0f0c5b0845716ce03c45a8803700f2041432e8e6503f2092c5ad83851fa60dac5ac83191d36090c15e424b842a085c1ed41ff801e2da412582b916da047c2138cb903fd0d6603d8b4f037a2d5c03c80d305ce0ae45b6811f1ca107fe03d8b4f00f200dc731869f1cbe06f45ab83c303fe2d8215cc24b037a2d5c1e18b6100f62d3c01b80790a320d6414bc00f16d203c45a8801d004204140298b63083e122c553424b84962d6c04781bd0a462d5a125c1bd16ae0f0c5b0807b169e00dc03c8295051e2db45ac851900a238f445341bd801e2da40de829716b2014403c829116b639c403d8b4f006e0a745af81730cca1c0410680a3020a1322106c0f116a20f0c5b0847909161e245b141bd837a003c5b4811901e22d4407780ed00f62d3c03c80d3004a092c5498dcf16a6059c15c8b6d0a72047c10682e51ca10ae66fc8b7e849701ec5a7800f16d2046403c80d3004a0ae432f817316be009412542ff883e329215cc00f16d203c45a880530cda2d8a0dec00f16d204640788b5107862d8403d8b4f00f2034c00e8021004a04145b28f7308322d4c052816701922a4c0de845716ce138c260848b16c6014c32f41bd87862d8403c865a823300740108105014e058c052841916c9003e012800f16ae06f414e8cff001e2d5c0de829d00f62d3c0ba83c316c2116c0788b5101de03b403c80d3004a0fd433d86f9023239bc028805300222d645b183af0a1a08342b882ff0ba504660128118837b003c5ab802516be06f415c8e7116b60a4408cc1190a1a081a15ccb5f07862d84069807b169e06f40ba845b00f239bc08f8b6d0c4623120dec00f16ae1a645ad8e7105ca01ec5a78175004a08246ce8204801f01ec5a7800f05ce0e5c5af400f85722d6c1e18b61037a2db428c835d00f6) (ReplayFast.packedGroup 6 0x17e60b285f894eb062c57b41d181720742530c34122451d862bf87609493014459949dd82fe3d0a47fc34121ad23e610a8ca091db101c6f048d38c5e300245ec2611c31229e0678f3a89ff0154765423b89fe08ea445c0a9179921de20a8fb888bf04ec22f486d809a23b209bc181026d211e01e8e1a898b107c262480f867a472a400c5871efd1fde2c390de8f8b127c7cc47bb85aa44523c9c5730af210948564789817e42223c1c0ab0f75067e0b6819e86b7091c1ad4781806e05cc331477183063f823b7c5c921411d66239862b09dd1d5e07c90988e970a7410547418a0a0c92166c2cd022a3e4a39bc4ab10ed1bce1d983dc8dbf023426346b182fe1ac2175c58105d51b762c7874b208d1a7e2f0834b1d2e4104708469d88e6113a106c62f06823f341064117893a045c8a3469981e6454a343c58f06dd1a162c18d9a8cf7018c2518db304b10e2615783888cf30cf4095913a8cef15e42b986758536167a0fcc58f03f114160288e74848b14141228b708cbf032c0db465b85661b8c74b46398b1e40143ab851c8c6708fc0ed4629a06a3fd22dec1e7206a2fca2d7c4a51f25166e1598d3a8b331774742453d893e10bc7d9453b83ce377a29cc34b0c510b9e6568ccd05ce303229ac4010edd14ce0b381988a4b0b2482c45238a562032282c05d048a30241268c2089c3023c79b44c98c5e3e1a260c40d09a2114c1d48c1f08d10e2e06b838a889310247f2440b8142403a1fac0530fed06d6044809303690f6e2c58fc28267038409943d593aa27721e1c579075f10841f5439b949629d21cbc39707362b641088c888737086c1078ad6872f320456a821518fd0e262ac85830b1e427c8554359a2a21412179c58b04720cec13a42eb885e16ba15cc2b91a4233c41088b4c857321b4583821f196d0a5e2de8db882b70d0c0ad428f8afe156a145d14f0b61096e02d841f1ff5093e2c0857f1469092e52484ab14c109262e485d1060d08a68cc8574841b18bc1a0839a840b17b4545830683f315fc2a584fb0b5e1d9428141bd849e3bd416e4119867a04620b1c2eb08aa1d6a08ccfa322ca2c1489a41098316131a083c58b047215e2082c5cf0b8e0c1207fc40302ee1bea078c2a1200102164458a9f069a0d5449a407b86820e7200ec0b91e8d003e2cf84210af1003600682971526003c5ab827d05120a0c1088b5b16be2d645aa8b5d070a323a007c00d010a01ec0448297152604140078b5f04fe388c5ad8b6503f2058a007c00d010a03c2006c00d003a2d8403d8091011e02240078b5701fe10145b687371e222daa07fc07b052e2a4c5b280cf1179003e03d82971526003c5aa8e49003a2d84201840516d22db429d8f1a803b0a5c200840f081a2d945b6801d16d1003e0e4807b011e0a5c5498207001e2d6c1108b6b150214ac0848b60801f01ec0478105019e3b545b28b6d080214ec5b0400d801a003c5ab80f195f603c45a7807b014e023c14b8a93040a082c71b8b550436087c5ad8b6b019e032c2978b6516a62d8407f876e801f03c45a7807b014e02440478089052e2a4c01a82150e6e08445ad8b6b16aa033c0658b6516a6059c08386fb1cc6191472f800f0012001472881fd0ed23392007c07b014e0a5c0238a92801b03c45a7807b014e0a5c549803516be05cc0078b5b001a2d5c173821102322d52006c00f16b600345af8163852e2a4c3a08b55005a01ec0788b4f019e2d940b980a7006a22345ac8bd90c923b9a007c29715263b0c006807b011e42bc0078b54801b2d7c0b1800d16ad061e27282fe801f0a5c5b9400d801e003400182e501e22d3c0b9807b014e0a5c5498e41008d003e17280f1169e05cc03d80a7052e2a4c01a86fb1cc61a4472a818701e22d3c0b9807b014e0a5c5498035001e04145b28fe9019e2d4c5ad8e4d06f23a0c5a88c5b0491061e14b8a9300f6022c044800f030e2d6c1068ae8830f0a5c0fc8a9282c70b940788b4f16be05cc03d80a7052e2a4c01a8211042a2d545ad8119820e1bec7288645000a011a083c05121362d6203dc07b020e2d5c14b8af2820f01ec083829f16da2c2c03d829702322a4a083c07b052e2a4c0838b6502330884768410780f60a8c0838b0916d5041e03d81070a562c3a083c16316c201ec151810516fe081c0de884680f72d6c1258b6b00f604645b2810716ae058e2978f00820f04645b28b5b00f6010c082825b020e10141ff8b6d16c60a5402d80a4820f0a2c12d818716b20a0c028829715262d7408c8b6502c62d6c03d8043020e00d40828e630d3e229c172822916da0a5433a80a50f8a0e14469422996b6041c0c38b59050604645b28163052e2a4c01a828b00a2398c34f88a70cc61acc33286df038208a41498599045e0d545af428b96ba2d6c7968b8e84b7061c5ac81c105060a5c5498b5d02322d940b18b5b00f600d405183fd084610945b48b6d04523c140ba8b4e8453014433186b30571061e14b8a9304220bca08ccb5b04962dac1df807b84962dac1e5807b16c2041c0828b65030e2d8c08c8b5900b2394c7648b57051e00fc5a782971526096c3c582890451096e0b3817304b504665b08107052e2a4c5b2818716c63afc37b863906b204645ab8283114e0a2c3c582e515c62d3a08cc227030e01ec1258b6b020a424408c857a86b3061c5b18b6116ca)) (q (ReplayFast.packedGroup 6 0x3d4225ec4bd09e908a680e8228972f060c7624b8f894e29ca5c3c29108dd218e2c28862961712ac6ff424984920d7252fcb0b14bd07660ec857686d3110c2e9436786ce0da40524b7f898e061424a47578b9a1d5c2274b7d83e209ba5b9c18b01492dc62568e2496df109c14a80a48cf7162433d4b6d8b0643ea372ce770dca3a5a469c58116a922ce1d08b528b572a2c18645a189fa2b7a26dc4ab09b61c342d585a11f891d6e19d88b280e706ac31785d700e613dc1a2842b11360a8c46f42cd86aa36ac735875b094a0b3244ec4a91139226e31781ab00f508360d5889b041a234a039c07320a505260a4848281cb039407d4b6b80660c0a0d7c091014206ba15bc26902c1048e09182b68b7b387c22784450081057e27d85bc808301040af4b5f9dca09ba30bc6170a750d660318358800b00145af47ab800a1eaa595c00516552d3e0028b4e96cb001470d4493800a124a3c9c0050f251d5e00287568ee300143b8420d800a083212dc00504b52d760029098968f001472c4b1b800a46f2078c00501e12b7e00291a6958b001489b42b7800a0ada51dc005168d203e002880e91cf00148934361800a0d8246ac0052319214e002919c90770014896482d800a44ca3f1c00510751f760028e528faf00147fe47d3800a3f823e5c00520051f0e0028f748f8300145f247b7800a3ca2052c00501491ece0028da48f5b026c69f47a78ab22b12366c1e709f60b1c87f90dc8a8715fc7c4438f86762d721c0c2391476041a145c571066907b6002833d025644ca013c005004d05e604d85d2813b0b6c07d409b800a3d6204cc2b30515010e2328dfe808347340b0403f82f205340d7403399fa0432002c0331e4a001404c8041007e026c18787c31c4e40fc02181ed08ae027460341ed8132001404d830f0066389c81f885320b9010e7928043008232bc04ec1e70fa5026e4298005013218b430485eb013602742cf8e1d00821f8c3eb903f1f91042e2a587ca8117357c68485191aed01ce25288d2800b0014019403d83fa154c366401f8b1615d2002c0990c5e132c04d808b008200fc01e801f0f8200140858073057e07b43d687a7055e078c0d5807b18162b941cb834506be39143ae87b6848b0cfc7da410b8f821eca002c00500e7162c4208098800b026c0458041007a0afc77f8b0d008200f404d808b057e3bfc3ee813900e61f0404c862f099600fc00f86211f0e239c1c7838104820e5c08587ad01320ddc01f803d0a86091405888d5033a001460947dd8afa1f742ad87d29053433c4c047c1963611c43ee85dd1052157404c862f008200f427b842b0f82160446f82a30796228a414c041007a20a47928b0c9053026404d808b057e162c1c8482388ee38723dec21118291dbe700847320e907be4148c8715be0844646409996ca07bc04c8e010ede2d943e187bd0c06157c81787d7056620b43f140998ede2d9471387d70fa617b42fe809883df208c0f74b6988020ea25b3c47907d52d9618b876e8133026c04c83730a1a02742cf87bd0fc61ecc2a5858f069a36125b1c7490d8230945f94b558c22479246dcb55187501de03b8046905b027404d8043007e163c2cf8b668edf1dbc3ee87d30f821c943eb80330f8611c4020803f0fc620b43d990fd232123060b58198905b1ef404d809905ca0d341b9882c90a711c4019482d807e214c61684571aa91dbe020803f105a1dbc46d910d2321214e0218041007e2302427c5eb0c1120b604d808b05821ef404c8041007e0dcc4168b630abe026c04e859f01160b04429884f0b1e418c69e48538f7a026c04c837301160b041a68b64905b214c159882c96cf30ac6a284571a992d961598d2e9183230461b4b639b9a00ca581c21b16052d865aa8c388a0713ec2a58502834f069c8b74b5f8ba22d3c11f833496bb08e47d483330b9e0b4c0c58e171a7d238e2e9832d11c50a6e2b985790536238a58cccbd0c06331a3d5d17d0896386a3afc3ef0ebd181e3d58607028204ec5be48f3995213646cb401191e6004458c4b5b809a014c5c34b59809e396a243c4870fe50bde17b81028b3715742cd465986760cba034c3ff07de10cc32c806896af115c22a8d4296ab2d5422d84551afd2d566c084571b052d4e01d840f1cc12d462298c2e969f111c01346779a62115c611459d8b3a19da5a6c61109362fe259dc107084234fa36fc0910dbd2cce2c58501046e15d2085c10b02da059c0b98c4e8217042c0b2816f1809042e0858bee9657016485d4b27809e3972587c455033d0ca60c1832910292bce27d81e715e52c2e8838a7096130ce41974b07960e328c2678ca6960f134465347a19afa1e846864493812e0fa4249849517ca17342bd436d86da354a57fc2bd1a692bee028827b1cc50d662c382ad03ca0d6257bc45308aa30da57ac1e70ab21492579c54f0a0d2bc62ac853a95d338342404ae785664422571c42f0b692b661a58ad88c9f02bc3274ad986fa3a2c73f4ad78b0215fc5214ad5804203ea563c57f0b022822562c57f0a7516762ce8f6a8c9f0fbc1ff864e95870d2c30787850c8639ac2dd91b885d7163c1754aa7832646b2144c57f12ad0a16144828519e52a7e09d91ac95272b145634a0181d2390a4f7c3550eb517a64f785e9140129ae5258a6a8f0705943c14a818b06450253fc27d1fb1) (ReplayFast.packedGroup 6 0x3d44c04163851e296207ac23109460a3c3d185810c1e3df43c2899301ea0b1c1a689e081eb089c147858109463df4307870d0d961e5c37186190db618dc70289e702c603d435e8667109621245fc89af00c60ac45b6805f1f2209640b4818f069e06fc11781e90d5e399431a865d07c20e9c21685930962104a0b1ca9313ae0b1c0b149938c1e1c343cb86e3219e27b48ad85a71c1108c63d18993051e08c24c9c28f131a0b1c4ce85811352183c7be834d13c21e123d1c55d044e0a3c4c985810f4628aa2d7c7731b561dd4369899d1322471c5b88e25022a16bc4d049e19b561b240b149c78eea1dfc36086d30dd6279a4e1c60f148d270616989b3903e38847b74999841e37f24cbc2af186d146e82384530a350e1e317838714b918ce2808632932b267c4ca498b8932265a0d2c62f0349136e2f084da91ff160489247378bc21cda085c57f02150ade30f82b6829312740a447e78fce009a33dc16d16b1185e2bf8af4892702442494599894a2c1a072c0e51c3d156e157867a844f1574147855b00e6089c538910f15ae166450b8613153e29622ccc12317f1156e2ad857f0c2d156e4ab85d70c1e156c24f8cb88ab7089c4ba44bd88ca1c2a091c58b1ede0bcc47f805502460d8459d85cf0136049c7d44381820e2cec1f542cd8bae183c65c4297960a131a091c239070221c43ad84210245089e8b4807380e6152c2ad407393020a5c2ae8e7f0eea1b0435b85d70c1e0b3425e854b044e152c2388072844f078c8d18e85044e284a25ec297059a157473f87750d821adc2eb860f0a963a140f191a31842089e42682270d090b362ae89c10b322704238854b00e633aa14bc55d059a262c4cc89e103ce2e4414b84bd1bbd2666166898b1cfe1dd436089990c2f183c30b498b955239fc3ba86c1131633744e0498b9cfe1dd436085d70c1e16642c48c15188a43e44fb4599938e127c67242cd859a17cc6578abd03ce27845c88297131626cc2cc89c2995f0b34554c9fd195e2742166c5f3157a33c455482cc99e339fc3ba86c1123a26642ad4ceb8f462622672c54b219d337688e89e8859b0b3466e857d0991337611890ce933330344cc4cd79d6633362218ade8b570b4c2d5833080d302bc0344ccb898e04248bf46cf81461b3a661d0eb089d32fe1008b1494bb0f3c52e4cb98b023a1265bc23f11cd32ce1e583cf09dd2b8e2c08ae29647334c591821b1a6d32be0f18c66935740748a249998b0a161c4d542cd9cfe1dcc2eb860f059a152c74242cd93323084166882c8577022404a82ba9953174c0ed87b296232ebc7a54afda0ca2bf41078b10937b0acc4de4ca590ca3292129c2af04a5329647d8576994742a403d4b5387462d4a51bc581146d26f615789bc994316042bf8a1c8083010489d4c8fa2ce1bca627c2a1191d30be617833093c327846274c8fa1ce47442484c5b9606016401345d98bb6176452a4c5189f61472627ca430b1227420c1c32f03060cd24e7c5830afe273a535cf9717d929761e584f68ac7140404d856300b22c0a4eac7e7169e1242020c9d50081280e4c1858f130d2756038808d1b5d21a605190ec8ac7026c2b68563012a29721eac86907aa0d544ea8a0294d3183c89f4a678b0215fc5204a5f8c561822144c581051128ce2508a3294bb2c0c6f1859e94b7107c2bb4a4ba2861242523c613142d152e2c185810afe2702125ca4b0496152c5238a668497092c53484a714b5292e525854b14bd292e1258a728737292c1cd8a6b094e2972518c4a7146131266a48d1b041e33a2482c90518770d5448a47db8fb62a5261cc29d08dd1f6e30382110fb530de0f2867a985f2a2c181484f8c5a213a288cc2f0a22144c6b24c2f9a06143c6874b15801e15d2581c5750aee016c04d4aef96062c545778215198d2c0e67d8b03196530ae047809f03610036015802900192226058819c8fa3222407e87d0984b033421c499f893e126c251899e984328242518990932f127424d899696bb2d7456f4a9f8bb611947c249e7a38e2a7c73c49e593ca279a60fc05900aa40a260ac49f1d0916662518598981b079c87c49b7855e26da604c4d720d1301e10a8c90980b085469749cb8f6608d46f54121821e04440748120932b272c4ca4c01921e43bc4a5412d804204b20d3c33f034d17a62ed85e88c2b177c30a435b81520d6a14bc5b7052d2fbe05c8bee966b02e459a4535816214d25adc62f1c0d0e0619d838093bb03344ee4a01809e2d6a1e1c2fb1401058e2f08162861f0f0c2ba4205861e08121fac03b07e91cce0b887328dbb15fc86c46158ab21b7214bc615052d2f7605b8bdc803b05ac00e4bf98b16332a5f7c4011e452cd60b58b348d87184c3614ac5a2622b125f2d11722252af6238831504192aae52184a31351293e30d861d04dd28d60958fbe8587099416149d9821e38d4222844e822f10f42568116933326642518a34939712644cb482d93d2128c4c645dd8bb617744f64231921e128c4ab412d86762b144168231025a02921a3c9d9068d15362a689628fb72aac55e87db1891092e12584a9149d12f64e1849f139506960d284bc934b128c4d244f58d5a13d2533d10314cd26664d0849b133128d624e8a349427284c24f8a088c4f175c3134bd781d60c1a26dc4a109b52f4e3178dba9187373c4614baf811e))))) (q (q (q (ReplayFast.packedGroup 6 0x343c2988d09091a117409e8c5691c3030c68384030f2a1c4c32488e119ea030406385af173923861dc88f911b70eec57c484d8772228a3cac0c31a0e029c21983ef0f2920a60618d0700161e565ce84f1818213c467a45298186341c2d485ad1a1e14a4686400b8186341c6858403014e01340058c17006e05d437d86650e1e1cec21983ef1a0a371423c84b508aa0f161db8d088017024404780890016322c0628db715f20f1467a45ab964e2a2c62b44f18b5a138e1dc8d0c878b0ee447c40ff95f200a401a8cf5009a030c6838403014e023c1f780690866090c123870f161a33cc59380ff1fee315c1958d00801701340618d071a16100c0c684e30dda007400583c51a0a0fbc1f243c5806a2be40618865078a0f1c2788d0d1ba6157447044e3814e19141dd8bcd15f1103e5ef83bd8f463412061c0a7018603245ce8af90052011c0668c8b0b56103c68780c901862e740668c8b019e33d405383bd09c61e523d1c139027a315c07090848f2b191c328864915f200d4261856f19e62bec1ad8849027a122c62b46b193e2091c31dc56f19e5138e06480cf09c50ef606480cf1a0a0ef468184e3877e228a1dec3bd1a121914377840f1a1e032457c803501862e7402680cd1916033c67a840708fa2f445ee84530a1a340478e8d0a877b029c21580cf19ea030c5ce80cd1916032457c840f1a1e118c31d86b117be0ef427146b18c961a5c32386510c8a00d454481411ed241dc5648199032e0d6c24f82a719e615bc3ca80791a0918ee0b581691a1629d468044e39a06192c34b840f1a1e032457c8035019a322c0618b9d019e33d4053808d0c76101c4248d0509c629d484a8d0118ae0de47a4463b8c8a01345ee8d0114ea342c47785f58f1a305a2d7c88b15f1103e0678cf50502032457c803501862e74014804d019a322c05383b51a06103c5ed86450df616ae0b281670acf315c5458c1689eb1a4405984d9033b0acc0ce43a78f2e06341d34231868608c476944e782560e3c7ca44c98c1e265a25dc4711c3d0e6e0588f0686bf1ef4577433991b62d8215fc95d085e25ea15ccf4f2026139a11ec41916e508160288f32835b11e425f40ef81de2ffc03940ef8672213411f82d301de17d45ff820509ea06b42648395047a307425f839b117e15840fa890b1a3e083c677423d9336273c45f856103ea20a42d7853a835b0d7c0778339109a08fc16985f509ea16ac2e490f7047a18ec5ff82050c36159c2b48ab3057e06b43d1848f0d6244ac26341ad83ea15845598a03091e12ec05281ad073a32ac15c4a0382663ec215fc35f040a307415f87a383ea158445f87a3097e0e6c0f38cee89eb0d7c19c82d3185d0afe44d81ab057e033c27a40ef909a13f42f790f7047e0b4c31d85d301de009a15cca0305712ace75c90da9563160c8a44aab8c3244147424aa9855a078c78a45ab867216aa54fc55518cd2a1e0ee82268d4f154c15781fd0d4e44722d5c2d3135616aa519c1e71465017e02f8fd11b691a160f386850d7238143a28fef0b822fca540c2b31e2926e68af8f2a8b7b0acc2de45798abe15e22dec2af137115e654084430b9a172470088eb036611d4302861b0c3a16f41f58cb70af12a067138093011206da53dc3110bda0c5a006c00d008d29de255869e866f20ec19b4a6f8ba6376c0768b1a920b24144814a678076014c2038e6294bf15646004a5783ce078c4dc407b8c5a01ea523c61d0c360af474887dd04e929061db88d48083387c22784450081041e7d485cf020d28ce15986e48a3f153c27d851e9427404c75d826b09cd02b60568afa8453407465f822891df19c4377845b081a23bc83f49f39d0204424f3c9e71a95245e15782b3122d279e5ab8c2908a6309a3dec7bd13ce27cc1078afd08ae2aca4f9caeb08ae2ac24f3d0650436085483349e191d62e3486a859e93a725ec496834d129126766768d4b041e34723dec99d08ae302c3de8ab491b72bdc46d485b90b625824dbc2b3136d27060518ec09353336c59682111a21268632f809f1d1d267e44690a904d9267657e8cc0932b17b452f49938822103c6b049898836167a425cbf7123d198e2e486629093340c2068d0a86df15741b7428380720a0a3d1c7a314f520a65378a7714f6295c4e785e4850707041418504901f11d470e45f5a03a46bc19745a38c1e2a7c4f984650b4617d231cc5df0c711e8e3d18a6e8ffb2f5c2e947a3a1e2290452b8a6714ee10bc25591208f2721947cb47538bda199a365c611094e23fa34cc41d0f25199e31587fc860729447199015060e027c08642d58ba20b5416b844f11aa03ea124c5ed04920c0a102c2d306be081487b46638b9a17445e5463d8afe179231ac60f239118ce169881e8bcb17942c784ab14d110b64cf842c8b5f183c54381eb13a5146e5668ce68963110c525442d932a262c51940f1960615e421080f0846308dc11844138afe16d21f0c7530f2e146a1d3c6c10da607a2118d16d0fcd08be3d9817883db0d140f641e99cf21a6467141e1901e08fc56240f5851e255c14781e915561e8c14781e901ea1574251899d0bb617dc3bf86eb0ef618fc3ba86b7100a201c2c085af063227044c482b11b462a0474c863d07e210c4216859502d209647c8866303c21acc11741e9851e15742c08828831f0b6431940f5851e) (q (ReplayFast.packedGroup 6 0x33d40628af9015a1de2041c0e91d5101a60038d0b000a05c40ba817718ae305c68082fb1fa9002e0618d07000e342c2018005014e134c0b5800b1a020f0c60b8069096a1cec34d819880d3001c685845b08aa0f14681400b800e342c0b580c31a0e134c0188b9d014e06640038d0b02d6030c68384d3009a100c05386910d3606e438b84b70866188c1f78d0f1a0a15bc142800b0df600ec68140318186341c0038d0b0806001405380bd018202fc57c8cf5191600d401883c31a020de413f8b350b561a42018c0c31a0e001c68580bf1916134c05e80a7182e14cc34a86910c9223bc04180178772340a003c01715f2001c1e88d08800f005c57c80bd173a031c67a8005023e322c06880c31a0e029c04684d9006204e409e80d918ae3414056881507fe01a418c832d0002001c8418cf28063005c57c80310186341c08f8c8b000a034426c801715f202f45ce80c719ea04747b140d182d2059c68083c3182d00c605e8b9d000a172c2e88089006200bc6568bdf01c6211a00bc11f1916030c683808d008a04cc60b816701a2342426c81cd1a060ee4041864b0c9a1a5c38b90c5049a341400b80d982820362126c0c31a0e0ffc3ca41cd88ae14d20cdc5f918ad0346022811f19160edc68180d1018201140028b0d039a07c2099c00501d23ab208fc0890122023c3eb8cf5011a1f0c5ce80c515f200142e585d10186341c44586450d56066c1f78d050cda315c08e8779027e2f7c071802716ca075c6568fd719e50476002808f0112090c1268247195a33cc0e6883b048102b600285cf0b9617440478243048e238c679408395f2222c00bcb9d0182228a002c11d173a030c68380c119ea14a40618d070266340c200811d173a020c68480ad15f202fc64580c119ea005c08f8bdb000623e415580051a010aae01a816917ba13d208fc0c31a0e04745ce80831a1202fc64584d9018233d400b80a70c961a5c2d68d0d000a047c68040058122023404486ad02123c0c27b85210c3a18bc7628489000904ce08e8b9d018613c4683411d826602240488017011e047464587d719ea02b457c819b93e2090c1268247195a386467941338112024400b808f023a322c3eb8cf50186341c29480170186341c1f78d050cda315c3f9848701120244047811d19161f5c67a80ad15f215bc2b28cf304f6091c099822d0c761aba099c319063a34041c18c4e823b02b457c80290106342400b80c31a0e13645ed86470c96193432886970e2e1e0c62b813307de0472099c0c31a0e029c046907700ce10cc5ef83ff077903663d18bde815b030c68380ad1a06031c67a85ad078e3432056c0bd173a01340628c8b018e33d40418d09002e030c68380a7015a0fbc68287f30cda11e462b813d02ca04cc08d80d301b23ab460b4133880200ec26c8e4f0cfa021c34882ab033502b60618d070802031464580bd173a020c6848017011a2fbc38987111cbe1bf4328907717be02b400483a908ae17d2056c0bd173a0314645907717be029c0468067015a04e409e847901ff04cc62b408387a2020c1db8d03002e02440688eeb191503465ce8af90052030c6838401014e063431d80d10ca61a0434a86ff0e260a8c445864501fe10cc3c1834987de0c0662b811d8cda341207fc04d0186341c200803b014e132c26b8ded08f202b41f783f31a0a122c62b813d02ca065c08e86fb06922f52056c0a7011a41dc03388ed081d020e0608cf50186341c2d683cf1a19005e00b8d0b0186341c2698c8b018a2be40658cf5099e34241e788f8802f030c6838d0b0106340c1808b9d07c6322c06280cb15f233d401480171a0a03fc1528068802f14340658cf5018a2be4026803b0186341c20180a7012202342b78cf307d609ec00b8e650d6619744588171182e2e6c62b4017848e09ec01d822b0376005c58d84470b5e02b40b8817518ae039c60b45af9cbe0ea447c845b1ebe11267538c1687c7013401d80c31a0e100c053816b07c6398c31d8af9018e33d42d683f187a634321f1c50d0186341c20183f115f2031c67a827f04f6340467985af0e261c4472f86fd0ade34141d083ef08fa11241f1845b18ae11e460b832b026d16be0618d07014e10cc1f7856f1a090fc60b5850d0b1a030c6838403014e0244544863b0e261cd421983ef07e20fcc68283eb0ade11e414284b71c5e12d2286c0c31a0e100c053850d1a0a0e841f789248a1b343c2868cf5018e032c01d85af0a1a33d40658c8b02d6031c57c80c31a0e100c04885950c761cd45b384b68c77192444545af991601340618d07003a14c632285ae8a1b030c2d48d068603020c6818d0b0186341c0608cf506021434294c5a91a1d14366858d05017e322c0b580c119ea02f457c80c31a0e14a4679827b0a1a1e2a294c0c1017a123645e8b0c860302fc645816b018233d401d80c31a0e100c05383010c922bec2d4848c860302fc645816b018233d401d80c31a0e100c05385a91a1e15bc6798afb0602397c2944301817e322c05e830115f114a60618d07018233d42d48d0f017a2be43b4850d8a1a2e32041cd0b11c234140418b9d018214a467a40839a1620a44708d0501062be40638cf5050209ec246c63b1a1d020e4708d050a5233d406588e11a0a020c0618d070806322c44586450c9606e434b8dc508f212dc2ca8865076e) (ReplayFast.packedGroup 6 0x2f7c000816b01560504783819904f21a545a38e550302305c22d8a62804300145ef84cb01ae05c409f80831a1213ac64587830d2619fc010811a810700145ef80d7081a114c399802188f2130a00bc01b000216b42d28cf504e2343a002c0c11a12005c0028d030042341c0e18b9d010634140438af901a202b2043c02101d9020e0108d07079a2be400b81c3173a0014681888b0c961a5c39080c11a12005c04384cb11fa11a460b845301be3a9c68590c30105008600280208107315c3c18c8a8043340c0418af90182342401080bf1739020e68180c11a12100404384cb01a211a41e98dcd0e3a343437780830759001646d800500170ed4683400580422e740058087000a0fbc682805b083a371407f8d0f0b4a138a07fc42b00020ee468685ad19ea0a5405281a51d210016445864d0e2e192c34b80a9002e021c2658433080610141ff8d0b1a1e3414861805b0d62315c67a8783000a322a005c0170002002c0378b9c8043005c000806e8017037c60b80e118ae05b4027803700420304684800107760ee41da8af91a1a341c054888b0016191409e867119162c3c685817f084614dc0528d0f04f23cc2060c471010d01260588c130331005e00b8b9d02a6322c0a88c5702ca04e40438049076a030406cc3cd15f1030626580b103321a5434b864901821e9465640c19d76149c1308a1319ea33cc4248a488093005c5ce81531916054462b8165009e04e404384cb1a0e02e40cc86950c920304681803b08023c1c0248af90f4a0aa465682c319e9012668380c11a06100400b8b9d02a6322c04384cb027202e400083d100923422060c8db002e2e740a98c8b02a2315c0b28087099604e468380b903321a5432480450f4a32b4161884c802f021c09c84cb01fe2be400b8c8b01b2341c054888b0182192c68586971181036606c8c57002e322c07f8af9010e04cc2268d088267015c05481390996000444586470c96194434b819908ba05a46858d0108321dc43db811f99e60d6c67a40d9802e322c07f8af9010e132c06c8782802f03fc09c8087029a068c0d58c57089205b400b84e909d6342c6848b0f0ce619fc556847908f6130c682401795f202a401a804d1a0e002c6868531023a100400b411d82da19c433e86fb1c9a3f8c13c835305ca0c641b58d00801705b401480c511160fbc3228d050cfa2ab423c83af001503fe03383cd1a0e021c07f800107a2342409c84cb0776340c20080498206012460b410382ce14cc22b80150d2103fe05780ed879a341a06cc63b0d29031644580a91e79005637786710752005408140c18172222c323864b0ca21a5c7f387830601002668683a515f2397c324888b008e2e7400488a311b21da428882951d11021e043844d1a12030468383d307722be468180bf173a0c2c64584d901a2258205fc88b0c96193434b8717017e114c22b8d0b182e3a9c64584d90f060d245f740bf9116192c39086450ce202b42348d0509b2133c6458d0b1d4e19b405f8c16810f34342268d090182341c06283bb01b2021c1d880ed09b2133c6458ee91a1503b64ba855712f1021e6868d090de6323c04380a11a161e3422a8c1681b3374c0358c8f0f2503162268d090182341c68180c501a3114c22b8d0b1d5e305a062c951085e2582035c4bf00d5030600080c1082a10e2060c3cd15f200041da8d03089a342468280c11a16030e20c843881830e8422984c1015a322c1858b9c817f067c62b40bd88ae02b660c888a810f2594041c54d12cd01ae5f68d0a80d30ed468140679b9e322a018caf9016a00c41c183911a0219842468cf28063000473682691619002e2d28d0e800f3aa460b4005880a100c6878a3b1a1500060008b9d017a2be40608cf5000e342c0188c8b0186341c053800b19e600141308b0c801705ac269840314921a5c0ce400580022e7405e8af9006a030467a80071a1600c4645816b0186341c2698403000a173c2e585d1014e023c0eb824111c60c9c62b8d01009e0de41904001800e342c0188c8b0186341c2698403014e013403484330e221c3c38a86510d2e002c59a8067000200a400e8af91bf233d4153806a8017020c5ef80311916002c0468139027a03fa041c0c31a0e001c68580311916134c20180a7005e0504034915700cd01a600580c31a0e02441f780828063001c68580050122023404787c301962e7467a803117be01a434080870486091c0568cf318ae05c40eb8241027e035c76e408780d2194c046808f01221f0c5ce80c515f2002c0618d070ebe020e1f58d0480d3023404780910f862e74062863b15f100c600285cb0ba202240718b65018a032c586400b800e11e47c9800b0272030c68380071a16100c002808d01da0ca40988d01065a05dc6798031173a02f406080bf15f233d46458a4909a60de434b888880630014005813906523404076808d02620cb467980071a1605dc0618d070806029c0188cf5018e2be401a863b17b100c6002800b027203b40468131065a33cc1948d01050a001c68581770546091c0188af9018a322c0a0809d17bd00c60618d07000a173c2e585d1008a00d4014864f161a29bc682400b8186341c0038d0b080600140538031173a002c64580c501962be467a80690106305c0438aad01a2315a043c029006a01347278655010e0a9403240d18196))) (q (q (ReplayFast.packedGroup 6 0x341468183a100760024645805300020fbc5ce8ef300e21e2409c8c5702da002c05a80bb15f233d41e8825d04ca34246798cad08ae379c0df8018801705b40028bdf01aa340c0048c8b001a341400586731caa19fc533811b04f211ec685817f0f86109c6878281050e33d412e8cf2801705b40028bdf01aa00346828d03080e00ec0048c8b00a6298c83f84571a1634240bf83d115f200ac0238031023a1912004c0091a06006c0578b9d0016341c269816b000a2f7c00083bb15f202fc02a4009803602bc5ce800b1a0e05ac0068d0500020e840048d0908a62da437a8697017e2242004c01b015e2e740058d0709a602e40b5800107a20f3c0048695017e066200dc01b00ca315c02b8069030203640068d05001610240b5800517be000401a802b0162011c322864b0dde1bb403c869704f2066405284171a060e8423e84a707cd01a6005800517be305c1e68af9005602c4023864511de01a2032c00b001a34140028bdf08f617e406c40558056012200dc00517be04e40a081c31739002e0068d050036101c1ff800b1a05006e0328d0f00aa34040b48d0b001a3414029800517be000400d8af9005602c406882851656061462b813b0715006e1e6800517be342c0328d0f0002015468080d701da03041428b2b030a315c09d8189182e006c6848d0709b2040c07340ed8076039e1dd8d0281af342c21380b9015602dc6838b9d19ea0ae480640c180ca343c02a8d0102d2006c684800d1a0a014c000865d0df6194434880c1173a02fc0b4800d1a0a014c37d8691112203b2060c169000a2f7c0a080af1ed203040cb824319ea0ddc453406580aa34040b4800d1a0a014c0028bdf051a01945ce802f015602bc06c80d1806a0342032c0551a020a340b4800d1a0a014c0028bdf00ca2be401a802b0162034671d8bda80cb0154680828d003634241dd8d03007603b40b4800d1a0a014c00080b909b202fc783405581a20364058800517be00ac685818b0002034420c87d319e62f6c323865100aa2e740a0806506b6090c67a82931eb5015632286ab0c9202c401a818b000210643e98cf3068a015475d87c1047a1edc1218d0f04f233d4102822d1fae05943ae40d19a1600145ef80011a0e02bc5ce80550f82343c0688af900562f6c32285a90d5633d403890070586090c6798cad037e3a4a068cd070002342c0578b9d00aa1f0468785a507e1006e00d8d0a815f00145ef814100b9006e0068d05076e340c1d084070076014c0028bdf00020f241e883cf1a0e2be468680b90056011c00d80090c8a1a043778671075614443e08d0102d22f745ec8cf3165606140c48c57182e035c09d8ef7154a1b8408040a9803600042d685a519ea2dbc6874083a1161912010cb7f097d001e0028bdf01a60354003400d804200145ef8083173a0edc68180a91a0e01740578141027e322c62b83d115f2003432280ad182e23bc0c38d0a815b039c75440a987920082041c021000a2f7c000806f0272020c57c802b0792341c05a80470c8e1a8c099408387a2008600280f701522e74000806f01a2342c6848d0308a62124010800517be02b462b80d7027241ec68384cf0e660f4c23c8d0d075e14442a089648043034468580ad18ae02a45ce8d0907be00040108d07082a047c68181c302722fec04140d1890e001422740bf827201ba056c175015a341c0548b9d1a120f7c0028bdf099e008406880ff029e322c0b580b903321a5472a871f0a2a305c0c080e702a6016c00080bf014903fe0548b9d07be02b4683909d004103460548b9d07be02b4683802102724272010caf9016a008205fc27923b2009c121823303762ccc679822b06c60342054c0a90336322a054c00517be02fc57c80a901fe315c09f838a81ff02fc1ef816f1a16122c6e183df017e05bc685848b15f2342407f8d03083e02a40028bdf1a0e017409c814708b237540cf8c1681ff0f7c05f816f1a1603fc57c40bf8776001483d8d031a1200145ef8d0700ba02bc09c813f028e315c0ce8c17033e0bfc68584cf017d067e0028bdf099602fc0bac66d1a1502fe22b80d5080205d447782f7017e1c3c38e843308da1544166419d88b2375c7d78dd0833700145ef814120f601720b7caf90152008208fc00501ed00866848d05000a2f7c57c802b0042341c023864b0e42047c0a9c4cf1a0a1074681845308d1047e0028e1f07d5021e57c8d091a0e00145ef802b008e19143388515182e021c0dc86ef099e100c08f8d0307ba114c2a48b69075a12d425983a302ee18e208fc01709c5021e0028bdf02f606040cd8c8a8043000420a84390796228c46c83b50586340c5ce80870042315a02ec00517be047c0028bdf005e017457c866b111501761dd805c81ef387c6e2405d9a0e01746848153000a2f7c0178d0301ee19a4337867d0e4605bc6858453099e11a20b7c00517be19b43f98c5708f2117c03341539a0e02bc0028bdf005e34141f78b4480bb0f4457c8d07015e00145ef802f00ba19ac006413381ee00145ef811f81aa035c2b340ff80b6222c6e2866d08f2315c0028bdf027e035c32286470cfa194408d800517be04fc000817102de342c680841f0fc61f2c08f40d1852a0a8467a8d01018302dc76c40bf81aa116c25c907e810f132c0438c8b09d602b6002907a810f0134206803b000a) (ReplayFast.packedGroup 6 0x18242e380db1c3a27f406180d302bd042e4f6838903ce26b419f810a81b707f400085231b3e036c30f8574822f2cec69f8f03103d030e1ed811701a618b43068549109e38741e581f5026204f44e689b1058e030a09ec58303c604f482d89fa827b0b1c5428ddd19a61354668413193f229b44e482c703d61faa08bd1690c5a18242e4860d0d3a083407d802503e60374069884f1c3a230c1048b0d14ba3d3408b89ff13f6263c4f584c91361045e16382e70186078c4e640dd9c3a276206dc74b21520e62069c62d0c1203cc83a40d18566252a031ccc519f2084c624406180c2018c644821d1919018e109820f192501866408c7f042e321a01bc3db03e9004e25084ab0bc2183c265811d02a6160421781570b1e164c2ca88ff022e190c81187850eda1cdc26f835706961c6c735868d0e1206447b380370026045418d813d0cf604c43e2843b087e0f7c1f384970e02199443f88cf101e20f2009c4a102a61604217860f0eda1c241fd84ab0942054c2c0842f099617840ab85930b2a183c47f86430e6e137c1ab87851cd61db438481911ece163c346803701a6408c38d834b0c6e04e418c806100c63c7c068801301b60374098845102da3d9456983c118e505b661f83c1157d04c62308b530b89037630784ab0b2a17842e182cf08c20fd426e40db88820b4406e40d382720c641fd8063027a31dc7b28c4300271e0472886b30026036c1158324806f04e418c90110dbe00dc263841f0846034c09e83fa81a7034c0988f6518ea22cc6384131988222cc61e40d388ae394463880d3026100de0c2818902da2ff401b8a0d1ca2052c00980db00c61d020b6c139027a19ec0378b7882af128425585e114d1054e0ab84a10956183c0a9816d02de27bc3cb8ecf12ad05be4ac855f0d06249a0b6c16d0a72250a0b6c4a10c1e1e5c3cf8ecf0dd62a9c50e415792b6047625084ab0c1e04742d14153894218f44ab41479c721cc20a2c93b028a00644a04145827e24e424f8936827f04ec09f88231246389c49e82c7032a24ea09fc13b1c4e24f449d84fb126a250409f857f0b1e2fcc159909e828302a446a413f8ab224ea09dc93f051e24ea099c2b315c504862c2849f0a75047e852899e823b119426d41178c22045a08dc2ef1355040e2c18f908203127c81040ff89fa158a07bce911d3903b61b3863281cf1b8c73d40d98afe28da06bc6110c321b6c56191b9064612bc0e3850481ab03542c381eb0562096406b82e30282051c87d40d78d8e1b0430c86e3028a3a6206ac1eb0b0e1ae435e86bb1c0a1b9c17182dd1d3216fc0a18618818715fc2ac81e705c2142a060c6110f4d02fe2a98d3a8173079c159822516c61a9205ac58f0aa238c2057cb5b17a63d3c44d40a988c611c423a80a912f202d44ad870b0e7e127c2c080b9015e259c811893f017e1b2c4b8844d0cf102fe4bc85810e161cfc24f9023127e1cf46d58967017e139c3658970817f259c07785e9130e12fc0f68e10817302a423a80af017224fc7ca89710c2202d4238897908c6256c385873f10c625fa05cc0a908ea11c44bc80bf07be030405c8970818311c423a80a912f2259c2318cb51f4902fe0548475016a11c44bc84631f2e25c424c895b0b021c2c811873e817b160c3b640b5815211d44b38471016a25e205cc6131f2e0f7c26e895a816b12ac4c340af815211d44bf857f08e2266c4bc896708c632d431a8986815302a4238828f12e902a605480ad851e2602054c28f12ae175c231849f085e02a42ab8b0b12c502a624f85812191021e4ba893b12ae127c361408385661ec203cc213153501de5cc8ba104222a8a035d1c519a901a66028b1c80cf14443d0406583ce078c4e8400d83ce003202ece35229a048202ac0e102a203ea018c7f90ded00ae59482151a79006e4418b288033183c3d3401786960dba00ac57f03ce2bc42df902c8013001c00480150afe16e40f380158b7a07d415e8317197a00360f1891c8017331466081cd181500262ae8007857a07d44de884b062e32f2002c59911e6329a000c0010016342a000c001076a341c0068d05000a0fbc5ce800919161e2462b801515f202d4003847b010d002e0048c8b00020ed468383b91a1a05fc00b4005802a2be40028bdf005600041da8d07016a011c3268717001a34141ff83b91a1a001c6848009191610cc2678d0b02fe02a2003c3b70003006c00380091916002c0bd800108e206c2003c0091916002c0bd800d1a0a00145ef8139002a2be4015801b1d52001c05680eb18ae006427284eb1a16341c0b8847b016a165a00dc0091916002c0bd80050222198c2274019949601aa00ac00900cd002e68180091916000460b80150016116c22b8d0b1a123bbc09c86a1173a0f5c02e400b801a3414681800b08fa003468283a1080e41ca00acc171a060034682800517be2be40158019002a11f200ccaf90016305c681845b08ae342c684800517be00ac0068d051a060e8420380191a0e02d404180468033002464584e50002030a00ac6f50df214b4326807714c5002e60b800b1a0e340c00a8b9d01b2003468283c9017a342200acc170016341c0068d051a06101c0048c8b000a2f7c0e1814f18ae05b400c8cf5079a2be401580b3002a0f24684401588ae011c00a86448033070c7a78156801700145ef80d5001a)) (q (ReplayFast.packedGroup 6 0xc8c1a586db0f3e45cc3ec84fd028e27545a784a515be27bc42241478b16013c02882370476317c8e88f92827b216444a8ae9064504d602780511cd604d444088d70646217a09ace6b1c16013c02980510902120c7cf88748233013c029804d11ae23143e2872b1d4101c60a8804b004e11d4227404191720102024cb9f179214645df404181ca013c026805108ee046402488a9035204d423b88a9035218ac277861f0096014c0268051227601c43368ba70c3e44ec23b804106560782024c1190c5610dc02484e9027a32cc3b7413d809e01340288135807e0c2c5c085691401012621b84770c56132c09c84f3106604d40a883cd0cda000c03f8053009a2e4c0248aa0826b187c75d81608233438c19e804d00a21efc3d787b91f4e1b5c35d810281cb039408c8473000904660729169105623c4028868481cb045c48080e50f9a045c468804f00a6120425487290e5e1cb470286db0f3a3e9c43780ef10a2178c8ef8625068a16343ad911d10550396072811788ea001207dc4a1093e1fd2072c0fb10162404472860f0096039409588a5093e3d9c38480bd105620ec7d440e590de3e9c36b870701c9042e24f918881f72394250890101ca1c1c85a88a50b0a23c2072c8e500a601343e288a481c714ac8cc40dd82ca05ac6364027888a110c03c802681b717cc00440d38b160022067c44310760462061c83b02f102be02c805b012a025c62c408d80f207c201bc0f900aa021c01b4089955e09ba043ceab04ed01e62c5850100f101ee02c830e80f308dc1874077804e20ec5c1405d83ce33a201ed12f036900de013912f01f500462a9855912f9001670e803d01860014291862d111a17f482b90a70412082c0ea80a306d23faa002c0c3007a0f4c2fe8549006e001470e80110682017403b862d07720d7c6dd8393070a15f481882b70896235480c8ac500f209140064079828a1494043403d806e00141a0862d1c3a18142e585c70bd6188401e86a10e6237e46e7808914c22cbc06988d5028e0cac0ed403d9c3a030c0088077000a00dc31686050bd6447c22780f901e60d04310857d0baa017401e83b500f21fbc03d81f7111a042c61c814d03420c2c1368a4b1eaa284419c808d015e279483740af858e439435f86c905da2fb4676845719c102360f188f500ca0d544da4079800a18b41a086050c42171c2e5803700ee030c70e8393015e033c81884391d8e235412f81da807b001431683410c0a18842f585c70b9600dc70e86f307ba028c0488de3011a076c46587ee800b00dc03b80c300f2039401e838d070a001407980fb072a038c070857d06622844216901f0289001670e801100f2039409e8005126626044b989850c22036a002c0051c3a18b4061803d015e0e4c16f801100f2039409e8077070a03743ed811517da26a421681350e52054c08b86c50e9a11fc4b68af312dd054e03b80111c3a44a449641359c0a1d1408b892f15e624c208bc355223a30340a282f3123903764878915121a2444481860f01b710f436640afa0ae42a201ec005018601e4072862d01ba00f405785fd20ae387431680c30022023403b871904161d2c085844b011e027c6158339026a01bc5f6814513ce036c54a821b0c0d02be3168e1d0c0a447c2f582091e82113a046c16f0bd614bc302403d81ba001400887ef07720d7a002c07901ca01dc008862d1c3a27cc1dd83cd07a61cc482b911f1b9e023c04680c7171a082c03081171f9e0d1422780f3015e00f4002824b043a279a01ec0771c3a24b40f38a71007a29b2057c0610c5a18142ea807901ca01dc0088e1d015e03f449690e5058e1afc36482e917da362c4bb41179c3a082c03c8077002218b41ba839d067e0034057815301fb134428d40af933a304422d8cde80f301dc03c8443097d01e603c80111c3a2d2403b862d089e03ec7a080af07b63d7407e905702ae08241af86df0e6103f61ed8eb9149502be03b84be80f336a466140778c5a045c27984f7018601dc0fa833f1f86099c1ce8e271c3a42945098187070e1f4203bc62d022e29740c381750c5a045c27b843700223874061816d1c4e18142e4844f00f20d7c03b8385015e01ba03cc0d31e82082203bc1ef01fa01dc03c8a9904322e5203cc21f00f1045e70e8e270302061c0c2820b0412028c0ea8e1f022d061e31688c2830b387406180110c5a05b41c9817506be09140fa41759c4e18b40ba41818356030c1c98e1d0c5a00440b68e2711863d046f9820906be1fbc0ab83bf1f5d05d60ab83b3086a3eba0b7c739041505b67788b4909e5057e44690a904dd055e2118f1b0abe37620a9c92d12ee1a9c48d4011802204f63169056802338744b289630a9e24a44b2801112c504c60f38956822f20346cf8fea8217367c853874b1611036e61d890281a71d2c651407b8fde1d2c03d401183fa0b1c2f384fb03ce2fcc3a3874f0d921d4435482e905da147428f822302e60a342c882b50021030e06980c30c5a18242e3884f0c1a387406d40d38262030c2c780d30c5a18342a486090b8e172c4278e1d021604f40a990470f2e1e6c360863f1cf22ac44eb8117135d054e25284ab196627da09ece1d0c5a030c098860d02160f4c2c785490c12175427d857f15e61d1c3a487510ec60f8462885b103ee0a8c8d84131818618b43068e1d109e) (ReplayFast.packedGroup 6 0x207427e8f951076335c5828a3480a71adc0ee805300061b0416e85c10e9215742834053904a01f444f404f8d82008400187731b560ddc025804f09ce03d40ee82dd0b820b142dd8fa9103e04bc1a287ad0b1a189c2ae88f7211a22aa027c0210efe1bac02781dd1366173c1c0404f8d82000c39382dd0b82170c2dd86dd009e014c44f8075119901fe35b8021009a0144081882480fb0134028825680eb126c241402180060084038cfad0006175c2ed88c480833e9c433402180421dd40208003051e1c14029804d22d223743e2889e80db077407a404180060a3c41285830eea1adc0f1804d00a2094a010c887051e000e07287bf000601043d740038006078c158804d00a2040c35d86e706fe1ae470281bd05c616fc0a1802080931b4474b40038006204400180490ffe013407287f100821fa402881030d6a382c03a40498006013402087e900a201243ef8fbd01e61fdc40340498006204440180fb0c1e000c07287f1008200843f440418fca01c43e6806d01ca013c02880411102233403f833b10be0c8c36a8e05152d0106024858b0fbe0394027805300fa438c19d804110fa1b64396848480fb1274027805100fa1cbc36d832300fe0cec09f407d809e014c028848500fe01f42a188ba80ff22b43ef407d86762172024c00300e2200c03680030ffe01d4396804880eb013c02984850ff501263ef858b0c561b647c7804880e3000c3d480e500da013c029804d00e2235c4478193029210f44624071809e014c0388f790d12382c24084a10d1e01b485b8619112a1614466407181ca1efa036c07d00da1f7c072888f00e218ac4748f7903261a34374906880e301b403888750676000c03f807511d101fe038806d10ea0cec03e87df21c60fe425188aa80fb01b4001881080eb188407d83f880e3000c036881100da1f7c03888e91f7a03cc7d5407180da01c47bc86891cd63e9a038c0e5111d01b603880e500da000c3f884a10c1e21e47b385810f1d01c603680711ef21a2c383868f0942183c029804d0f8a431c44f407180da183c0018053009a03ec3fa88070b0a0fda036c58b0fbe000c072804f009a01b43f888850c563e3c42b8fa70db21a347de80f310f2128c0a5406d8b16183c3ef800300da0cec871889911ba161440184a300a6013485c406d8fbe000c03687ed1272183c027804d10b21604251876d0d1a052c0798fbc80db013c02883230da6196a024c00301ca013c02887ed06461fc2020c0e500d900de23888d48007000c3ef4021809a014403f400381ca01040108071000600dc47488211552211201bc00300e201d40108037216e012201bc81d107e00dc1638ae0809301340288499009201f4417807f8b060952024c499009e014c42a8049102501f61a6804f00a6120473e91de806f20fc1a688d6804300dc010823f0096239a010c00303ea00dc19e82d3065e000c03a802105e20cd409385ed0096026c654402185a60cf419a8053009a01446948ba3098a053c6968051009a2e8c75d802111d203c44644075806e012c06740718006205c44288790b12127c44780711ecd012605e872d090100de01b8003009e01440a2804906460d2c36986e306f60ab43d74049809e0144707882e806f000c40b8857009e01447074021943234aa001c08100060124500804d00a601445d3807500422ee478587708043014c024804d000600dc5e3802100ea01f403f8bc4806f000c0268053009201d45008b971772008409b8b7700fa2f1401b845b08aa2ef41db8bc28103008403a8003009201f402680530146280409b8b77178a439c5dc8081084a04645de408180a601345e2807f178d012603e80750042000c02680d701460284210841d06e2042c08381371fb641e42b885d30bda17ac04087d91b3e0294024411988b600da085c00310da01d41a1810b1d3e3ad2085c04d000601445d5807d175201d4010807f1749041e03e80750042000c027804d17122e2c03f8b8481af00841f540a5806e013403f8bc108b62dea040c04d17762edc5ba845b116a231425488ae80ff188c01b88e9094e235a03ec021097d01d60108003011a0bca01bc87d118a0d2c42e402180060d0c025844300ea04940948021091e0fa401b8021068601d4094808f0886162c1a187e701fe08dc13a8b150bd62d9201bc58b068606dc0528161006e03fc8d940218b160d0c03a81290886425401084271666316a03ac15d1f2605fc25840718e0e42d2036cfa710ad000e121807500fa01fc040804f021601b40018071110a226446489390b02126c06b4071809e014c0268051217a04d438187c5027a21e2036c8e9023222aa001c34300e2042c85b806d020e22642c0800281e312b445a40039132232424d806d068604e403a80030096013c0288fa90b1608e42e782d305b62c0c1998b3b108a03c41508f45189644f45608bf4820f012c02780511f52162c08382390b9e0b6c43b8b0318c20ccc07887c11896134c631410b80e2051c0a8804f00a2139c085815302ae3184637826104ba0a648e8823082af013c028842f1156216419186db0f3e14e4449415382a610bc455834b10b1054e1a1804f00a6014463a8c6104c609742b7862118ca31ec2d38c6b0bfe31e20a8c877081646da085c04f00a221e40858856828f01c427388e9110a012c02780511272)))) (q (q (ReplayFast.packedGroup 6 0x24404b8698818b010c22740c182fe3d5a05ec0430295008624880208173125401040b587d20082057c12b004102b60c680fc813300a4062408d85ae1ff203dc0a30b3900267ca8020800f002400340738012119a036c00908d5014619590e88087110c010401f8566278a00bc42f147d0026028828f002e00241a1858b003e17cc2ae91110eea1b04369804300da0084310863100e6285c73c80f3097501ce028801f051e01cc50a8ac7140a0acc05a4073802e15740048343003e0a3c73b810303ba28a465090d1016a1294151823080db007c2ae91110ee636ac3bb8051051e057c4698a43147e45cc50e4043803e1574888877b0c7e1dd43608051051e089c0ee80431cee285a021c00922d21574028801f051e01ec021405180a201b403982bc80db007c00b806d011a17cc2b0805103ea0c5455c408d911a08243a58ad080a3162c00b80af027a0144046812280a317cc00f88bf051e44443bf85610b1601b400b833d00a20c4c06a88090216277c6be881b0b3501b600b833d003e0b4c056809900d902b62f980ef01a5026611c8fa9134e049c07f8b1480db03bc06d4017803e0a3c036801714aa27b42aa8124802f01b400b80090b16007c147884101ea077404c846513ee2a7c5364099851e01b408387750d8203d40ee80090b16005c42090f9017101b600b80090b160a3c06080ef0eea270c42089a301f5005e06087750d820a3c04c89c3015a005c502806d1ced005e060828f003e176400b89c714123084450401781821dd4360855d0012090c1478805132239dc0ef801681330264060877f0dd60a3c0048633068a02f473d8a2a817b02640048633068a0cec11c80c10efe1bac147801f0b160dbc2c68b3316fa0a8c1bd8119145102661478129003e27ec2aa80f5105a077405e40439272010c50a4083855e0acc4dd404385d6282200fc009003e057427e828f0bba0e7c1c0813d025227f44f4882d0269007e0ae801f067e162c1138dc10086157414781dd027e162c19f8dc103ba0a3c04184ab18ce27da041c1dd051e319c4f64043851e05742ee8043010602642ae85f70efa1d0c097835513d212f44f6412f851e282425e8a0a81331574829408382ba0a3c2ae87c720a5010e1478a4314b229c4887842f0085007e0ae828f1526007c2c6836f051e28ac2ae8ad70131007e0ae84fd003e22340b285d502c61504147816d025204bc4eb89fd13d220b42c0808282db2ccc1cf8a4082c70a3c54985490bee1dfc375816282cb13f40ae801f111a14fc1dc854682c739ec097415d801205741cf885282bf0a3c5048ac716a905760ae80098be601cc004415d89fa17bc01ac0270ba5000e01a800280f72a1c5f84027888617342c5807b004d055e0798fb082a71a8413b41518b5234e20a5c48f004105267c9802081ab27ec51480d514f1051e64f8d8e827f319c4fe413d825608e42738871034e124c1b040498092471a09bc33b134e2d7a08ecc85188e11ec64140ed8b16209c319823901da1f0452d41079f3a2a7205cc98d13fa27dc08e89ec804304f408b8021128d02de2ac813b056620da03cc5590171017e0f38106804325cc4b680791232254c2c4860f027a04dc0f582ad0dca3c540a2892b067a0b4c010805f0e9e127c281896b1c4e25ba03cc24312a624644b9860f026e1f2409e88b900f225ac4af88ff08c6235202fc1e3055a017a00bce7f0efe1bac3b98dab0eea1b4c8e3831f15b2389474b801702e20a1c05b84110a0904f609e8009027a04dc2c58079057636f401b8630827b001c147813f22d204dc09f800712e6175c4e2813d0aba210c157858d0b1e237c532842b09fa089c7bd87f31c3215ea09fc13f141e051c07789f5138a001c4b985d71f5a1dd4360911c828f04fc50780ef13ea001c4b985d71f5a1dd4360813721e6048a09fc00712e615740038e7f0eea2f941279022827b15fc2c189c4826f25cc307890d026e128c4a9413b83ce2d8a09bc7a712d904d630788a0825f0a3c4a541298aba04960368c668233154434340cb8196392a085c58f13f9041e2bf82b316c61e9c2ac86e30ec630242da404b8b1e177c1a5804b22e501ae0358cd882072b640c6834b03d103c615e8cbc817b319c07880bc81f703d40ee86c10e1a39dc56340f18b0227a2072cc0715b5035e80e8e9481ab0d3416386eb0d8e19041bd899921f1033e16481948183157473f8fad0bb6058a05ecaab0b6e16fc734400380060e6a052c00317b90076001801c8103000c8aa407f80061bea03ec0031cc501d615782b3137d01c6869820680a71e9c0f3913880a342940af404f90d20422026c1d5045101066bc85131ac1001e4bf898712b6183c003894d0fc201042c5891f1096013427e85590ab604843d3891312f245846668abc809b01042c5891f0712260a020c019000e2534251849f12262f4c4bc400792fe001c8b080c112e1001e4c3860f12fe001c48980d5123e15fc020813b12b6128c31b850903ba2fe2003c04102760ddc273800680970e9c1654041946625fa010c1e50b0e0ab437586bd237e0dec1288fd10289000e00180210eea01c2010c02100e2000a010c0210da63e9c00188590096157463e804080971b4c01081e700810086027802100061ddc35b837700960134028805301ea0cf403f8801103216143928b550fb2) (q (ReplayFast.packedGroup 6 0x2aec0948095011e028c10083b31662115c12488d500de09b2094c0130232112c2374011815229f45658aed05460a440948247036e2b740e4813103ce07bc4ba853d0282080c0084129852242a444681b30c3618740ba822d04e9045e08b8128803f045c00f40db822e036a09bc117026d020e08b80828497045c3674249822e26da028c11700a1091e08b9026848b045c8e7403d822e00f2068c11701a101d608b80748483045c8ae423d822e291a003c007022e15e211dc11714f508de08b85bc846b045c8a54231822e2682116c1171dc508ae08b89c08453045c4f04227822e274a110c117122d087e08b8e908437265400342198492001a109c1170cbd083608b8c1e840b045c8bb41f9822e2c420fbc11710d107ce08b83d483df045c600403f822e00fa0f6c11722f107ae3b7800683d3045c74e41e58eb2001a0f1c11709c1078608b8a9283bf045c1a34085822e02120eec11714ad076e08b881a83af045c4ee41cd822e21aa0e4c8a9000d071e70080068387045c78541bf822e439a0dec11711d506ee71380068373045c89741b7822e3a3a0dac1171d8906ce71480068363045c70941af9bea001a0d5cdd3000d06a63068006834f181400341a58bfe001a0d1c62b000d06862fe8006833f17b4003419d8bd6001a0cdc117143d066608b8a24832f045c50d4195822e0b020c9c11706e5064608b81b28317045c4a14187822e252a0c2c1171291060e08b894e8303157c0034175822e0af20b8c603000d05be305800682db18240034165822e278a0b1c1171459057e08b8a2681671804003405596822c0410b8b12805b046401680550166045c0098a7b02bb112c55740b3811a32c410c8ce88163004c08b89c1204e1bcc0a0844b0f760c42038c1171371015601680710232004c02a80b1005a0464038805501ee045c813844b0b4101566a4821f15963312016c00700e20464009855f016603dc0168acb203a429c17880b1198a348c6a0800d0cb209b40a2805522e902c62258b86805b112c0038117002603dc67c8e9105ca17f42a48aaf1962079c4a580b10f1a00b2058c2890ed500b60038c1b002617f45578cb1005a180c68c80b1008e19143388a210772344a070c44b0e3102ce10880710a8a152420981170a9202cc65085b48167001c2a485b30b1a157c6d185b505c61b043718e7b068a02cc53c89cd0dca1d6c50a40b38b1e2b5a038c215023201c40038013159607c40e790250442346c2fe87aa80e3001c05981190442086c6748cb10abe407465d827b000e157c00985fd08961c64715807107720b9417a80e301c2303c59b867b18a501c6715807082b7045c1884135822e297a08cc00708ea031408c8beb0ede06b45f481350ab229642548a4c826b12b4253855914e1046600383b917c6157c08c896512c607e44b44119800e11d4227844517ce115c2298bcf1d5a2fa2065c117019503de08b80f6809f045c0274115822e251207bc3110025035e10b8cb0811b015c68d821f043a2c046fc806280af084c108820f168237e46a44013800e004c66880570abe079c04640579ade045c0098cd1043a087c1098d35164221cc0004013800e004c2af84751ba5004e0098a8b022e0774618805701ae02a46b58455128a24a4540896881af001c0468d6d1e36357406b845702bd035e4b2876112d1015e00385ed1be2004c02b88530605008608b80d68027004c010815d067602340f38cd11bf607c2046c117130203444be8d350b1e206c6b84021800e045c0098e2702ba046404685d1071e0082046c15d1f52004a02cc0210172107c084401382c6004c09a80591a6a023408c80eb02160522075c007022e0b5c01285ed040e0c248cb917a811b001c2af8d6f1be208746684059822e001c2f682d71d223a74183808d22f603ac14884fd06b9004e0b181350232001c08b8163026a17b40ae814518d6016464d811510b620d400982b3069634d407b8d528027045c48380131291016608b8163026a470c02c8d52826b1d4c0034059828a0c7402c8d2a822b001c0ad8475022a182a02cc007022e01640b185ed08ea04d416a8043239e29445ae835c82c7045c042836c8233036408c415f88ea35aa0aec117122e2bfa0a3c83b046a196205ecf1b10ca02f20a1c1170152031403281f501e229ec54184f909fa00444a78921130224541ac895c81e3045c03a80f0822b001c7db861b0bf6010c08a834300b62abc0a1901911a9050e08b8b5f04ea042c02a8020822b22e400340af822a3a84057413f822e07d40328075057a331a029c6e70d8a014c83481e702860b8a09ec117035e05fc7a941358cce001a097c5df0bc2259208bc117000d04ae4ba8963134625f42f28980825321843da8a22824f0004045904908aa2d4206cc0d9230625ea06cc4ad01b1049655b8b1f0036047622b896481b312a44b0400b801a41ba002c007000a0af448b800d15ca32040058b18815b184481580d903ce0474056814719da11ec62a405b80ae016a024c69f0092129425681150291048e085825a823306b46b640fb81f6010c6ed410b813e3852083c47b18d1040e5be81c9149d03f64b284ad171d03ee01282d91bf6072c0c1836481eb2ce423d8b3e81df079c2a58dde81b706cc600839680b7016c05c40d58b9a173c14580b8806f009401b40d38142) (ReplayFast.packedGroup 6 0x187430d86a1010e07c200ac015003e22340308067033a014a033c01f04122034599401f802a007c030c21f045613fa00fc01f033e014e0b6861d0c36040a00fc19f00a605ba00ac015033e05b40b7861b0c3a007c029c1812039007e13a82730302406a00ac88d023e06740b6861b0c3a07fc0814003803e01540ed822b000605bc0cf90a9130a0ecc033400380c2007c115821f00aa01cc263800302c629e4539857f00be02dc2678a90800701cc2a48061003e0a8c001807314e201fc2178a428007079c2bf8ff50e9e1d343a486eb0d521d8c11182250b6a16c40fd80a50b22005402990691cf613540b4800280e7007c02a81db02ea087c0d1821b02da090485485c9000201cc0fe89fd03ce055c314407382c629e44ff807315cd018600f805503b605d410f8021043609046aa806100e71d6c0ef4061803e0154010821b2152076c11583b30115007e02a801f02c629e4159857f02762a3405b86e300be10ac1bf8a73031a072200fc01f011e1cc403a80610002007c586802b054201cc2c58df103fa02540f880ff028e01ec1ef800f043627f406789da80eb1ce400f4061803e0a74051806100ea34bc69b820903a640740398659076621ec33b81f280eb007c0308209053e0196599807480c340740cf816d0c3a186c0818072803f007c030901500ea019465e401f800207f4046816f033e007c05f408d800207f404680450136086c1ec80130a9202941598a8d056601e4538853d148502960af842f0335026e4fe807902c9023658681f100e6072c0e7858b1629020600a8a7080570004046802a80ff004c0fc8baf00aa26240398061000201fc1df83d900560204046c01b0a323db2040ca4514f2058c2c080b6807701540fc801d001e14641ef803b08a6259203fc1f900aa2ebc039806113122ae459981f080e707d403280f0808f1354010403b80aa40445d78d39131235ec01d8029000100ee80e804c8053169c6bc83d92325003e00e803b00aa00840398081013640445d7840b1ace003c5a3887713260a0405380c9019a2ed4592808d0052011c32286ab00fe02940b380dd1aae30cc02881bf03260bf4696831914fe000204dc02100aa00740398081002602ec200809b0162000413e80d7001e1b7c0168d690246107c04684c703a2062461a400f9af6359c2b2856b0ade003a06bc02100aa0204058800104fa00ec04f810b1af6359c2b5856f199234b46ab81c109da31b406b8fd5186605cc157850481af067c5b540b18162042c14f8d7a8163015480e8207041600940cf816d02de186c02e8b028137004c0108055003a01cc2d48080811b008464e8c990216107c84a8109098e313464a81890432300c10584570f0e0002040cd331a72107c36f9011024600b408484c70026324469e8d2f03120a340e88c2280e7007401d805500421034229896500c62a34699806d00262ebc20a8989184a34f464884d10b1e294a036c115099e28bc52985810862154c430858f069e05dc3b3849b0101018e00e802108a60acc08a4061a03a082c80a819f149e05b200ecd31003a004c02a8baf131235941e585a71ac500766988021017616b42d48d631aca060402e8b8d005a00046b0803904fa100c2678061055e01b46ad83ef00c62ecc64b806f07a605ac00e8139163e1a44862406d8ade33246938d5102ee0a0a031c3df07de2ecc037814f020e356c1f78bb306160312030c2b3032d015e22982488043008402ac181035500860108d730dbe042c01681952022458a026c5770af6186c2e3816c80430154026802100ae07e4009405792ca12945478057033229b4539813b2352039a02bc4ab099a1e9c53c4021809a1294030805716464294719819f235605b430d802080af01540268061203a34dc0418acb149e015c0d440619a6e00048d882171aea015e1ec9162809b076c69b8061009a000410b91b107a635d2026c80d009a466202ac0551aea015c02e8b8d03b61cc48d84061894a186c2c5856502da04fc12485c9095a052a02ed01d0a46038c14f819f03aa003c30d816c80af35dc02b808b0b1e04fc2c58021a03a00840b685c70ae9008630e901d027e008480d810280af0ecc115841722c5015602a80571aee143c1d98d5e80af15240b7819f101a23ec2f840558a9205bc0cf80a30456082c69b80010b4e144c6bb88fb1abd00b60858fba80470094011809b047e15d2008c02d02320044054805d16022cf402b8abb00aa132c0dd81e50392018478d8b3080c3115c03989650e3a14643388b4303fa22dc5678b8d007d015602b8abb00c2015456e405781be1e345458ead01422b3c0a48b6701e901560548b0100c6015443283b3084629ac59f4055960202a40c0805500ae2bb40588df280c72cf459883dd08ae060403689650e3a07f43388a2080c32c04009823b04622c4c107815d15d90176009823b00ba07d40138aae80bb004400981190476056c3c880a905f20b5418687311b9e37e4031805d011a070a02ec0a9039201741e98060811b02a40c788d480bb07bc1e9805c80c71524031808d01ad004600980110e621a84048808f1d0237e46e78acb0152072407b80e1203a11bc13680431eae03640068ce681c30be410187b30b41004608c802d00262b2c5768011162608745a081a103020384009901d005a2c4c0548b3d05ea))) (q (q (ReplayFast.packedGroup 6 0x6f45b38229089e17242e885cd000e00240be817b000600a4186402383ce0092004c0c5037a03040c8820511aa04e41228235000e073410987c307ba15240118009004e00ac599822080572c5c04c8bac804f084c06281bd018208d40138065057e351a013c0c5037a084c2278445021a0304003802b13ce009c0168b330105009e0138236805b2d34062402b8b1e2592004c0fd0012163c24d802b14a6296408a81330b021d94281402b894e0202011c0c5037a03040c88139046a008a004c0091479008e06c8b4b1b322f240118d928043003c22785c90b9a031400381a3038e32cc0bf84871ea6109c0108029a03a15ea012c1450a4a1b0c24d89568043003c22785c9038e03140d18cb3027a000c0bf8f53084e028c04b8487088a3ab42e885cd061a07b4010832b0af5008e1f7809880430cf403b913a803f001c1d983b903d606f2007c007001e0ecc1da8f1b03ca06f2007cdcf001d000608d8000803b0bd4000401b834a000200cc1a1000100560b88000802702cc000400f8896003c0098897019a075c01f81488027004c05c8001016a0684557805b06163a9c003818d0026056c0a482d50036129477485d3004a00dc2b881e3019609b41038143061a04bc1a28e110f3e1bac57787bd06fa0452007c0150002112c0d081a50796056c007815501f2006c0498097003206e200dc2d502f100667a990b2802b225c00a8017833e000a00ac1c70469004e0a690ea801f064409e81e4800f06040548006801312a451840078002056c003819d034e187430d820d034606443ab82d50069001e0ce81a70346187401e81910eae000c16a80070896174a003c44f2276053c003400382b60006054800300020f2c0d7400180020f2c00140018042015400181a902de18742e5819f002600541d28453002e00040048419009e3d5401682970312014a004c00f00aa002402080831a71005e0098021002a114c22b816f033e0154105887b021630ca00ac00f003a015400184170765004e0b7819f0b8e06a430d800f00aa00244b282491a76004c698886511f615ca009c00f00aa144c2878001101a34f2007c00902e9000e02a800f0026000c0d184a509dd004e009800f002e0054001c00903ea05d40018019046e32f447a904503b9006600481750006185404181e71979005e1d98425084607dc0108009000607d403588f503ba31141a684cf1aad003e0cf816f077200240fa821b02ea004c0078015002e34e466a82b303b9005e10d810b098e04240c48218802b00240fa802102ea133c6228ccf00ae32f2007c009033e05bc0ba800f05a6005400b805d17960b4c0cf816f00ba0c240b6861d0ada2a2c19a401785a6028c0cf816d0c3a186c10d8023040e0c142148573009a06b402880d4802b086c00b400f8146067c0b6861b043600240ba800f002e0762007c24b033e05b430d816f001201742108a07020a0a6a004c0030c1e005400f82e5033e086c000816f004200e42a48055025e002405083fd045600642c6841b084a109c009800f003a0e8400d86251a721e5c3cc827d0e9200a4228802b036a0c1416287550a2e071401883aa80572cec7b7850103e100a605d827d074204bc01c811512ca0ea428b86f11cbe1bf403e83e507ce083c1a8850707da2274526401b88a601b44b240198032129400f80090456086c01080150002006c007806307be34f401d84288037002400f8055033e05b430d8015194a034c11c824b02090066004822b0032105c211801302a235ea00cc0090122007c00c824b003603b46bd401b80320024125801f001208ac048821b00420054000803b002603b40a84019803e067c0b680090456186c10d8015020a15cc00bc3df001d002600f821b00360024806801f033e05bc00d8009077e086c00e801f002a000410d802100aa067c0b7801b00120efc00c80170052114c0158964805335ec0148d38803301540ed80188037007c0cf83d302dd005e00f821b002a332a004c009002e006600f819f00aa05b430e861b002a3c0c33a8a070111005e004801f033e01540b6861b0c3a08345998b7d047208cc075819f10a608ba004c0550766007c10d819f02da087c263805503b6004c30d861d041a008400a800100060024824801b099e08444298305068a045a004c01f00aa086c004801714d9002600f80550436087c26380030032011c0cc8a33147224e424d80091349007e017801f0142044200fc061005e3f5400f801500aa043c08880e9013e087c1d98c5d0b3e0004034802b03bd018675e802f803e015400a802f03ee3c0c038800123620ecc015812512ca085433b402f803e00540008055005e076c0308021005a08a48ca80e500d213441134061805e01540ed801f002a00040d1816d0b96207c0428068805f015401783b3005e007c00a80030456105c211801323560184000919500d2133c11340618846105c0f2402f802a01543ad8052803f015400a801f043e08ac0ed80c704821f74350802f00c2014c32c85cb05b205b40f8823c80c3007c11580550765014e000800300a607cc0ef8127094a18540f04053985a20e46a8811d1aa900be350801f018e08ac10f87dd0482005400082430f223f54716811302b2242409689051a4a32545f08bb1015600bc32b401f87a6007c0d4861b0c3a054a00fc3d30352) (ReplayFast.packedGroup 4 0x2e22580090032004c04e85d3000e003c52e800b00b643ac02c80b90ae20cda005c013000e003c52e898b0c22002400c844b155e03cc001800d0a96002a009c0090032112c003833d01f240c406140118f66063c0044007802a001a004c0a9000e00240078003033e02a452e81a68013004c00480f30006003c0cf80a9034e05141e58011057e185c0c3897512c6034453b4009801e000c0cf80a9034e15240d980c5028a002414480230686061c4c0804b12f9004e001800f033e02a40d385490366004c062898b0c220a2429d812a8027004c0018191001e067c05481a70a922b546f982d508960f4c8758df700360c340e1824b03620164037898b16ce007c10f85d301b613e4056401f9316184412581c30fa607a413680ef01b5006e00190eb001e067c05481a71be63d042a481b3040e40740478291021601bc13680090291004e0078003033e02a41e581a6801f000c007857f0346004c15f80b70305004e00785590346183c00981850242062a009c60f001e15fc00d81a3002601e405b805f0f4e011421587cf12aa126c1ee80430b4202f2007c9630346004c4c0828912ae1f540c3897501a2183c24f80490a7a36fc080911b028a04d41a2872d05aa02bc418400d8b1608e409b40098a9600340124007801e0314003801f0042)) (q (ReplayFast.packedGroup 2 0xf2c1e985cd000600040498827204a00cc0024001802a002c003800307a60f2c1dc844f00121ecc0068001000a00740c74001802a002c22787b3001a000c00781b300120cec00089ca801b003400c800901f60cec0fa400d80060054003800f0016297422781b30012231c19e820502c20004008826b03e9) (ReplayFast.packedGroup 0 0x202a40078017034d000600480150032001c005844f0772))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25933 : (runProg 6 (evenMask 217) (s25933,get4 s25933 0) p25933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h56 h64 h76 h84 h90 h98 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u100 (R u98 Z1740 98) 100) 106)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,(R Z5508 u127 127),Z954,Z954⟩,⟨(R u7 Z1984 7),Z7186,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3116⟩,⟨⟨(R u7 Z309 7),Z4439,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z6255 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2319,Z7400,Z2319,Z2319⟩,Z3445⟩,⟨⟨(R Z514 u12 12),(R Z4731 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,Z6813,Z1386,Z1386⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7588 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3670⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,Z6920,Z1633,Z1633⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7779,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4227,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R Z5624 u107 107) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),Z7227,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4532 u102 102) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z6725,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),Z7476,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨Z626,(R (R (R Z4783 u12 12) u76 76) u127 127),Z626,Z626⟩,⟨(R Z1470 u30 30),(R Z6843 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2640,Z7632,Z2640,Z2640⟩,Z3729⟩,⟨⟨Z787,(R Z5030 u114 114),Z787,Z787⟩,⟨(R u1 Z1672 1),Z6969,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2879 56),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5741 u102 102) u114 114),Z1070,Z1070⟩,⟨(R u57 Z2099 57),Z7278,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3339⟩,⟨⟨(R u71 Z363 71),(R Z4614 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6762,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2449 u107 107),Z7515,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3564⟩,⟨⟨Z663,(R (R (R Z4825 u12 12) u76 76) u127 127),Z663,Z663⟩,⟨(R u126 Z1542 126),Z6876,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2662,Z7700,Z2662,Z2662⟩,Z3760⟩,⟨⟨(R u1 Z823 1),(R (R Z5262 u102 102) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z7021,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2946 57),(R (R (R Z4006 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z265,Z4392,Z265,Z265⟩,⟨Z1108,Z5818,Z1108,Z1108⟩,⟨Z2215,Z7338,Z2215,Z2215⟩,Z3386⟩,⟨⟨(R u65 Z418 65),Z4665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6793,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2479 u64 64),Z7549,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3614⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1581,Z6894,Z1581,Z1581⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7751 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3826⟩,⟨⟨(R u26 Z869 26),Z5438,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1872,(R Z7128 u28 28),Z1872,Z1872⟩,(R u57 Z3030 57),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z5536 u102 102) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z7203,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z318 71),(R Z4448 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z6411 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z7412,Z2334,Z2334⟩,Z3451⟩,⟨⟨Z531,(R (R (R Z4740 u12 12) u76 76) u102 102),Z531,Z531⟩,⟨Z1391,Z6818,Z1391,Z1391⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z7593 u28 28),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,Z3677⟩,⟨⟨(R u71 Z749 71),(R Z4931 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z6929,Z1640,Z1640⟩,⟨(R u62 Z2792 62),Z7827,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5638 u114 114),Z1044,Z1044⟩,⟨Z2024,Z7245,Z2024,Z2024⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4550 u102 102) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6733,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2404,Z7486,Z2404,Z2404⟩,Z3515⟩,⟨⟨Z632,(R (R (R Z4804 u12 12) u76 76) u107 107),Z632,Z632⟩,⟨Z1485,(R Z6847 u28 28),Z1485,Z1485⟩,⟨Z2645,(R Z7646 u28 28),Z2645,Z2645⟩,Z3737⟩,⟨⟨Z799,(R (R Z5046 u114 114) u127 127),Z799,Z799⟩,⟨(R Z1787 u36 36),Z6979,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2888 56),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z4345 u114 114),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1082,(R Z5791 u107 107),Z1082,Z1082⟩,⟨(R u106 (R u98 Z2164 98) 106),Z7294,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),Z4623,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6769 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7519,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3572⟩,⟨⟨(R Z676 u30 30),(R (R Z4831 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1555,Z6881,Z1555,Z1555⟩,⟨Z2666,Z7725,Z2666,Z2666⟩,Z3776⟩,⟨⟨(R u65 Z840 65),Z5293,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R u98 Z1855 98) 100),Z7035,(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,(R u121 Z2956 121),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4400 u114 114),Z270,Z270⟩,⟨Z1118,(R Z5831 u127 127),Z1118,Z1118⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z7355 u28 28),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,Z3412⟩,⟨⟨(R u65 Z427 65),(R Z4671 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z6797,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2489,Z7559,Z2489,Z2489⟩,Z3618⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z6898,Z1591,Z1591⟩,⟨(R u117 Z2755 117),(R Z7758 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3830⟩,⟨⟨(R u26 Z881 26),(R (R Z5458 u102 102) u114 114),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u117 Z1911 117),Z7164,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3034 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4119 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z973 20),(R Z5565 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z7211,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z4518 u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z6559 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7434 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4746 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6832,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2620,Z7602,Z2620,Z2620⟩,Z3690⟩,⟨⟨Z773,(R Z4973 u114 114),Z773,Z773⟩,⟨Z1646,(R Z6936 u28 28),Z1646,Z1646⟩,⟨(R u56 Z2831 56),Z7837,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1051,Z1051⟩,⟨(R u56 Z2046 56),(R Z7252 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z4592 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1197 56),Z6750,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2418,Z7496,Z2418,Z2418⟩,Z3522⟩,⟨⟨Z646,(R (R Z4808 u12 12) u76 76),Z646,Z646⟩,⟨(R Z1496 u125 125),Z6864,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2651,(R Z7690 u28 28),Z2651,Z2651⟩,Z3750⟩,⟨⟨(R Z806 u76 76),Z5217,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1797 100),(R Z6992 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R u56 Z2900 56) u64 64),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5800 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2191,Z7309,Z2191,Z2191⟩,Z3373⟩,⟨⟨Z386,Z4643,Z386,Z386⟩,⟨(R u57 Z1254 57),Z6775,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2461,(R Z7526 u28 28),Z2461,Z2461⟩,Z3589⟩,⟨⟨Z683,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z683,Z683⟩,⟨Z1563,Z6885,Z1563,Z1563⟩,⟨(R u56 Z2671 56),(R Z7734 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R (R Z5302 u114 114) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z7050,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,(R u121 Z2963 121),(R (R (R Z4025 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4416,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1125,(R (R Z5842 u114 114) u127 127),Z1125,Z1125⟩,⟨(R u106 (R u100 Z2279 100) 106),Z7378,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3422⟩,⟨⟨Z436,(R Z4687 u114 114),Z436,Z436⟩,⟨Z1372,Z6804,Z1372,Z1372⟩,⟨(R Z2502 u110 110),Z7566,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R (R Z4881 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),Z6905,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u117 Z2764 117),(R Z7762 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3854⟩,⟨⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R Z5480 u107 107) u127 127),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1939,Z7174,Z1939,Z1939⟩,(R (R Z3069 u107 107) u127 127),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4211 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z980 20),(R Z5580 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2012 71),Z7220,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4527 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z6717,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2351 62),(R Z7447 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3473⟩,⟨⟨Z620,(R (R Z4776 u12 12) u76 76),Z620,Z620⟩,⟨Z1447,Z6837,Z1447,Z1447⟩,⟨Z2632,Z7623,Z2632,Z2632⟩,Z3716⟩,⟨⟨(R Z780 u12 12),(R (R Z5006 u102 102) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1654,Z6957,Z1654,Z1654⟩,⟨(R Z2851 u53 53),Z7847,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5733 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7261,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3326⟩,⟨⟨(R u7 Z343 7),(R (R Z4598 u107 107) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z6755,Z1222,Z1222⟩,⟨Z2426,Z7501,Z2426,Z2426⟩,Z3530⟩,⟨⟨Z652,(R (R Z4819 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 Z1530 126),Z6869,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2657,(R Z7694 u28 28),Z2657,Z2657⟩,Z3756⟩,⟨⟨(R Z810 u76 76),(R Z5241 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z7003,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R u57 Z2939 57),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4379 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5806 u107 107) u114 114) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,Z7328,Z2204,Z2204⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R Z4648 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6782,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,(R Z7530 u28 28),Z2472,Z2472⟩,Z3595⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4854 u12 12) u76 76) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1574,Z6889,Z1574,Z1574⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7740 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3822⟩,⟨⟨(R u65 Z856 65),Z5426,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1863 100),Z7068,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u57 Z3020 57),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4427 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5856 u114 114) u127 127),Z1129,Z1129⟩,⟨Z2295,Z7390,Z2295,Z2295⟩,Z3428⟩,⟨⟨(R u106 Z473 106),(R (R Z4692 u114 114) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1378,(R Z6808 u28 28),Z1378,Z1378⟩,⟨Z2507,Z7583,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R (R Z4887 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z6912,Z1614,Z1614⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7766 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3861⟩,⟨⟨(R u20 Z919 20),Z5489,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1949 u34 34),(R Z7178 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4095,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5512 u107 107),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z7192 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3117⟩,⟨⟨(R u7 Z314 7),Z4442,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6359,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2320,Z7405,Z2320,Z2320⟩,Z3446⟩,⟨⟨(R Z515 u12 12),(R (R Z4736 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,Z6814,Z1388,Z1388⟩,⟨(R (R Z2581 u34 34) u58 58),(R Z7590 u28 28),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,Z3671⟩,⟨⟨(R u71 Z745 71),(R (R Z4896 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,(R Z6922 u28 28),Z1635,Z1635⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7791,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4230 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5632 u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2021 71),(R Z7238 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231⟩,⟨⟨(R u71 Z332 71),(R Z4536 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z6729,Z1182,Z1182⟩,⟨(R u62 Z2368 62),Z7481,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨Z628,(R (R Z4799 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1471 u30 30),(R Z6844 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2642,Z7638,Z2642,Z2642⟩,Z3732⟩,⟨⟨Z788,(R Z5036 u114 114),Z788,Z788⟩,⟨(R u1 Z1675 1),(R Z6972 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u56 Z2881 56),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4342,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R (R Z5742 u102 102) u114 114) u127 127),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7284,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3341⟩,⟨⟨(R u71 Z364 71),(R (R Z4618 u107 107) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6764,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7516,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3566⟩,⟨⟨Z665,(R (R (R Z4827 u12 12) u76 76) u102 102),Z665,Z665⟩,⟨(R u126 Z1546 126),Z6877,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2663,Z7715,Z2663,Z2663⟩,Z3762⟩,⟨⟨(R u1 Z825 1),(R (R Z5267 u102 102) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1852 100),Z7023,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u57 Z2947 57),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,Z4394,Z267,Z267⟩,⟨Z1112,Z5821,Z1112,Z1112⟩,⟨Z2242,Z7340,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6794,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2485,Z7550,Z2485,Z2485⟩,Z3615⟩,⟨⟨Z705,(R (R (R (R Z4870 u12 12) u76 76) u107 107) u114 114),Z705,Z705⟩,⟨Z1582,Z6895,Z1582,Z1582⟩,⟨(R u117 Z2746 117),(R Z7752 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3827⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5442 u127 127),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1893,Z7153,Z1893,Z1893⟩,(R u57 Z3031 57),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4115,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),(R (R Z5553 u107 107) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z7204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z319 71),Z4452,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z6455 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z7413 u28 28),Z2336,Z2336⟩,Z3455⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z6822,Z1392,Z1392⟩,⟨(R (R Z2586 u34 34) u58 58),(R Z7594 u28 28),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,Z3679⟩,⟨⟨(R u71 Z751 71),(R Z4936 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z6931,Z1642,Z1642⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7830,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),(R (R Z5642 u114 114) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2030,Z7247,Z2030,Z2030⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4551 u102 102) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),Z6741,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2407,Z7490,Z2407,Z2407⟩,Z3517⟩,⟨⟨Z635,(R (R Z4805 u12 12) u76 76),Z635,Z635⟩,⟨Z1487,Z6849,Z1487,Z1487⟩,⟨Z2646,(R Z7647 u28 28),Z2646,Z2646⟩,Z3738⟩,⟨⟨Z800,(R Z5211 u102 102),Z800,Z800⟩,⟨(R Z1788 u36 36),Z6981,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 Z2890 56),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4347 u114 114),Z194,Z194⟩,⟨Z1086,(R Z5794 u107 107),Z1086,Z1086⟩,⟨(R u106 (R u98 Z2171 98) 106),Z7295,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3355⟩,⟨⟨(R u71 Z368 71),Z4624,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6770,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2454,Z7520,Z2454,Z2454⟩,Z3574⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4832 u12 12) u76 76) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1557,Z6882,Z1557,Z1557⟩,⟨(R u56 Z2667 56),Z7727,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3778⟩,⟨⟨(R u65 Z843 65),(R Z5297 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z7037,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,(R u121 Z2957 121),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨Z271,Z4402,Z271,Z271⟩,⟨Z1121,(R Z5837 u127 127),Z1121,Z1121⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z7357 u28 28),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R Z4672 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z6799,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2498,Z7560,Z2498,Z2498⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R (R Z4876 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,Z6899,Z1600,Z1600⟩,⟨(R u117 Z2757 117),(R Z7759 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3832⟩,⟨⟨(R u26 Z882 26),(R Z5459 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7165,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u121 Z3046 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),(R Z5566 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1998,Z7213,Z1998,Z1998⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z324 71),(R (R Z4519 u102 102) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7442,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R Z545 u107 107),(R (R Z4749 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6834,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2623,Z7613,Z2623,Z2623⟩,Z3691⟩,⟨⟨Z774,(R Z4985 u114 114),Z774,Z774⟩,⟨Z1649,Z6940,Z1649,Z1649⟩,⟨(R u56 Z2833 56),Z7841,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3880⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5725 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2052 u36 36),(R Z7254 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R Z4594 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6751,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2422,Z7497,Z2422,Z2422⟩,Z3524⟩,⟨⟨Z647,(R (R (R Z4812 u12 12) u76 76) u127 127),Z647,Z647⟩,⟨(R Z1497 u125 125),Z6865,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2652,(R Z7691 u28 28),Z2652,Z2652⟩,Z3752⟩,⟨⟨(R Z807 u76 76),(R Z5221 u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z6994 u28 28),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,(R (R u56 Z2903 56) u64 64),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1099,(R (R Z5801 u107 107) u127 127),Z1099,Z1099⟩,⟨Z2194,Z7315,Z2194,Z2194⟩,Z3375⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R u121 Z1274 121),Z6776,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2463,(R Z7527 u28 28),Z2463,Z2463⟩,Z3591⟩,⟨⟨Z689,(R (R (R Z4851 u12 12) u76 76) u102 102),Z689,Z689⟩,⟨Z1564,Z6886,Z1564,Z1564⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7736 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5312 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z7054,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4418 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1126,(R Z5846 u127 127),Z1126,Z1126⟩,⟨(R u106 Z2280 106),Z7380,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3424⟩,⟨⟨Z440,(R Z4688 u114 114),Z440,Z440⟩,⟨Z1373,Z6805,Z1373,Z1373⟩,⟨(R Z2503 u110 110),(R Z7568 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),Z6906,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7763 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3858⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z5481,(R (R (R Z915 u66 66) u90 90) u114 114),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨Z1940,Z7175,Z1940,Z1940⟩,Z3071,(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4220 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),(R Z5601 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2013 71),Z7222,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z328 71),(R Z4528 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z6718,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2356 62),(R Z7448 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3475⟩,⟨⟨Z621,(R (R Z4777 u12 12) u76 76),Z621,Z621⟩,⟨Z1459,Z6838,Z1459,Z1459⟩,⟨Z2634,Z7625,Z2634,Z2634⟩,Z3718⟩,⟨⟨Z782,(R Z5010 u102 102),Z782,Z782⟩,⟨Z1655,Z6960,Z1655,Z1655⟩,⟨(R u117 Z2863 117),Z7849,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5736 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z7262,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u7 Z344 7),(R (R Z4599 u107 107) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z6759,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2429,Z7507,Z2429,Z2429⟩,Z3531⟩,⟨⟨Z653,(R (R (R Z4820 u12 12) u76 76) u114 114),Z653,Z653⟩,⟨(R u126 Z1535 126),Z6870,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2658,(R Z7695 u28 28),Z2658,Z2658⟩,Z3757⟩,⟨⟨Z811,Z5242,Z811,Z811⟩,⟨(R u100 (R u98 Z1848 98) 100),Z7006,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u57 Z2941 57),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5810 u107 107) u127 127),Z1103,Z1103⟩,⟨Z2207,Z7329,Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u1 Z401 1),(R Z4650 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z6783 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2475 u64 64),Z7536,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4857 u12 12) u76 76) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1577,Z6890,Z1577,Z1577⟩,⟨(R u20 Z2681 20),(R Z7748 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3823⟩,⟨⟨Z859,(R Z5430 u127 127),Z859,Z859⟩,⟨(R u100 Z1864 100),Z7069,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u57 Z3021 57),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4434 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5862 u114 114) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,Z7391,Z2310,Z2310⟩,Z3430⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u90 90),Z4704,(R (R (R Z487 u66 66) u76 76) u90 90),(R (R (R Z487 u66 66) u76 76) u90 90)⟩,⟨Z1379,Z6809,Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z7584,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6916,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7767 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3862⟩,⟨⟨(R u20 Z924 20),(R Z5494 u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1950 u34 34),Z7179,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3102,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4097 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5515 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z7193,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z316 7),Z4443,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z6363 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2321,Z7408,Z2321,Z2321⟩,Z3447⟩,⟨⟨(R Z518 u12 12),(R (R Z4737 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,Z6816,Z1389,Z1389⟩,⟨(R Z2582 u58 58),(R Z7591 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3672⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6923,Z1637,Z1637⟩,⟨(R u62 Z2789 62),Z7796,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4231 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5633,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2022 71),Z7239,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4547 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1183 20),Z6731,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2401,Z7483,Z2401,Z2401⟩,Z3509⟩,⟨⟨Z629,(R (R Z4800 u12 12) u76 76),Z629,Z629⟩,⟨(R Z1472 u30 30),(R Z6845 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2643,(R Z7643 u28 28),Z2643,Z2643⟩,Z3733⟩,⟨⟨Z794,Z5037,Z794,Z794⟩,⟨Z1765,Z6973,Z1765,Z1765⟩,(R u56 Z2884 56),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4343,Z141,Z141⟩,⟨Z1077,(R (R Z5746 u102 102) u127 127),Z1077,Z1077⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7287,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3351⟩,⟨⟨(R u71 Z365 71),(R (R Z4619 u107 107) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6765,Z1235,Z1235⟩,⟨(R Z2451 u127 127),Z7517,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3568⟩,⟨⟨Z667,(R (R (R Z4829 u12 12) u76 76) u107 107),Z667,Z667⟩,⟨Z1553,Z6878,Z1553,Z1553⟩,⟨Z2664,Z7717,Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u1 Z827 1),(R Z5286 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1853 100),Z7024,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z268,Z4396,Z268,Z268⟩,⟨Z1114,(R Z5823 u114 114),Z1114,Z1114⟩,⟨Z2248,Z7348,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u65 Z422 65),Z4667,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6795,Z1341,Z1341⟩,⟨Z2487,Z7551,Z2487,Z2487⟩,Z3616⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z6896,Z1584,Z1584⟩,⟨(R u117 Z2748 117),(R Z7753 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3828⟩,⟨⟨(R u20 Z877 20),(R Z5456 u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1894 u53 53),Z7155,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3032 57),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5558 u107 107) u127 127),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z7205 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z4466 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z6495 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,Z7421,Z2339,Z2339⟩,Z3456⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4743 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,(R Z6829 u28 28),Z1393,Z1393⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3684⟩,⟨⟨Z758,(R Z4960 u114 114),Z758,Z758⟩,⟨Z1643,Z6932,Z1643,Z1643⟩,⟨Z2825,Z7831,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1047 u53 53),(R Z5646 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u56 Z2033 56),(R Z7248 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),(R Z4590 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1193 20),Z6744,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2413,(R Z7491 u28 28),Z2413,Z2413⟩,Z3519⟩,⟨⟨Z637,(R (R Z4806 u12 12) u76 76),Z637,Z637⟩,⟨Z1490,Z6853,Z1490,Z1490⟩,⟨Z2647,(R Z7649 u28 28),Z2647,Z2647⟩,Z3739⟩,⟨⟨Z804,(R Z5213 u107 107),Z804,Z804⟩,⟨(R Z1790 u36 36),Z6989,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u56 Z2897 56),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z5796 u107 107) u114 114),Z1088,Z1088⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7297 u28 28),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3359⟩,⟨⟨(R u71 Z369 71),(R Z4627 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z6772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2456,(R Z7522 u28 28),Z2456,Z2456⟩,Z3575⟩,⟨⟨Z679,(R (R Z4836 u12 12) u76 76),Z679,Z679⟩,⟨Z1560,Z6883,Z1560,Z1560⟩,⟨Z2668,Z7729,Z2668,Z2668⟩,Z3780⟩,⟨⟨(R u65 Z845 65),(R Z5298 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z7038,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,(R u121 Z2961 121),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4404,Z287,Z287⟩,⟨Z1123,(R Z5838 u114 114),Z1123,Z1123⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7359 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R Z4674 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z6801,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2500,Z7561,Z2500,Z2500⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u127 127),Z6900,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u117 Z2758 117),(R Z7760 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3833⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5475 u107 107) u114 114),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1927,Z7167,Z1927,Z1927⟩,(R u121 Z3048 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),(R Z5572 u114 114),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z7216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z325 71),(R Z4523 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z6715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7444 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3471⟩,⟨⟨Z599,(R (R (R Z4750 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6835,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2625,Z7614,Z2625,Z2625⟩,Z3692⟩,⟨⟨Z778,(R Z5004 u102 102),Z778,Z778⟩,⟨Z1650,Z6946,Z1650,Z1650⟩,⟨(R u56 Z2834 56),Z7844,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5726 u102 102) u114 114),Z1054,Z1054⟩,⟨(R u100 Z2061 100),(R Z7256 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3321⟩,⟨⟨(R u7 Z341 7),(R Z4595 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z6753,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2423,Z7499,Z2423,Z2423⟩,Z3527⟩,⟨⟨Z649,(R (R Z4813 u12 12) u76 76),Z649,Z649⟩,⟨(R Z1498 u125 125),Z6866,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2655,(R Z7692 u28 28),Z2655,Z2655⟩,Z3753⟩,⟨⟨Z808,(R Z5229 u114 114),Z808,Z808⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z6998 u28 28),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,(R (R u56 Z2904 56) u64 64),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4367 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5802 u107 107) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,Z7316,Z2196,Z2196⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R Z4646 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6779,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2465,(R Z7528 u28 28),Z2465,Z2465⟩,Z3593⟩,⟨⟨Z690,(R (R (R Z4852 u12 12) u76 76) u102 102),Z690,Z690⟩,⟨Z1566,Z6887,Z1566,Z1566⟩,⟨(R u20 Z2675 20),(R Z7737 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3787⟩,⟨⟨(R u65 Z853 65),(R Z5422 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1861 100),Z7055,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z3018,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4419 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,(R Z5852 u127 127),Z1127,Z1127⟩,⟨(R u106 (R u100 Z2282 100) 106),Z7383,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3425⟩,⟨⟨(R u26 Z446 26),(R (R Z4690 u114 114) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1375,Z6806,Z1375,Z1375⟩,⟨(R Z2504 u110 110),(R Z7578 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),Z6908,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7764 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3859⟩,⟨⟨(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R Z5482 u114 114),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114)⟩,⟨(R Z1945 u34 34),Z7176,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R (R Z3092 u58 58) u64 64),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4223,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R Z5602 u102 102) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2016 71),Z7223,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4530 u102 102) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z6719,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2358 62),(R Z7450 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨Z623,(R (R (R Z4778 u12 12) u76 76) u114 114),Z623,Z623⟩,⟨Z1461,(R Z6839 u28 28),Z1461,Z1461⟩,⟨Z2635,Z7627,Z2635,Z2635⟩,Z3725⟩,⟨⟨(R Z783 u12 12),(R (R Z5023 u107 107) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1656,(R Z6961 u28 28),Z1656,Z1656⟩,⟨(R u117 Z2864 117),Z7852,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4337,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5737 u102 102) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),Z7273,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333⟩,⟨⟨(R u71 Z361 71),(R (R Z4600 u107 107) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6760,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2431,(R Z7512 u28 28),Z2431,Z2431⟩,Z3534⟩,⟨⟨Z654,(R (R Z4821 u12 12) u76 76),Z654,Z654⟩,⟨(R u126 Z1536 126),Z6874,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2660,(R Z7696 u28 28),Z2660,Z2660⟩,Z3758⟩,⟨⟨(R u1 Z814 1),Z5245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1849 100),Z7016,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2942 57),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4387 u107 107),Z247,Z247⟩,⟨Z1105,(R (R Z5816 u107 107) u127 127),Z1105,Z1105⟩,⟨Z2210,(R Z7333 u28 28),Z2210,Z2210⟩,Z3384⟩,⟨⟨Z410,(R Z4651 u114 114),Z410,Z410⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6788,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2477 u64 64),Z7547,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨(R Z702 u110 110),(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1579,(R Z6891 u28 28),Z1579,Z1579⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7749 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3824⟩,⟨⟨Z864,(R Z5434 u107 107),Z864,Z864⟩,⟨(R u100 Z1869 100),(R Z7072 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u57 Z3022 57),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4435 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1135 7),Z6011,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2316,Z7392,Z2316,Z2316⟩,Z3441⟩,⟨⟨Z493,(R Z4706 u127 127),Z493,Z493⟩,⟨Z1384,Z6811,Z1384,Z1384⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7586,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6918,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2772,(R Z7768 u28 28),Z2772,Z2772⟩,Z3863⟩,⟨⟨(R u20 Z926 20),(R (R Z5498 u114 114) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,Z7183,Z1977,Z1977⟩,Z3106,(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4099 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z5516,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z7202,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4447 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z6395,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z7409,Z2332,Z2332⟩,Z3449⟩,⟨⟨Z519,(R (R Z4738 u12 12) u76 76),Z519,Z519⟩,⟨Z1390,Z6817,Z1390,Z1390⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7592 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3675⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z6926,Z1638,Z1638⟩,⟨(R u62 Z2790 62),Z7824,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4232 u114 114),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1023,(R Z5637 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z7241,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3233 u64 64)⟩,⟨⟨Z334,(R Z4548 u102 102),Z334,Z334⟩,⟨Z1184,Z6732,Z1184,Z1184⟩,⟨Z2402,Z7484,Z2402,Z2402⟩,Z3512⟩,⟨⟨Z631,(R (R (R Z4802 u12 12) u76 76) u102 102),Z631,Z631⟩,⟨Z1484,(R Z6846 u28 28),Z1484,Z1484⟩,⟨Z2644,(R Z7645 u28 28),Z2644,Z2644⟩,Z3735⟩,⟨⟨Z798,Z5040,Z798,Z798⟩,⟨Z1776,Z6976,Z1776,Z1776⟩,(R u56 Z2885 56),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4344,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1079,(R (R Z5790 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7293,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R (R Z4620 u107 107) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6766,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7518,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3570⟩,⟨⟨Z670,(R (R Z4830 u12 12) u76 76),Z670,Z670⟩,⟨Z1554,Z6879,Z1554,Z1554⟩,⟨Z2665,Z7724,Z2665,Z2665⟩,Z3775⟩,⟨⟨(R u1 Z828 1),(R Z5292 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1854 100),Z7026,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z2955 121),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4399 u114 114),Z269,Z269⟩,⟨Z1115,(R (R Z5827 u114 114) u127 127),Z1115,Z1115⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7353 u28 28),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3405⟩,⟨⟨(R u65 Z424 65),(R Z4670 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z6796 u28 28),Z1358,Z1358⟩,⟨Z2488,Z7558,Z2488,Z2488⟩,Z3617⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z6897,Z1590,Z1590⟩,⟨(R u117 Z2749 117),(R Z7756 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5457 u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1897 u53 53),Z7163,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3033 57),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4118 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),(R Z5560 u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z7210,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z321 71),(R Z4467 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z6555 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7424 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3458⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,Z6830,Z1427,Z1427⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3689⟩,⟨⟨Z772,Z4961,Z772,Z772⟩,⟨Z1644,Z6933,Z1644,Z1644⟩,⟨(R u56 Z2830 56),Z7833,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4251 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R (R Z5718 u102 102) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2044 56),(R Z7250 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z338 7),(R Z4591 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6748,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2415,Z7494,Z2415,Z2415⟩,Z3521⟩,⟨⟨Z644,(R (R (R Z4807 u12 12) u76 76) u114 114),Z644,Z644⟩,⟨(R Z1495 u125 125),Z6863,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2649,(R Z7688 u28 28),Z2649,Z2649⟩,Z3741⟩,⟨⟨(R Z805 u76 76),(R Z5216 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,Z6990,Z1791,Z1791⟩,(R (R u56 Z2899 56) u64 64),(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5797 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7298,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3372⟩,⟨⟨(R u71 Z370 71),Z4641,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z6774,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2459,(R Z7524 u28 28),Z2459,Z2459⟩,Z3579⟩,⟨⟨Z680,(R (R (R Z4837 u12 12) u76 76) u127 127),Z680,Z680⟩,⟨Z1562,Z6884,Z1562,Z1562⟩,⟨(R u20 Z2670 20),Z7730,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3783⟩,⟨⟨(R u65 Z847 65),(R Z5301 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z7048,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,(R u121 Z2962 121),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4415,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1124,(R Z5841 u114 114),Z1124,Z1124⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z7365,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,Z3420⟩,⟨⟨(R u65 Z431 65),(R Z4676 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z6802,Z1369,Z1369⟩,⟨(R Z2501 u110 110),Z7564,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R (R Z4878 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u127 127),Z6903,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u117 Z2761 117),(R Z7761 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3837⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u114 114),(R Z5479 u107 107),(R (R (R Z913 u66 66) u84 84) u114 114),(R (R (R Z913 u66 66) u84 84) u114 114)⟩,⟨Z1928,Z7173,Z1928,Z1928⟩,(R u121 Z3059 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4203,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z977 20),(R (R Z5576 u114 114) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2010 71),(R Z7217 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z326 71),(R Z4524 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z6716,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2347 u125 125),(R Z7446 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨Z609,(R (R Z4771 u12 12) u76 76),Z609,Z609⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6836,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2629,Z7615,Z2629,Z2629⟩,Z3696⟩,⟨⟨(R Z779 u12 12),(R Z5005 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1652,Z6948,Z1652,Z1652⟩,⟨Z2842,Z7846,Z2842,Z2842⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4328 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5732 u102 102) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z2074 100),Z7258,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3323⟩,⟨⟨(R u7 Z342 7),(R Z4596 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z6754 u28 28),Z1210,Z1210⟩,⟨Z2425,Z7500,Z2425,Z2425⟩,Z3528⟩,⟨⟨Z651,(R (R (R Z4815 u12 12) u76 76) u102 102),Z651,Z651⟩,⟨(R Z1499 u125 125),Z6867,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2656,(R Z7693 u28 28),Z2656,Z2656⟩,Z3754⟩,⟨⟨(R Z809 u76 76),(R Z5238 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z7002,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,(R u57 Z2938 57),(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5805 u107 107) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z7322 u28 28),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R Z4647 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6780,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2469,(R Z7529 u28 28),Z2469,Z2469⟩,Z3594⟩,⟨⟨Z692,(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114),Z692,Z692⟩,⟨Z1569,Z6888,Z1569,Z1569⟩,⟨(R u56 Z2677 56),(R Z7738 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R Z5425 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),(R Z7058 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u57 Z3019 57),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4420 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R Z5855 u114 114),Z1128,Z1128⟩,⟨(R u100 Z2285 100),Z7389,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3427⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4691 u114 114) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1376,Z6807,Z1376,Z1376⟩,⟨(R Z2506 u110 110),Z7581,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z4884 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z6911,Z1606,Z1606⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7765 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3860⟩,⟨⟨Z917,(R Z5488 u114 114),Z917,Z917⟩,⟨Z1948,Z7177,Z1948,Z1948⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),(R (R Z5607 u102 102) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2018 71),Z7224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4531 u102 102) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6720,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2362 62),Z7475,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3501⟩,⟨⟨Z625,(R (R Z4782 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1469 u30 30),(R Z6841 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2637,Z7630,Z2637,Z2637⟩,Z3727⟩,⟨⟨(R Z784 u12 12),Z5029,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1658,Z6968,Z1658,Z1658⟩,(R (R Z2876 u120 120) u127 127),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4339,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z5738 u102 102) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2097 57),Z7275,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R Z4602 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6761,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7513,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3563⟩,⟨⟨Z657,(R (R Z4824 u12 12) u76 76),Z657,Z657⟩,⟨(R u126 Z1541 126),Z6875,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2661,Z7698,Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u1 Z817 1),(R Z5246 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1850 100),Z7019,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z2944 57),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨Z263,Z4391,Z263,Z263⟩,⟨Z1106,(R Z5817 u114 114),Z1106,Z1106⟩,⟨Z2212,Z7334,Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6791,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2478 u64 64),Z7548,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3613⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1580,Z6892,Z1580,Z1580⟩,⟨(R u100 Z2700 100),(R Z7750 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3825⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5437 u114 114),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R u57 Z3029 57),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4437,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z6195 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2318,Z7398,Z2318,Z2318⟩,Z3443⟩,⟨⟨Z506,(R Z4708 u127 127),Z506,Z506⟩,⟨Z1385,Z6812,Z1385,Z1385⟩,⟨(R u121 Z2548 121),Z7587,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6919,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7778,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3864⟩,⟨⟨Z943,(R Z5502 u127 127),Z943,Z943⟩,⟨(R u7 Z1981 7),Z7184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3115,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25933 ok25933)
