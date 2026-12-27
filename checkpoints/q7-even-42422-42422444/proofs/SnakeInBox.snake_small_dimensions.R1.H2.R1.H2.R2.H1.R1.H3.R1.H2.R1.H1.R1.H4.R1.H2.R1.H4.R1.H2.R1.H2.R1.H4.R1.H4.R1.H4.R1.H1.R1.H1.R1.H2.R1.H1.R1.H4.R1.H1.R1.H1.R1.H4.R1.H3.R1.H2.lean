import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 1117015863360159840) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044953874766004360) (lf 828747003226963980) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1941613) (lf 1044946177512521798) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 9328607272) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651596) (lf 7896071249239915102252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569875) (lf 855775198732140566) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 1204243) (lf 125351036928011) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 1026938369496236090) (lf 12416606373) (lf 12416606373)) (node (lf 2040025) (lf 8781532969282489057306) (lf 2040025) (lf 2040025)) (lf 3260681)) (node (node (lf 14564139157) (lf 1080989263955099748) (lf 14564139157) (lf 14564139157)) (node (lf 141300197630113) (lf 765696606900404250) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332287299617) (lf 972878685991010346) (lf 53332287299617) (lf 53332287299617)) (lf 3522875))) (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1080963973643681832) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285802479684) (lf 828755799320117260) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 1648379043718479918)) (node (node (lf 139275) (lf 819749693805658123) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 8855419034664868462636) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1071961174986047510) (lf 1761367) (lf 1761367)) (lf 1693419988264583256)) (node (node (lf 1243039678052057092) (lf 981890277923356683) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 8855392024062220468288) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253801626) (lf 7305703374689027883040) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211543)) (node (node (lf 120407060603027) (lf 131951865233448) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 855771899257683976) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 909831590145245232) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 10470088744) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 1116998268757737512) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448519) (lf 1044943974596919308) (lf 14027448519) (lf 14027448519)) (lf 141303419363505)) (node (node (lf 1302667) (lf 1026915282369413164) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8265006136212335362102) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 8781650060673777647638) (lf 135804653068439) (lf 135804653068439)) (lf 2105581)) (node (node (lf 14295474325) (lf 1026937269984591883) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8265105231896812109908) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7674755349754201849888) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 990879889489035404) (lf 1026920781068402742) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 972881982244192264) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847529) (lf 15570813112) (lf 16577847529) (lf 16577847529)) (lf 3490135))) (node (node (node (lf 188423) (lf 117658214293590) (lf 188423) (lf 188423)) (node (lf 1333091880732491784) (lf 1117015860944044072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101206673) (lf 909831588266197012) (lf 15101206673) (lf 15101206673)) (lf 958547)) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 9150611981338590085174) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622509781) (lf 1044928582373425178) (lf 123709622509781) (lf 123709622509781)) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 1008926169741606923) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935485086) (lf 8855446079352376918102) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162959) (lf 1044931881713664038) (lf 123710025162959) (lf 123710025162959)) (lf 3440941)) (node (node (lf 14966579351) (lf 1116998271174115392) (lf 14966579351) (lf 14966579351)) (node (lf 15637995657) (lf 7674512144379207122956) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 972886383914582086) (lf 16712016101) (lf 16712016101)) (lf 3408225)))) (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 94561892663336) (lf 15101075617) (lf 15101075617)) (node (lf 14698537163) (lf 7674539165976971395084) (lf 14698537163) (lf 14698537163)) (node (lf 893029) (lf 8781587036667273412678) (lf 893029) (lf 893029))) (node (node (lf 1269899) (lf 117656804573224) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995510293) (lf 104465953898518) (lf 51132995510293) (lf 51132995510293)) (lf 974935)) (node (node (lf 10134659219) (lf 131950724382778) (lf 10134659219) (lf 10134659219)) (node (lf 12349489316) (lf 1080983764853276730) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625000986) (lf 7969903251635556663322) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195149)) (node (node (lf 14564139145) (lf 1117018061242564708) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231053472) (lf 909815093511405600) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212121) (lf 7305793452179133595690) (lf 123710025212121) (lf 123710025212121)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 55528088969251) (lf 117653516009512) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695823) (lf 828759097855049740) (lf 1695823) (lf 1695823)) (lf 1958095)) (node (node (lf 90119) (lf 864785690750451723) (lf 90119) (lf 90119)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1044942875756363798) (lf 52232641372183) (lf 52232641372183)) (lf 141303956185305)) (node (node (lf 14295408787) (lf 1026926277217255488) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 8412679173491640680512) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 891813892027105312) (lf 6510321755) (lf 6510321755)) (lf 3326231)) (node (node (lf 981870491076804746) (lf 864785696924631084) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369543875) (lf 1044925282630533128) (lf 15369543875) (lf 15369543875)) (node (lf 6778806339) (lf 7674737344151785357360) (lf 6778806339) (lf 6778806339)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 100066028216374) (lf 9463472261) (lf 9463472261)) (node (lf 10846928731713944436742) (lf 1080980466318344232) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14966972619) (lf 8781587004781436207116) (lf 14966972619) (lf 14966972619)) (lf 132507057660081)) (node (node (lf 1433735) (lf 1116987273641295883) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 8412670160794827784246) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 7305631313796454940698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640652382)) (node (node (lf 47832446984211) (lf 1117009263874179083) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414163272303001642) (lf 8265123246295321624660) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338135) (lf 828753601907441700) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 6375612447) (lf 116558702215226) (lf 6375612447) (lf 6375612447)) (node (lf 1761479) (lf 5534689831825006821388) (lf 1761479) (lf 1761479)) (node (lf 16577798311) (lf 127556503666756) (lf 16577798311) (lf 16577798311)) (lf 3359067))) (node (node (node (lf 1237127) (lf 125354795368459) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 7822239236948668891180) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 1044949472692011028) (lf 5839167571) (lf 5839167571)) (lf 974899)) (node (node (lf 5436219409) (lf 1116992771199516683) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880044) (lf 981890277923356730) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272279) (lf 7969786158045244817434) (lf 15101272279) (lf 15101272279)) (lf 3260675)) (node (node (lf 14563860629) (lf 1080983764853276683) (lf 14563860629) (lf 14563860629)) (node (lf 35738221944865) (lf 9150666042126304673878) (lf 35738221944865) (lf 35738221944865)) (node (lf 1008928926708973774) (lf 909828290939273254) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211569)) (node (node (lf 53330676293649) (lf 1026937273742819412) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638143173) (lf 8781316788803793485836) (lf 15638143173) (lf 15638143173)) (node (lf 2040041) (lf 999913479236993104) (lf 2040041) (lf 2040041)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 981879282806915112) (lf 2617548835) (lf 2617548835)) (node (lf 5436432397) (lf 855771899526119436) (lf 5436432397) (lf 5436432397)) (node (lf 1941733) (lf 8781587038866296668234) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 125353386082344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 936849887629803542) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130775)) (node (node (lf 10403111059) (lf 954868683179196480) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1117015860944044090) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 8781587012478017601562) (lf 122610379350219) (lf 122610379350219)) (lf 3244303)) (node (node (lf 972878684649324680) (lf 94568469332008) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 111063426048074) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 1044949474168406058) (lf 123710025179297) (lf 123710025179297)) (lf 3162439))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 131948912001064) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 972878683977744396) (lf 7449747535) (lf 7449747535)) (lf 62129856716849)) (node (node (lf 647199) (lf 963864884028997643) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 954863182198292534) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 7674755344256643710998) (lf 135804653084887) (lf 135804653084887)) (lf 1153058410315186360)) (node (node (lf 10537312389) (lf 1116998269764829248) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 8855419045659984740416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 936853186835775520) (lf 794717) (lf 794717)) (lf 3277083)) (node (node (lf 86322065875085) (lf 1026915283510263852) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 828759097586614280) (lf 15369543813) (lf 15369543813)) (node (lf 13134604257418382426148) (lf 8191291214212866113584) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 10470121530) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1080981565829988392) (lf 12282355879) (lf 12282355879)) (node (lf 16040845519) (lf 7453178241490100633620) (lf 16040845519) (lf 16040845519)) (lf 141303419117745)) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 9150548930943806783542) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 6494019610548032061466) (lf 1777753) (lf 1777753)) (lf 17249018097)) (node (node (lf 10256777044238822162438) (lf 1008923973335646294) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575931) (lf 8855446078252865290324) (lf 4362575931) (lf 4362575931)) (node (lf 6376087639) (lf 1044931881579446308) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 10805829787) (lf 125354795368506) (lf 10805829787) (lf 10805829787)) (node (lf 14564253893) (lf 6124985642184786214924) (lf 14564253893) (lf 14564253893)) (node (lf 16040648871) (lf 999910180299456586) (lf 16040648871) (lf 16040648871)) (lf 3490139))) (node (node (node (lf 9740061023700435124228) (lf 131951865454704) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 8855256905078282829868) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 6493974572352735019030) (lf 14430150867) (lf 14430150867)) (lf 13651122103079349665842)) (node (node (lf 14026940557) (lf 116553870163979) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863632) (lf 1116998268757737530) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 936849887898239002) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 12416376969) (lf 1026943869403299936) (lf 12416376969) (lf 12416376969)) (node (lf 1441187618913386528) (lf 9150612001129799385178) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926440472734) (lf 127555698212902) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408183)) (node (node (lf 10625756967207516225552) (lf 1008923974744932438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564335753) (lf 855766401967898636) (lf 14564335753) (lf 14564335753)) (node (lf 16712081641) (lf 7674737355146901635140) (lf 16712081641) (lf 16712081641)) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 6241787917) (lf 7674566187574735667212) (lf 6241787917) (lf 6241787917)) (node (lf 15906676909) (lf 8781623070961850581072) (lf 15906676909) (lf 15906676909))) (node (node (lf 702640716170477700) (lf 131950724382760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062946280693907620) (lf 8855401020266358947884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 891817189890899990) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577650871)) (node (node (lf 14161240211) (lf 963875882433953856) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 7896161332227578953792) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 855775199403229216) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 10404224882845061103626) (lf 116558702215208) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 855766401699463176) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 999900284157935664) (lf 123709622460577) (lf 123709622460577)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 981890277923356712) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 909831587729326092) (lf 6375989319) (lf 6375989319)) (lf 1657386792527724592)) (node (node (lf 1187975) (lf 1008900883591462956) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1116992771199549494) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 7969930271034297679894) (lf 122609976631447) (lf 122609976631447)) (lf 893021)) (node (node (lf 14295408773) (lf 981901273039798283) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 9150593972437638709312) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 1071961175657136160) (lf 14832853149) (lf 14832853149)) (lf 3244321)) (node (node (lf 720662262378037388) (lf 864791194482769974) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 936849886690279432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 129757943210180) (lf 108864403341382) (lf 129757943210180) (lf 129757943210180)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 116558702215179) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1080983764853276712) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771728) (lf 855780696156143636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9445818464107209818288)) (node (node (lf 2214731789) (lf 981884783385329718) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 8412724203990356328502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 7305676349792728727578) (lf 66526963769429) (lf 66526963769429)) (lf 17248952513)) (node (node (lf 12282224791) (lf 1080981567373705302) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 8265123247394833252438) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376054815) (lf 127555698196516) (lf 6376054815) (lf 6376054815)) (lf 3309867)) (node (node (lf 10671579287) (lf 963875883843240000) (lf 10671579287) (lf 10671579287)) (node (lf 15638077639) (lf 855765302456254476) (lf 15638077639) (lf 15638077639)) (node (lf 130857454583974) (lf 127557845844056) (lf 130857454583974) (lf 130857454583974)) (lf 3244383))) (node (node (node (lf 1122437) (lf 136349911965816) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 7969714098252183502870) (lf 14698602707) (lf 14698602707)) (lf 16510501042)) (node (node (lf 11879587985) (lf 119852807700491) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1026937269984591930) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 909831588668850202) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 12416458901) (lf 1080987063388209163) (lf 12416458901) (lf 12416458901)) (node (lf 141300197744817) (lf 9150666047623862812768) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 127556100866086) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 10805813393) (lf 1026940572277702746) (lf 10805813393) (lf 10805813393)) (node (lf 972891882010476680) (lf 8191029985643268849676) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15973843146) (lf 8781587035567761784900) (lf 15973843146) (lf 15973843146)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 1080989265364385892) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 855768600991186956) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 8781560015069509140550) (lf 7584194661) (lf 7584194661))) (node (node (lf 352267) (lf 105562176487464) (lf 352267) (lf 352267)) (node (lf 90673421238057828838834188) (lf 8043645201829859950636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043744303020015894674) (lf 855780696290361366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351)) (node (node (lf 1543675923) (lf 125353654517818) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 1117010363385823290) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 7453376403172240179226) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 12416458889) (lf 1080989262411497483) (lf 12416458889) (lf 12416458889)) (node (lf 869299194036617376) (lf 909811794976522266) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517712) (lf 127555698245674) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1116992771199516712) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802479628) (lf 855777397084340236) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1974511)) (node (node (lf 253969) (lf 819749699509993516) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 7453367393773962166294) (lf 52232775721031) (lf 52232775721031)) (lf 206716307144792)) (node (node (lf 1243039678052057092) (lf 981890281211904064) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 990912328639266970) (lf 8191147090228696973344) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227927)) (node (node (lf 120407194820755) (lf 136349911810088) (lf 120407194820755) (lf 120407194820755)) (node (lf 6778691653) (lf 1044923083607244808) (lf 6778691653) (lf 6778691653)) (node (lf 9445746397716005126304) (lf 972881984928546864) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440973))) (node (node (node (lf 2483134469) (lf 10469310475) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 963886874261880872) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966989007) (lf 8781541968785162420236) (lf 14966989007) (lf 14966989007)) (lf 132507191877809)) (node (node (lf 1433739) (lf 1080958477629521964) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8412580088802280210486) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 6272613645666841002010) (lf 135804116066455) (lf 135804116066455)) (lf 2105565)) (node (node (lf 14295408773) (lf 1026937272601968724) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 8412679184486756958292) (lf 1581241) (lf 1581241)) (node (lf 53332690034775) (lf 8781559994178788212768) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 1302559) (lf 1080963976596946998) (lf 1302559) (lf 1302559)) (node (lf 14430036163) (lf 999903580008464392) (lf 14430036163) (lf 14430036163)) (node (lf 16040927431) (lf 130854635896942) (lf 16040927431) (lf 16040927431)) (lf 3178841))) (node (node (node (lf 319495) (lf 119857237147659) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1080989262411497512) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 127556100718612) (lf 16174948497) (lf 16174948497)) (lf 958515)) (node (node (lf 5435957257) (lf 1026920777309929483) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384981) (lf 8781415875692177211418) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 10805764245) (lf 1008926172627337306) (lf 10805764245) (lf 10805764245)) (node (lf 864796144030826654) (lf 9150593984532266614870) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 104465954029606) (lf 123710025162911) (lf 123710025162911)) (lf 3457325)) (node (node (lf 14966841503) (lf 963886878959517780) (lf 14966841503) (lf 14966841503)) (node (lf 14564335813) (lf 7969660049559096819724) (lf 14564335813) (lf 14564335813)) (node (lf 1908965) (lf 999907981678854214) (lf 1908965) (lf 1908965)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 864785690750451752) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 8191048000041778364428) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1044953874094030918) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 882806692101259286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974903)) (node (node (lf 10403094675) (lf 136348502523962) (lf 10403094675) (lf 10403094675)) (node (lf 12349489300) (lf 1117012562409111610) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955624935450) (lf 7969930273233320935450) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244301)) (node (node (lf 828750302433935496) (lf 1117024658043895920) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027619828400288) (lf 101166210785318) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212113) (lf 7674737340853250474026) (lf 123710025212113) (lf 123710025212113)) (lf 3506497))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 119852807700520) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 7305703363693911605260) (lf 5436465227) (lf 5436465227)) (lf 1958063)) (node (node (lf 253963) (lf 954857688062918700) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 8855464070661142249516) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 7453376400973216923670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956185273)) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 8855401031261475225664) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 127555698163744) (lf 6241869909) (lf 6241869909)) (lf 3162395)) (node (node (lf 981871590588432522) (lf 954857689472204844) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 828753600028393480) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 7969885249331675054128) (lf 6778806307) (lf 6778806307)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 100066028249142) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012546469894) (lf 1117009263874179112) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16040714443) (lf 8781623033578455236620) (lf 16040714443) (lf 16040714443)) (lf 141303419314385)) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 7674566195271317061658) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636552814)) (node (node (lf 47832447049751) (lf 1117009265149542484) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414163272303001626) (lf 8412697198885266473044) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690001951) (lf 1044926384021225508) (lf 53332690001951) (lf 53332690001951)) (lf 3408169)) (node (node (lf 2080595991) (lf 117658213859386) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 5682263784414951669772) (lf 14430036163) (lf 14430036163)) (node (lf 15637995687) (lf 972886383511928902) (lf 15637995687) (lf 15637995687)) (lf 3391835))) (node (node (node (lf 1368199) (lf 125354795688036) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 8043600165833586163756) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 828747003898052630) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 9731940489) (lf 105557411708939) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 1008911876090232890) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 8191147086930162090010) (lf 16711885015) (lf 16711885015)) (lf 3285391)) (node (node (lf 10805764233) (lf 1117012563415990362) (lf 10805764233) (lf 10805764233)) (node (lf 175926223011888) (lf 8412724223781565628506) (lf 175926223011888) (lf 175926223011888)) (node (lf 8265145767599913156766) (lf 936849888703545382) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244337)) (node (node (lf 1297071879269629968) (lf 1080980469271363668) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14564237449) (lf 5903633720499123699724) (lf 14564237449) (lf 14564237449)) (node (lf 136905372803301) (lf 127557309022288) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 5033730061) (lf 7231844329804901122060) (lf 5033730061) (lf 5033730061)) (node (lf 1941677) (lf 1044953874362466378) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 125351036780555) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 972878684648833046) (lf 119311307530437) (lf 119311307530437)) (lf 16712130743)) (node (node (lf 12013723795) (lf 954868679756480523) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362289702) (lf 1080989262411497530) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 121510733373595) (lf 1044953871141240858) (lf 121510733373595) (lf 121510733373595)) (lf 3260687)) (node (node (lf 972878685320429704) (lf 100066027552808) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033746499) (lf 5460866824533992112136) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 104465954111536) (lf 141302345490641) (lf 141302345490641)) (lf 3211591))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 136347495383080) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 999900281742016524) (lf 5302214727) (lf 5302214727)) (lf 1657386792662171728)) (node (node (lf 647215) (lf 981879282806915079) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 981884780365168694) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 7969903249436533407766) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315055288)) (node (node (lf 1286293) (lf 1116998268757737483) (lf 1286293) (lf 1286293)) (node (lf 9076626847213796245654) (lf 9150566950839874437184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 972881983854805024) (lf 761941) (lf 761941)) (lf 3326235)) (node (node (lf 121506572230797) (lf 1080958479038808108) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 1044931879700398088) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 1044949474571059248) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 105563586355264) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 1117010363385823272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 7674539170375017906196) (lf 1712209) (lf 1712209)) (lf 9445818464107210014928)) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 8412697182392592056374) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 828755800259641370) (lf 53332287348821) (lf 53332287348821)) (lf 17249018081)) (node (node (lf 10256777044239291965446) (lf 1008923970718318603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 9150593983432754987092) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 104465954013220) (lf 6376087631) (lf 6376087631)) (lf 3195179)) (node (node (lf 10805829783) (lf 131951865233466) (lf 10805829783) (lf 10805829783)) (node (lf 15637995717) (lf 6272559594774731063308) (lf 15637995717) (lf 15637995717)) (node (lf 16577519783) (lf 127556906319946) (lf 16577519783) (lf 16577519783)) (lf 3539291))) (node (node (node (lf 1188959098322862084) (lf 136349911810055) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 828750302432985110) (lf 14698586323) (lf 14698586323)) (lf 2023635)) (node (node (lf 10805715081) (lf 116557561364538) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 963886874261880890) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 972878684917268506) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 14563860617) (lf 1026943867054456843) (lf 14563860617) (lf 14563860617)) (node (lf 106115691389105) (lf 9150666044325327929434) (lf 106115691389105) (lf 106115691389105)) (node (lf 1004422578034032798) (lf 1071957877524906022) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424567)) (node (node (lf 10805829789) (lf 1026938373254447190) (lf 10805829789) (lf 10805829789)) (node (lf 15638077577) (lf 7231799293808627335180) (lf 15638077577) (lf 15638077577)) (node (lf 16040960203) (lf 8781541999571487998020) (lf 16040960203) (lf 16040960203)) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 100059450884136) (lf 11476967587) (lf 11476967587)) (node (lf 7315529741) (lf 7969714092754625363980) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 8781650092559614853200) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972894631594852500) (lf 972881983183716374) (lf 972894631594852500) (lf 972894631594852500)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 963875879145439243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8043735284817523802176) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 7674593220167616217120) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 10404368998033136959498) (lf 119857237147688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 6272586614173472079880) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 127555698294832) (lf 141302345375905) (lf 141302345375905)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 1008911876090232872) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 972881982512627724) (lf 7449731143) (lf 7449731143)) (lf 132507192074449)) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 7822284278442500816950) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 8191291199919214952470) (lf 118211661586583) (lf 118211661586583)) (lf 892989)) (node (node (lf 1745045) (lf 1008922873824018516) (lf 1745045) (lf 1745045)) (node (lf 16711622839) (lf 9150611986836148224064) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 7453367399271520305184) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 954863187030343734) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468216364241534982) (lf 972878683709308936) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 129757943210148) (lf 114361961480272) (lf 129757943210148) (lf 129757943210148)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 116558702665812) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1117012562409111592) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206735) (lf 7305703368091958116372) (lf 15101206735) (lf 15101206735)) (lf 9445818464106941382832)) (node (node (lf 3288473613) (lf 981884780365135883) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 8855446061760190873654) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1549291054346977364) (lf 7674611231267590848538) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 17248821441)) (node (node (lf 14429708439) (lf 1080981565829988363) (lf 14429708439) (lf 14429708439)) (node (lf 864796144030826654) (lf 8412697199984778100822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 127556100849700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 12819095707) (lf 981890282352754752) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 7231790286609372577804) (lf 14027382921) (lf 14027382921)) (node (lf 135255501095078) (lf 1071975470918910040) (lf 135255501095078) (lf 135255501095078)) (lf 3277151))) (node (node (node (lf 1187977) (lf 94567060045864) (lf 1187977) (lf 1187977)) (node (lf 90671650296583557193433100) (lf 1080958476085575724) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134467) (lf 8191075027137100775446) (lf 14430134467) (lf 14430134467)) (lf 991349)) (node (node (lf 14027071633) (lf 119856096297018) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 1080980466318344250) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 936853186433122330) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 14563942549) (lf 1117015860944044039) (lf 14563942549) (lf 14563942549)) (node (lf 141300197744801) (lf 9150666049822886068324) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018337) (lf 828759099868315690) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 12953329821) (lf 1080983767806247002) (lf 12953329821) (lf 12953329821)) (node (lf 1044949476048404616) (lf 1044917586317459468) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15973843114) (lf 8781623064364780814404) (lf 15973843114) (lf 15973843114)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 1117018062383415396) (lf 12953329809) (lf 12953329809)) (node (lf 6107553867) (lf 7305604284502109274124) (lf 6107553867) (lf 6107553867)) (node (lf 925805) (lf 8191291226307494019142) (lf 925805) (lf 925805))) (node (node (lf 614411) (lf 105557411561483) (lf 614411) (lf 614411)) (node (lf 90673421238059478307602444) (lf 8265006130714777223212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 7674638250666331865110) (lf 1744981) (lf 1744981)) (lf 8121147479)) (node (node (lf 1812111379) (lf 131950455947322) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 1008926169741606970) (lf 12013838485) (lf 12013838485)) (node (lf 52232909840411) (lf 8781541976481743814682) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 14563942537) (lf 1117018060974129252) (lf 14563942537) (lf 14563942537)) (node (lf 1153027620231119024) (lf 936833392740794394) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517664) (lf 1071957877793341482) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375425))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 801734203301724323) (lf 105557411708968) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12249124504285399777292) (lf 7305676342096147333132) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 16175194319)) (node (node (lf 385041) (lf 94561892663307) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 7674728322658879438870) (lf 52232775720983) (lf 52232775720983)) (lf 141303956299993)) (node (node (lf 151738241949700) (lf 1008911878707740736) (lf 151738241949700) (lf 151738241949700)) (node (lf 100617327796375) (lf 8043744292016778559552) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 1044931881311010848) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277079)) (node (node (lf 711654513434574986) (lf 819749700650844204) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 828752500516749320) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397715736690848) (lf 127556100948016) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 94568469331979) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 7969930265536739541004) (lf 16040730831) (lf 16040730831)) (lf 132507057856721)) (node (node (lf 1695883) (lf 1080958476085461003) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 9150449851752004452406) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571270) (lf 6493974574551758274586) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1941725)) (node (node (lf 1237015) (lf 1080980467862077524) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8855401042256591503444) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 8191291205416773091360) (lf 6510338139) (lf 6510338139)) (lf 3260711)) (node (node (lf 2214846491) (lf 1116992773615976502) (lf 2214846491) (lf 2214846491)) (node (lf 1630403) (lf 127556100620296) (lf 1630403) (lf 1630403)) (node (lf 16040927399) (lf 972885284000301124) (lf 16040927399) (lf 16040927399)) (lf 3227993))) (node (node (node (lf 581639) (lf 119857237549146) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1117018059967332392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1080987069898670224) (lf 7674728321559367811092) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 974947)) (node (node (lf 3288604689) (lf 1080963973643681803) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 954868679756480570) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 7305703371390492999706) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 10134659209) (lf 1026940568519524359) (lf 10134659209) (lf 10134659209)) (node (lf 105015575691422) (lf 8855464093750886432854) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 882806693175001126) (lf 122610245099727) (lf 122610245099727)) (lf 3522861)) (node (node (lf 1318945) (lf 981901277469032532) (lf 1318945) (lf 1318945)) (node (lf 15638077637) (lf 8191020978444014092300) (lf 15638077637) (lf 15638077637)) (node (lf 16712081641) (lf 127556637933638) (lf 16712081641) (lf 16712081641)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 954857684640038952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982089117834) (lf 1044919785340747788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 892973) (lf 8191291228506517274698) (lf 892973) (lf 892973))) (node (node (lf 1663115) (lf 123151745089547) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 891813891356016662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986667575)) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 11946721428) (lf 1026943867054456890) (lf 11946721428) (lf 11946721428)) (node (lf 12765561280206010400794) (lf 8191291202118238208026) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162383)) (node (node (lf 972865490509791368) (lf 1117024657037197323) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 101166881873968) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 7969885246033140170794) (lf 123710025179345) (lf 123710025179345)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 55528088969221) (lf 123151745237032) (lf 55528088969221) (lf 55528088969221)) (node (lf 5436465223) (lf 104465953816588) (lf 5436465223) (lf 5436465223)) (lf 1974385)) (node (node (lf 385035) (lf 954857684640038923) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 122610110882003) (lf 8191246163922941165590) (lf 122610110882003) (lf 122610110882003)) (lf 136904835801273)) (node (node (lf 117108525670547) (lf 1080969472745799744) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 9150548936441364922432) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 891817190561988640) (lf 761947) (lf 761947)) (lf 3195163)) (node (node (lf 88521223397525) (lf 981879287236476972) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674949) (lf 7969741112153366380552) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 8781541988576371720240) (lf 1876069) (lf 1876069)) (lf 3260753))) (node (node (node (lf 11074084997) (lf 10470088762) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1008923970718318632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 6493929535256949604372) (lf 14966972615) (lf 14966972615)) (lf 141303419314353)) (node (node (lf 1433759) (lf 100059450884107) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 8265105215404137693238) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 8781370839695903424538) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552798)) (node (node (lf 10256632915856606773254) (lf 981902375571374166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414163272302936090) (lf 9150566961834990714964) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338127) (lf 828759099465662500) (lf 6510338127) (lf 6510338127)) (lf 3457321)) (node (node (lf 6375596059) (lf 119857237147706) (lf 6375596059) (lf 6375596059)) (node (lf 14430101703) (lf 5903624713299868942348) (lf 14430101703) (lf 14430101703)) (node (lf 16577847495) (lf 127556637884486) (lf 16577847495) (lf 16577847495)) (lf 3440987))) (node (node (node (lf 1630343) (lf 131951865421936) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 8264961094718503436332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 855768601662275606) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 10805715085) (lf 105562444922938) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1026926274868150330) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777879) (lf 104465953931290) (lf 1777879) (lf 1777879)) (lf 3318163)) (node (node (lf 12416458903) (lf 1117012562409111563) (lf 12416458903) (lf 12416458903)) (node (lf 175926223011872) (lf 9150593986731289870426) (lf 175926223011872) (lf 175926223011872)) (node (lf 1008928926708973726) (lf 972878685722574886) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309873)) (node (node (lf 1297089471455674384) (lf 1117009266290393172) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15637979273) (lf 6493929530858903093260) (lf 15637979273) (lf 15637979273)) (node (lf 16175145189) (lf 999917877283504216) (lf 16175145189) (lf 16175145189)) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1026915279751708712) (lf 2886000675) (lf 2886000675)) (node (lf 6241787973) (lf 7305631306099873546252) (lf 6241787973) (lf 6241787973)) (node (lf 16175177957) (lf 8781623067663315697738) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293049477) (lf 125353654517800) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8265105209906579554348) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 999900282413105174) (lf 121510330671253) (lf 121510330671253)) (lf 2023639)) (node (node (lf 14161207443) (lf 954868683447631936) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289686) (lf 1117018059967332410) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245066955) (lf 8781650062872800903194) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 972878685320413320) (lf 10469457960) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 936849889374634032) (lf 123710025113761) (lf 123710025113761)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 954868679756480552) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 127555697999884) (lf 6375989323) (lf 6375989323)) (lf 1657386792662171696)) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1008906378532044854) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 8191264178321450680342) (lf 119311441649815) (lf 119311441649815)) (lf 1121531562716496056)) (node (node (lf 14295474325) (lf 1116998270033264704) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 8412724209487914467392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 999903581619077152) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 88521223348365) (lf 1116987276057837612) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 104465953783816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132901) (lf 8781623053369664536624) (lf 130307766132901) (lf 130307766132901)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 105563585773579) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 1008926169741606952) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 855774099086278676) (lf 7584096337) (lf 7584096337)) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 8855419040162426601526) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426882133) (lf 855777398023864346) (lf 66526426882133) (lf 66526426882133)) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 1026938371845161046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 9150611997831264501844) (lf 4362575917) (lf 4362575917)) (node (lf 6376087583) (lf 882806693040783396) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 12819112095) (lf 136349911810106) (lf 12819112095) (lf 12819112095)) (node (lf 13356277897) (lf 6493920523659648335884) (lf 13356277897) (lf 13356277897)) (node (lf 135255904026822) (lf 972891881070067792) (lf 135255904026822) (lf 135255904026822)) (lf 3162463))) (node (node (node (lf 9740061023700435124228) (lf 136349911933048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 954857684640153644) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 855771900197208086) (lf 14295916739) (lf 14295916739)) (lf 2023603)) (node (node (lf 11879456905) (lf 117656804573242) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 981901273039798330) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 999900282681540634) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 14564139159) (lf 1026943869671735392) (lf 14564139159) (lf 14564139159)) (node (lf 106115691389089) (lf 8855464099248444571744) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 972881984257458214) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 123705863954589) (lf 1117010365802020950) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638143113) (lf 7453160222693544607756) (lf 15638143113) (lf 15638143113)) (node (lf 15906463915) (lf 7969903274725300846660) (lf 15906463915) (lf 15906463915)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 6241689613) (lf 8781370831999322030092) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 1071984268622544976) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907479523466) (lf 136347495235595) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062944631225090188) (lf 8265123224305089069100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 999903580947988502) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693419988264583256)) (node (node (lf 1220629) (lf 963875882702389312) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8265096213702441074752) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 1044926383752790048) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227925)) (node (node (lf 10404369013426501148682) (lf 123155772080168) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 7453178234893030866952) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 882809992380973104) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1026926274868150312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 999903580276899852) (lf 7449862223) (lf 7449862223)) (lf 132507192074417)) (node (node (lf 1433745) (lf 1008900883859898412) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 7896071254737473241142) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 8191327228716233981974) (lf 135804653068487) (lf 135804653068487)) (lf 761917)) (node (node (lf 10537312389) (lf 1008922871206674443) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 7674728328156437577760) (lf 15101304989) (lf 15101304989)) (lf 3326241)) (node (node (lf 990879889489084556) (lf 981884784794615862) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468220762288046086) (lf 999900281473581064) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 127558718357668) (lf 118760007991384) (lf 127558718357668) (lf 127558718357668)) (lf 3359063))) (node (node (node (lf 1105927) (lf 117658214260822) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1026943867054456872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16174948559) (lf 7969786154746709934100) (lf 16174948559) (lf 16174948559)) (lf 9445818463007429755056)) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 9150593966940080570422) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248486510676) (lf 7969759136447480545306) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1157561459784024256)) (node (node (lf 14429905047) (lf 1117010364392734806) (lf 14429905047) (lf 14429905047)) (node (lf 105565935550638) (lf 9150566962934502342742) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 828755801064947750) (lf 123710025195735) (lf 123710025195735)) (lf 3375405)) (node (node (lf 14966579355) (lf 1008911880117026880) (lf 14966579355) (lf 14966579355)) (node (lf 15638143175) (lf 7305577262904345001996) (lf 15638143175) (lf 15638143175)) (node (lf 135255903748262) (lf 127558248497246) (lf 135255903748262) (lf 135255903748262)) (lf 3318163))) (node (node (node (lf 1138699) (lf 9060171816) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1116987273641410604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 8781370837496880168982) (lf 14430134419) (lf 14430134419)) (lf 958565)) (node (node (lf 14027202705) (lf 123154362794042) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1117009263874179130) (lf 12282388643) (lf 12282388643)) (node (lf 1843417) (lf 7453367395972985421850) (lf 1843417) (lf 1843417)) (lf 3211529)) (node (node (lf 12416360585) (lf 1117015861950873696) (lf 12416360585) (lf 12416360585)) (node (lf 141300197695665) (lf 909808496441638932) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 104465954062378) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 15100813469) (lf 1117012564825276506) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874094915720) (lf 5903651734897633214476) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15839346858) (lf 7674755370644922777670) (lf 15839346858) (lf 15839346858)) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 1117024659453182064) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 7453178237092054122508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194605) (lf 1044949476047454278) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 8191147084731138834454) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 1812127763) (lf 131948912001035) (lf 1812127763) (lf 1812127763)) (node (lf 12416491669) (lf 1026940568519524410) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955625001034) (lf 7674755346455666966554) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178765)) (node (node (lf 14564139169) (lf 1117018059967332363) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231119008) (lf 999883787524096026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944727638820388896) (lf 909831589742592042) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 116553870164008) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802430476) (lf 7453250294686092181516) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16175194287)) (node (node (lf 647185) (lf 94567328596012) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8855446056262632734764) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 7969876227838769135638) (lf 48934106488855) (lf 48934106488855)) (lf 141303956299961)) (node (node (lf 1220755) (lf 1008911876090232843) (lf 1220755) (lf 1220755)) (node (lf 105015642742935) (lf 8265105220901695832128) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 8781442900588476366880) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 94568469446700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295802051) (lf 855774098280972296) (lf 14295802051) (lf 14295802051)) (node (lf 9445746396616225063072) (lf 1071961176730878000) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 94568470110252) (lf 4630683653) (lf 4630683653)) (node (lf 10846892702916925472774) (lf 1026937269984591912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198023) (lf 8191291194421656813580) (lf 13893198023) (lf 13893198023)) (lf 132507057856689)) (node (node (lf 1302663) (lf 1116987274648551468) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 8265096208204882935862) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 855771900465643546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17181802716)) (node (node (lf 47830836371475) (lf 1117009264881107028) (lf 47830836371475) (lf 47830836371475)) (node (lf 2039993) (lf 9150548947436481200212) (lf 2039993) (lf 2039993)) (node (lf 53332690001999) (lf 8781587015776552484896) (lf 53332690001999) (lf 53332690001999)) (lf 3309863)) (node (node (lf 2214846487) (lf 105563585773626) (lf 2214846487) (lf 2214846487)) (node (lf 14430101703) (lf 1071961174046523400) (lf 14430101703) (lf 14430101703)) (node (lf 16577798343) (lf 999906881764573252) (lf 16577798343) (lf 16577798343)) (lf 3277145))) (node (node (node (lf 1122439) (lf 123155772080139) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 1117024657037197352) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 7674755343157132083220) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 5436088337) (lf 1116992772206690358) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 963875879145439290) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272279) (lf 7674638252865355120666) (lf 15101272279) (lf 15101272279)) (lf 3252619)) (node (node (lf 12416376981) (lf 1026940568519524363) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 9150611998930776129622) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 891813892429758502) (lf 122610245099679) (lf 122610245099679)) (lf 3178801)) (node (node (lf 53330676293663) (lf 1008922875233304660) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027366537) (lf 1044916486805815308) (lf 14027366537) (lf 14027366537)) (node (lf 1974505) (lf 972891881472720976) (lf 1974505) (lf 1974505)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 963864884028997672) (lf 1335331) (lf 1335331)) (node (lf 5436432453) (lf 8781343810401557757964) (lf 5436432453) (lf 5436432453)) (node (lf 1974509) (lf 1044949476315889738) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 125351036780551) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8412670155297269645356) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 909828289865531414) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2040055)) (node (node (lf 14161191059) (lf 136348770959418) (lf 14161191059) (lf 14161191059)) (node (lf 12349374612) (lf 1080987063388209210) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287405265141786) (lf 1044949473094664218) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 972878685320429716) (lf 1117024658312331376) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4765294659) (lf 104465416757296) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490649) (lf 7969930282029413957674) (lf 141302345490649) (lf 141302345490649)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 125351036928040) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6376005711) (lf 909828289194442764) (lf 6376005711) (lf 6376005711)) (lf 62129856946225)) (node (node (lf 385055) (lf 954857688331354156) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 9150666019036560490540) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 1044943975268007958) (lf 122610110881991) (lf 122610110881991)) (lf 1153058410315186392)) (node (node (lf 14295408787) (lf 1080969471201902603) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8412697187890150195264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 909831589071503392) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 88521223397517) (lf 1008900885000749100) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295801989) (lf 1044926382142177288) (lf 14295801989) (lf 14295801989)) (node (lf 13134604257418382426180) (lf 7969930285327948841008) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 10469457931) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 1026938369496236072) (lf 12282290339) (lf 12282290339)) (node (lf 16040714439) (lf 6272586620770541846548) (lf 16040714439) (lf 16040714439)) (lf 132506789224625)) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 8412679167994082541622) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 828753601236353050) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636487262)) (node (node (lf 10256777031044682629126) (lf 981902372551442443) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 8412724220483030745172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338079) (lf 855780697229885476) (lf 6510338079) (lf 6510338079)) (lf 3522857)) (node (node (lf 6375596055) (lf 123155772080186) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 6051198665889813790732) (lf 14027382981) (lf 14027382981)) (node (lf 16577847463) (lf 972888582535184458) (lf 16577847463) (lf 16577847463)) (lf 3473755))) (node (node (node (lf 1122313) (lf 131951865233419) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 8781343815899115896854) (lf 5839151123) (lf 5839151123)) (lf 679987)) (node (node (lf 11879456909) (lf 116557292929082) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 1080969471201902650) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885015) (lf 909828290133966874) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 14563942551) (lf 1117012563684425818) (lf 14563942551) (lf 14563942551)) (node (lf 175926222913568) (lf 8855464095949909688410) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 999900283486847014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359031)) (node (node (lf 10625756967207516225552) (lf 981902376980660310) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638143185) (lf 828744804203675660) (lf 15638143185) (lf 15638143185)) (node (lf 16712016101) (lf 127557845893208) (lf 16712016101) (lf 16712016101)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 1080958476085461032) (lf 3422904355) (lf 3422904355)) (node (lf 5436383245) (lf 7453205258689818394636) (lf 5436383245) (lf 5436383245)) (node (lf 16175177901) (lf 1044953874765119568) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 131950455947304) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8412679162496524402732) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217476) (lf 127555698081814) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023607)) (node (node (lf 12013756563) (lf 963875879145439239) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1117024657037197370) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 828753601639006240) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 1269787) (lf 105563585773608) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 828744803935240200) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 972878686393663536) (lf 123709890896033) (lf 123709890896033)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 963875879145439272) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 891817189219811340) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510795824)) (node (node (lf 1187979) (lf 981879286095626284) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1026920777309962294) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 1044946174291296278) (lf 122609976631495) (lf 122609976631495)) (lf 958525)) (node (node (lf 1220741) (lf 963886877550231636) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 8855446067257749012544) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 127556100816928) (lf 14832853205) (lf 14832853205)) (lf 3211553)) (node (node (lf 121506840682637) (lf 100066027585590) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 107764891713604) (lf 128108474179749) (lf 128108474179749)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 116558702633044) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1026940568519524392) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 828753600833699860) (lf 7583965201) (lf 7583965201)) (lf 8892402629997261095088)) (node (node (lf 1140957193) (lf 963870381587218443) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 9150566945342316298294) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 7231889373497756303386) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545)) (node (node (lf 14429642899) (lf 1026938369496236043) (lf 14429642899) (lf 14429642899)) (node (lf 106115691372719) (lf 9150666041026793046100) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376054863) (lf 999900283352629284) (lf 6376054863) (lf 6376054863)) (lf 3260715)) (node (node (lf 14966595743) (lf 954868684588482624) (lf 14966595743) (lf 14966595743)) (node (lf 14564335815) (lf 828743704692031500) (lf 14564335815) (lf 14564335815)) (node (lf 135255904026790) (lf 127557308973136) (lf 135255904026790) (lf 135255904026790)) (lf 3211615))) (node (node (node (lf 1188972292932182022) (lf 136349911810059) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 33538124898317) (lf 1008900880973905964) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 7674566193072293806102) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 14026940553) (lf 117653516009483) (lf 14026940553) (lf 14026940553)) (node (lf 1499315) (lf 1008922871206674490) (lf 1499315) (lf 1499315)) (node (lf 1777877) (lf 127555698114586) (lf 1777877) (lf 1777877)) (lf 3547567)) (node (node (lf 10805747849) (lf 1080987064931844192) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 9150612004428334268512) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 999903582021730342) (lf 53332690051105) (lf 53332690051105)) (lf 3359035)) (node (node (lf 12953329823) (lf 1008926173768187994) (lf 12953329823) (lf 12953329823)) (node (lf 1044953874766020804) (lf 7674521151578461880332) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040681643) (lf 7969930296323065118788) (lf 16040681643) (lf 16040681643)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1026920777309929512) (lf 11476983971) (lf 11476983971)) (node (lf 7315431437) (lf 828753600296828940) (lf 7315431437) (lf 7315431437)) (lf 7584210991)) (node (node (lf 774704907278172292) (lf 136348770959400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573102740) (lf 127556100734998) (lf 990910679573102740) (lf 990910679573102740)) (lf 206716307161204)) (node (node (lf 151734014066692) (lf 981890280943468608) (lf 151734014066692) (lf 151734014066692)) (node (lf 101717107859607) (lf 8412670166292385923136) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 828759099197227040) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162391)) (node (node (lf 120407194837147) (lf 125354795368488) (lf 120407194837147) (lf 120407194837147)) (node (lf 945866985711370435) (lf 828750301493461000) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8302034753247350751392) (lf 891817191635730480) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 105562176487435) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1080969471201902632) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 7674737324360576057356) (lf 14027448523) (lf 14027448523)) (lf 141303419363537)) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8043645207327418089526) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 1044953870872805398) (lf 122609976533143) (lf 122609976533143)) (lf 1711431637323710524)) (node (node (lf 117108525670533) (lf 1026937272333533268) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 8043744303011894837332) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 8781532972581023940640) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 1008906382558887990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468220762757849094) (lf 127555697967112) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 129757741613220) (lf 122058542874718) (lf 129757741613220) (lf 129757741613220)) (lf 3424599))) (node (node (node (lf 73735) (lf 117658213859339) (lf 73735) (lf 73735)) (node (lf 1333091880732508168) (lf 1080987063388209192) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16175079633) (lf 104465953882132) (lf 16175079633) (lf 16175079633)) (lf 974965)) (node (node (lf 2214731785) (lf 1008906378532012043) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 8855464076158700388406) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956297302) (lf 8191120065332397817882) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3187075)) (node (node (lf 118209782145171) (lf 1117010363385823243) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550622) (lf 8412724221582542372950) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195679) (lf 828759099599880230) (lf 123710025195679) (lf 123710025195679)) (lf 3391789)) (node (node (lf 12819095703) (lf 1026926278626541632) (lf 12819095703) (lf 12819095703)) (node (lf 14564253833) (lf 7453151215494289850380) (lf 14564253833) (lf 14564253833)) (node (lf 16175145189) (lf 972885284402954308) (lf 16175145189) (lf 16175145189)) (lf 3342687))) (node (node (node (lf 106507) (lf 3892641803) (lf 106507) (lf 106507)) (node (lf 90673421184014633310388236) (lf 7822284272944942678060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698569923) (lf 828753600967917590) (lf 14698569923) (lf 14698569923)) (lf 958549)) (node (node (lf 7674638256168252833928) (lf 123154631229498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1008923970718318650) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 7674728324857902694426) (lf 16711950553) (lf 16711950553)) (lf 3227913)) (node (node (lf 14563844233) (lf 1117015860944044043) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695649) (lf 909809595953266710) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555735073) (lf 891813892698193962) (lf 53332555735073) (lf 53332555735073)) (lf 3506491)) (node (node (lf 106113677893777) (lf 1026943870812586080) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044953874766020744) (lf 6272586616372495335436) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15973564586) (lf 8191264204709729747014) (lf 15973564586) (lf 15973564586)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p29668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abe27586910d5d399e2ca8e669edf11e429147578c260a6a398c7570e613db636183849ed7175c1f085dc8e57207c3954f6980fe036c13c804301213d9e04481dd1eb93d960e980d29ec7086411e4f618792132a389c44d0bb902d638980b49ebf03f422080d29ebb03f47adc44301a53d663c886fa9eaf017c04286df1e913d5679181f086bf19ec1af4f5381fa1e52771c7930f3b20843ce479581160abc06942e585ca034a1dcc05f07711c4605a8ee3029d1c3605a870d0e22207c40786fb0f2a0ee603980090771397672e84589ea301ac15880d29e9f3bfc0f84f4d8aea11627a5c0bf05dd3d26215805f07260eea7a3c05f07753d1602f800900e51c5e38b80b49e87017c0a74e5b8afa396a7a0c6ff0f553cfe36f83be9e7b1c3405a4ec19d82091a405c141093919c6413880b0ce13cee32782ee9e73037c03bc05f00ed3b9e02f8257007a01c23b5c6ff0ed53b3675d80768023037c12c82a500211d1e19c83308e0715f422c401180be1c0c3ee8747048a00440038ecc8e07017c38187271dcd3cde13782e69e6b1c8c3974ed5802e02d476a86e08eb31f743ac479b8f061e6a387c70f0169396e05a84591cb61c32799c03b00be037c0398f318e36047a797c0ef05cd3b7610c8edc9e5b017c06b809100e63cae37f870a900b01ac4024f0f8cf63c3a794c35106d53c9e0e78eab06963c9641a8779904e1de2791c7230e711d5e3fc8756812f021c0778291012d3c8610485a69e3f20543c44f1d844e0c3278dc2b104a53c6634f8f178d7e204c41388248e9b201c3a64f1582c60e1a789c3c9099d1bd637a87ba900b0ac44024f1186e60d72787c6830d3d3c361a183089d6320d43e5c8270f9520ce169836a8eef3c143bb88331d61205640b88148e2b1c5405a47c18f821f9c41d47b5904e1ed2785c13306151be61b586f90eed3c2634485490d993c1e0ed83649e0b0bd41a54831906620c4755471b8e36208437e4f03888a034a75cc0bb01823ae23a9c265016a3b543a94751903e1d42780c21504993bfe39c86ff901e1bfa77ec061016a3b8c0aa4efb90661dda77cc0cf06c91c2641087089d7b3af416c4ef78d9a393e35f8e4f1061025e02980969ddb020c03182151dda09943a1c7430e8320843a946ef80c63bb2376c049009606fa36fc79b016a1bbc38b40758e821d1c36f86ed0df61e6403a4ee18e2202d203acee100e93bd61c78ef3816a0eec3888ef1901e1e52777c7470fba1e62776c215048d3bae1c984a907813ba608386ea9dcf01c4002814c8ed3024416b870910421da2772c08d087e034a375c6eb01691c8e40787229dc71c8c40787108dd71bac389476d8dda1db2770c00907751c7e40f871e8dc701843714edf80e23aee05a8ebb0df53b7615e806b0636094a392c7f90e611bae375872502993b2676487409db7072c0a64ed9857a0cca76bc81f0e811cb6410872c8f23207c3c84ed590421c3a769c37706c13b4639a81ec8dcf0d94159838a8dc7041c05a870d0e1e1c4436f86e30dce1cd4396872303da066c2a1814e9d9f1c943fc87449d9b05340388ecb8e3e3b2640f86fa9d8f1cdc762c8210e353b0e37687469d831d1c05a86ed0e2906ae044811103553afe16b8ebd816a1d9c75dc81f0e193ae602880969d6f02ec05e83649c7701ac15e88058432094a379c6f3100938e634186cb1c721a723bac08903550d7e3418e3a86bb0d7c066835c8def1bdc3ba4eb5844219e2759c5e90d5d1bd637a881a9d631e141b64eaf82ba0cca756c13303193aae34186cc9d1f3a3c3bb46f1902a1bc43c4836a9d530bdc1854ea78d260cec359433f8d261b5419f86b29d171b447454ea59cda00d237cc6f90f093a8e10d805304793a8634586cc9d3f11c474c476f90661dba74ec34706153a6e23884e51d3314fc74bc13509313a561a1813b0615203640686708f6f205c3db4e9381f60e2a748c7d10fce1dfa3e4c8330f913a3e41988109d1b03e41734e8b8be21aba744c2030b4d3a1e378877306291ef641987bc9d0b0ae41364e838d9218cc41888330ffd3a0634e8e7f8b0639f640a88170fc539ee3458312899b0e6c266400180120014000842d094e0ee40a78e798f2e39de3fc87248b8f171c33c4e75818a032c01a4e738c0639c633e85b31cdf1afc3f68817105139b610e86789cd71a442b44e6988a2034a733c4431ccb075c2b54e638d1e1ad23eac81f0fa9398605c80c70419397e066820c9cbb1e4472dc81f0f51166e09382310069133604684470819131e2668673098d165e2cd85970d8d164e2c9858b0d8d395e1e784c68adb02341cb8e568ad315b406785689cb3075c2ca84430add395e21f840c9cab1afc1b58825104e1e1a729c23b046a00d2256c4b9095a063a728c5070d7e1f24727c8331045393610f826c9c9719ec34f85b11c93204c3f5c8270fd5391e13e8e458d7e1d8c403882a9c8719dc33981d903b60cc2720c5290a1138fe08781190375116e22d846101a538f633d86830bba186c71dc69f0d9638e64088e37906620c271ac4ff0d6538ce08c81a69c6319cc2ed85d5057e094a717ce2f16a213545b04e2f89ae13645a246a18cf61a1c3504e2d96420d545484e2b88ea11dc01a4e2985ea389e1a883489c4b14a42a18e2388da141a710c6050a62108270fc2cf0c0e09f234ec67b0d39) (ReplayFast.packedGroup 6 0x40c0838bcaa1031c6c0904f35822e1dd2388c0610e2106660e581991e6a053a83fc05b006941f634b8678a0f70a8c109827104c941e60ec811102c10bc60ed82b906b50a5614a80ef01350ba617880bd05d1404e80986a0a0ef0acc1b25073a0e60e2a83ac4551d0541ce7d785a6a0e311a4269848ca0df38dc784506988d241a2836c7eb0b6141ae3f2883aa0d3134c784848d20cf1edc41b50658daa1b1a831c53b0d8d418629d8ff6a0bf14ec24b505d88f2147a82dc10b0349416629e9046a0af11cc24b50558da240f2829c3510699414621f80f108c9413e36886c6a09b20a43798638a09717ac2dd50498f7620aa823c6d30d8d41162948584a08714dc2398498a083021403f849b09320e842938424a07f204c787503d8c1e1b1a81dc7b50fd616bc335848aa07314cc1d18424a06f1544287503588e61272819c239061940c62f685b8a05f0d0c187502d847216ea815c699066140a6238849aa04f0eb424f50258dae117c2d3502388e21262810c5411d55407e34c815d066140762a0851ea037205434f50198dae1b1a80bc6db04060e1a7fcc69902ba1394264450b8a8a142a3f1cff90fc54056341869d2027204471b86cca0230ae41b0500f90261a723f0c7e10fc61ed440a848d0cce1a72806c4550c0a108a172c4730a390b7e16f82e49fe714ac7f9500b9e3e0db2100c20103ea034a804c1410619401e1678280a00b1d8c3be500386860e2a800c7d10a193ffe0c081ba9ffb3c5c34e4ffb810a01fc22a84229ff3205434e4ff78db61b1a7fac2f5069d3fce235850c9e0f0ae47834ff180c61e647788ec31dc200341234fef810e03b40694fa383d63e8c0484fed80aa02627f5c3bb1eb201c27f4c44d03a212dc7198517040215aa7f3c1d701f63d6a412c0610952209473c81549fcb14f40e04fe3807e0eec69dcf5900e5305e60b84171a753cee15983731e753f862b284790a393f7e0ec8111034938ce28b8e328b4b13f42cfc5a50d86167a7eec0911f4607b27edc11703493f662db83b507d214dc24c4fd788f214d42ae851c9fab058425981949fa7042c0e881ad03493f4611e82f906153f3e30885fc9c1b078c2b84dff9bfe10bc21c8dfc9bff38342168dfe8b9b173433c4fcd810e06fa7e5c53f0d8d3e0e0288f828b2f06dc2cb865187021b1a2cbc1b70d8e165c32882ef01a211927e4c29501353f1e024809a86fb0df43634fc588d6141a7e1c0bb06b5207e01c881e9f5b03bc7d64fc185ee0c2279dc0fd1e753efe01c80729f7b10bc3f34fbb86e60d6a7dcc60f0b713ede1fa818e9ecb01a47b24fb580920262324c6510c921b1a7d6c0531f593ece02880989f630b9c177861705393ebe15981e31eb93eb6148809a9cd3078c7344fab871e0f027d4c62501a53e9e3c187489f4b04240b04fa38e121cda7d0c5330d7d39a61608e689f3f183c2fe4f9d8b0201dc77f81ec9f371cac0cd4f8f829a3e3c08f4f99820a047a7cbc58103d93b3e0a78ecf0499005e0a78e77002d3e5605e80bb06c13e4e77d88229f2339b411e4f238af612940f68f23029d3e3e38f87189f1b12a40aa4ed18fce3b427c5c48702413e260a78f3503353e1e10a8ed7048a3e16188835a9f0706d407680989f030e3c1dd4f7f8c260a627bec78d0d7d3dee22f865c9ef3180c3fa4f7785820d827afc0ed01353d5e39c86ff00e53d1e1b3835a9e871bfc03b4f3d81e2026a799c6bf0f1a0db2796ce771e4f1c040394f01873219e2777c053052e026a776c1cd0fcd3bae0388ecb1db53b061608362866b1e9c415432f865e19d419a4e219dde0eea371c1cd0dc51da603f87689c3f018c760482f88663d5a416c1cb1e4d01d603280748b3704dc2cd4703885e1c0a413c0651e01209621a8eea90430414799481f80fe3cb240bc06d1ebd203e0e38f428023071c008480d885a3d1a403c2a91dd901c602f807080e7017c039419981020662122c063048909960418264833702040cd43bd80ca0ef21ddc0650775024603f8090878301941e043bf80ca0efa0cec081033909260318248849b018c126424780c6091a125c063049505560308154829f01840a7415180c205420a9c06102a50536030814c8ffb115471044918cfe1242247c67f091d123633f848c880f0214203469f8cf61a7a351c67b0d45122e33f848a8ff70d5470f45b38cfa16ca2d7c67d0b5d16c633e85b08ff3205c40647bf902e1efa3b9c8170ee51fb640b87ec8feb209c41247a1904e1e823afc8270ebd1b9640786e48f8b203c3e2471d901e1c723f3c81f1e791e3e40f87f48f1b1e3c3c647818f1e1e023b2c78f0ec91d3e3c7874e8fcb1f9c3f247d18fce1f423ddc7e70f751e9e3f387a68f4b201c3d247ef900e1fba3c1c7830ff91f7e3c187de8f631e0c3d847dd8fba1fea3edc7f90fb51f1e3fc87c68e771fe439d46e190421b8239fc8210e7d1afe41786be905720b435f4825904a1afa411c8230d7d20a641586be8dd320a435f40178dd2005a372c6e5002d1b8637080169db7041c0308eda9e3701ac78d4e8581163a12206c08d0819027e043809e8137021c04d425380d6094a136c08b04d939360458e4c82c301a40b04099810e026204ec087013938ce0448e32834f02240d341a5811206920d4c08903513dd63478e8a9ee71ce40f54f718dba1b1a3b1c8070ec5)) (q (ReplayFast.packedGroup 6 0x22264ac8888a2b3085470f46ef85521bba8abc897059e220a8aac911059e2512418c8311e1d454e30b86c6a2a3095488d514f838e07c28a6c0c901720bba867c52b219d2ece3cb8ef11cee3b84005814e975f2ecc5d7514b8d061b228a4c4a10ae1451e28c856e901714fc40550b1839642c28a2c5370d8d450e29785849fd700540038feaa28307940c5513f8c16258a89ec2e3071544ce2809132a27714a477b51398c321b1a89bc469091544ce8999135868a1b5434786b2a26701a40338347032606440998e60a2631a4c19d911e9fc70e3c7f1495992320b4c4ac512f8ed60b62896c0cb018e01b403485710ade11e42654bb980ce2ee2895cea122530dac893c78d10792ece12a8bb2a24b0a1c17351238a721b1a6a6c25904ae3532890c619047216fa88fc06b00d20bdc19943b98e021e5c1dc511d8bee175288dc2a51c3d01d603a8246844b19dc11251198422349615682469a3b349412c8d1ca22f18a42ea5115872e1032889c5170ee9444675a825282ab072c0838154a21f01840e78714a21b1464266465b8552093232bc6570d82196a885c11509760582884c1b120b543e60e58f89820e3e22878c1bd1fca042c3ba50d5832e0d2a868c6990cf1168e29e85a2a1970ce475450c583aa421a834c52f20d142fe3d387f09e33099c2fd4e3590521e94213412f85f604bc1864d7b8a52151428343358a620cd43fe4c2987520ec401a49098c160d5411582cb0509240e279904291e7015404f48cf858618d2401c7ed1005229e36a86b09103115431c4861810e0224865401b90c221ac487801b0686233c343869f11e619ec45390f110261fd448488a7018602dc043808b11020bac1668c2904ee35ea47dc3ad07f923ce47988fb11fd006e1a1886110d6243c33d88cf114e43c400d890311fe43d447988130fea021c0458d8304ee30d2481c86111f7434c42848f38a5e14a447990c511f5006e1a18861114e006c01588810bbe240c11e822b018603041b28d52994b103c6b2486b86861b543478f1890c30d0c43086db10d61a3c71a486b90c2434c435887890c321ac4308ca5010e022487c88789aab178c2dc4ca5868621ac430808d01163f3c44f894b119600b400d802b13120ed411e83a3045635524b1c22b0b6521868688963068642fc4304bf7811a022429c852097e732945fb840f17e532962088413194943461a186d5018603041b290d492c712841a180c501860304868856b06ca36fc2a4855112c543461a184a121a21b5478c50d1818a030404680890ce615c42924ffd8cee0c2a78cc5010d6521ae868886b1095228e34284d51ff921ae45190d11e3221aa881c209031d3c66862886522061a1c1a9867b0a5a3c62866c8130d3d431e104838a90d7228c86890cd10d539ce104838690e338dc365486b8686431c42d910306a619ec29986e90fda20ac3dd808d01163f3c43583a30d8e183c4388e730b5e089c335830f023a123a883c7bb0915441630a86c6a2070234045860b1f9e21aa868c08701124342880c1e5031d43de30d86ca917b188c32a48b7811a022c7e748af8fea204c35148a38686228c87b88af108e1a1c86988bd220211ac8818539116d440626c852f011a021c34e881310361ed43f29101091607942c38417081e30ba87bc087011243dc29f8846a1ef43dc4235103811a0224233846b0a4622da871d0e30d7d2306046808b11811f863f08584a203021c04481bd037214e408e90cf116d23063048fcf11814396043808b0c32439287fc4f1092d43a6043808b05c643a287ec6c5053543ee043808921f314fc87bc141037d434e043808921a543d6343869ea1e71a547b050f1811a022c3058fcf120543be29d84e12045435e06280c1011a022486b85710a4143b633d8f18a1a714f410181bca19f11ac24650c5811a022429b90c4a19707ec0dc50c588e6148a277d0cf21a600a4060816109de0d1c43c44ef90f2023404584ef218a432a875c8290de618ca874c6170535439e41487ef0b5d439611c829ca19f434c86781451096437634382f5062a437434f4e4f9c9e1b2a86fc68721bd3a1e7438836a1c71e0478250e18bce194414982eaa1bf0c5434e90dd8dee207286dc7bb10361a8286cc5450a11435e04680891edd434e86990c8a1a307ec86850d583f60e1a869c08701121b140de8163037d434609981b88deb1bd424650cf90a204cc4288087011206fc866c6c52191432e34886b2a193023404585fca18f023404590c58d8217f23fcc7f9106d430e06180b705d54126824848aa18319ec7fe50bf8d2213bc36a86b2a17b015404d50bb844619e2771c43307260f04771840687330e6423885e3076942e62c88570a16f03f423250b5886e42ce1c983c0a163041c38850af810a10d43f34b9581b603945ca422f84ae084411750ad826e0c3a855c0ef0512026a854c1db0349429e07c90a583aa034a851c0f92143075c069509f855e0a1c84ec21b04d920c641888109c9316cc724869ea1370d541b6508b80d2422a74bc53d09c211c474b50998822103c5ed4f178d420d5478b509786aa0b3c72a50958c6a424e3798818a12334ec1e0508f9d621422846c40d0bfd422e03684c6a11303ec0768be08eb71e0c3ad4f2b9e5602427c5c0471f15421e04582b901a5421624384daa103121c8408072a107) (ReplayFast.packedGroup 6 0x41d295bc613256b14f47fb52b38032009c033806d076a0fe2958c019004e019c03683b507f94abe15782eaa55b38dc8f252aba0f20632795c2791e553f0e05e8fc2a04b07f481252a98d2e175a953c4fd20494a960fe85a6a5471a243458ad0a5431a3c36984fb1d654a7e05f8572a53b20d4365529b8a5a14cc5a652998a662d3a94bc53f093148961aa9224a52b49b459a529387420ff2948c4d716854a3e2a2868b1d4220d477b87cb0cc239023e0c7c109552a2e26b84d91515496e1aa925aa51b138c811528b8ebe1e1a944c47b24654a1e23d907ca1b314bc2a290d91d623a82942c6f50d4521c643887fea50702d43ed855aa11f1a242368551211e1b32909c2cb14891abe2f486aea1371b44349833b24253df61aa8f7d21353a2e34884eb1d151ad627586b485030b3c1404803900618e20b3c16702da06ea940c4490ad549fe5978355153d49f6541822b147147768ee85b2a4f70474268848c89931324265844d0add49e615f9110a4ef02fc2b8527582660c32939c47b1ca549c60678464a4df0b3c1668a38a4db0d0c785526b859a18d2934cec50f25499e19d8ea8a4cb07ec0c7526385a62842930cf5f00aa06fa92fcc290b71497616786348b7b0ec42de4fff830e3ffa92bc2cf24ad496e165912aa4b308642ed5257859a28ea91ec19724794956408869ea49b1a549265253857e094a928c33d203d47d61e491f4a49f18548fc524d8792176a925c53324951ee63d287b89ebf06ec7af81bea49714c42968b48a1b311ac86c5249859a09f2923c6950ade12dc22885dc9caf058c72b4de985960daa248c52f0921379e033806d0172032c23283fa9a6b02fc2b54d319a6237a42c08d349a6315ec2bc8d309a6734cc6f3857d1bd93f360448fcca48b07e40e080eb03193ba634e86870d0a2af2090c1211d8e07b26e8c0611dd1371e29f813509ee127a619cdd11b8e104c6195129a2521b2a921c5512295490684a8f0ea47f1994365523d83ca06ea91dc5011cc547b62a291eca47314b42988b6ca46f14b45b552358aa22d7a818c615206148ce34a8678a46314c4500522f89ee1262916c36d224e3a82915c53113fd48a629889dca44f14dc239805b00ae1272912c2cb1ca9461630b9184a4471bc434f4e7f9cfe1a8a910c60b0fe9441e88387f09c4b389434e521f8c120e8c824521d874640ea90dc4d915b1486622f85a4a42f152436451c58a924712824c67f2091485634c815d0991484e2f286b0a4231a541e484c4a41f11e4262520d88a6186c32c520b80a6027a904c39d0cf1481e26a84d916bd481607e82e6a407117c329520188ce12328ffc5330a62279a8fec053013147ee1618298a3f3177c2dd51f796ee134c5b351f58d2a17528f9c4d513e139be73785b09c4b204c3e58e24a3e31a3c2ee51ef8d2a17723f1c6890aa23bda2c2c7e30b0947b62a48b5aa3d7076c1b051e9832e06f28f3c15d2349479634586caa3c707cc06951e18d2a13128efce911fe547763dd87f0a3b745a441b51d988fa00d28ebc145098d36562f08d94a3ab013414f4d9981fa0bba6cac68f0ba9347e6ca8d1f0afa36628e9c50107ed2cfe2a28549167d47462358d7aa39f11f433c51cd8aa220c28e5c5451061472671b8ea08923136424851c785c20a7a73ece7d0d454716784906b2285470e2f485d6a383402c350518585c646128dfc6030d7d46f634190eca3770abc17751b99e0a3c9436550f18a7a43c2809c68b20253f6602d8fd89fbb03647ee4fd583c23f52791c1c91e453e760718f9c8ed3036c3b446df88721b7a1dcc0e3077146de06f81ec904b073c412482f81c620ba117c03d045d46d621d83bea14f0acc85350b983ae42e20ccc107033140de23690368a1714a42854ffb8c0a3fea7bdc6d71ef51c0e0738702904f0aac41350ff8a7643fa8c5c05b2315451e0ee9146a2e307748b8516fa1de45ba89ec6d922793c663098f18972b03845ca4ec183c63b02838c52f20e1412e30a904a9f9303c47e451b38c2217e2889c1dd2225230630688c0a36304cc8654e3383ba38ca726c2b71c9946be22882bb01a546b622a8582a357184c30888be9c8b086412942819c8a0a028d4c4f108e6417a8d3c75f0501469627684c68e1b1c34001800f2121468e30185aea34318442dd519f81c201d28cec6770665466e37d80729fd70e3c1de4fa59f4a065204ec0f1013901d67f580748cb7085432d519993920d444eb519786a227628cac53b0931464e34b85d4a32303d41774f2b80723caa8c7c6030b66200c31a51138232444a8c6c58108b13ed60758fb4a3170a1c2db9189843608f28c3c4730a3d461636c86589e57035c7958070a307046428d87749e0f0c7478351478892451a38dc6d1068e1ac2092c3b5090a01cc38d8124a30314f48bfc6d722a50cb62ec85d5065a1a540b046df8102019425181cd0dbe3eaa8bec6090b5d24ee8be893b09ae24da8bec4d909aa25428bdc6091c9545e60d780988247053c3908ec5024545de295846b091545d63018632a2a308448a851738c4617628b8c519034d16362c685709f4703647d1516f80d201b426380cb018e410c2b7516d86da45ae3c49169902a3c3a3c5c7e50f15459e0348190a2cb073c8b1c4a9029d458629c8774a2bf1c74397515d80d206328adc6770cea133a4acc6850d39))) (q (q (ReplayFast.packedGroup 6 0x2ffa9d8c431087630fa7aac1c71eaa05329d7c083054609c475f53ad8c2641627cbc6d30b4d34ce0738f969a6334c469953ab8bc216ea9d4c21f056e094a9d3c0f505620bba9d2cf6327470bdc19b805706154e8600780151c3d4e7e20c8284a73b18442fd431780c2018c18b539b8d820a629ccc61d0a9a1b22897c0e1225e01c2822c54320891ad634886b4a72f4bec01a812706154a1623484d525094e5609d84f709351fe63fc86cca72714e482753918282410a3ebc55b03361cb43eb538f9c56125a9c6c40b0a3911f623e84caa5b713f496d538b866e3aa24abc23912ad4e2619b8fc087130b8c36c8388a70f016c99247b98a66134c3fe87b9226d249626a89250d45467e152919ea70b18042fc4ed383aa3b4a9c1c1b1034d4d5e01d810501be066c9ab8072a703073c252931ea6ff10e47d5537d885a129c7d54f5b81ee019c0f18f5aa6f7022c15b80d2a16710cc8595379820a07140cd51b78af607248db5377822245c2840c03b21014dd61bd86c69f1b073c7c652d181e210fc04c80210819348e6918d21095231c28c3c537230d4b3e07080709d0f1a247438f08866b181419a5241a26624c2641c52f226e320c2c3522f80da01a48d288d4a1ab0bd486a446f820611bc25551ad880617e2849c5312359367e29f8135245d320e1d0845307f1253644585490a8a25324bec3ad206125de29784d90b0922e6849869e9117222c45c8c828deb1bd434e4971895242424a8c2f5062523f630b86d905c6195245cc8fd1171249640987b5226d23f6036806b0bce4c8c2ec48dd8d2e447a45cc8fd00da01ac45c92cf12f922e649288dd117225da492c8fd00da01ac9a648fd91fa170449288dd0672447a492c9770bd225f445cc8b912e2180c47e861b0d0e1a7c40c86f30c6a0b4c492834312ee23f430d86030d3e2064379863308a618d4161806d00d6019c5d282271c920e841fc84d11c7122e62f18d9f12fa23f430d897712a2184481688b89b3f01b403592d091fb23f4641d13312f925461668607248123f6035806d0d063c3c4088e370ede47bc4a885dd0d2e320c36688fd11ba0324063806d05ea0d9418a84a9068636e2641c977019202e449282ef05a601ac03685d90bd225f478788111c6e320c46e86970bb9320e18880c9018e01b4035806923de25441b18ea11b3e12a4641537385a63ca29b8c3ad1aa94dbe250893b128e134c4be43b9885a0ee26ffc5411bfd4cf6307933c9ff714c47fd52c38a724b0a9a4c6192691415e29b9056824b00ec09246eb80c21baa2cbc0f10b2d3e1e1548f868dc702043714bb380c22eca710ce211a494db60e3931ea6d700fc03947458e8a1c040388007048d42461dc8e77101e004c0029090a16302048585369809a3a92910c67d244141ae2c1906b0d990b7617082dd01a54d9e29686e8a6cb04ec8ca4f0381f63c0a9b1c2270b6546562799194a017402c34f5361856a428a9afc5451d41471e04991c6a6bb17ec72685dca6034bcc980521582ba485433b902a823719cc33a811aa6b703ac04d534f8a724d3a9acc69909954d5e39686fca6ab173c33c535388d6123a9a8c1e306c14d3e96485231fc20774069534d8d2e176a977c3b325dd4d2e80881d503b606f29a4c2330b754d1e5da82591ac54c1e11d9306a68b0bdc83e53438c4e4cb432c5341826a240a99fc3ab08ea127299ec6230bf54cee33486cca39f1a548e753398a6614c45a9533782660702992c08d26494cd62998a269edf3dbc2909333888615c2998c52f0b0d4cbe2a0905ca587068496150d188f24342996c2af056a17ea8fcc61523f2188c995d09f0bf54ca602d85b8917b18542ef88bca64f076c3ba5325872e00d2991c61b06bd4c861a192dca63f040c0a7531d85820d926ffc4351bfd4c3e1ce840ca4e749cc987530386aa4c0a939d30124e54c6e1aa8de8a6332eec6cb82591ad94a7e05d929ea62f186c2fd5315895242c2989c35106d94bfe30a91b30bfa086c97f531186a23c12987c2f721a14c361a98f04a617067c28f53079ca64bec98353098d2e4bcc33c530782560c2a982c68b1d0e3a826a6c1c70e212ec630a92ff23652e965d88ba51a9a3522981c2cb04f50cce19981150cf14c0634c91cea5ff17f4313826ca5fb04ac01a52fb85f20bec01a48af8cf622ba979c2fd25e54be602a8f3ca5ef07840c952f588f24b22975caa90a8a2a8a5d8d2eb17614afe95f85faa5e70bfc01a4d799b4a2f1412c8d78969304bc01a4b3f967e2d22978c3510d9a3c941a652ef875604d4976c12f061a0be401a52eb84b609545d552e982820c3a973c5491061366e5df8d9b25cb09646b852e38a7e38ac01a812d0931406629e901883e707040df81f30ee94b862a091da9d5f1a6475752df82ba0cba96ec133061d4b6e0fe859e96932d042a88b489763357c6a68bb08e1b019438652d9836e1b1a96bc539033e148a8b0d16103714b563b98836821f04340878678a5a7044c33c52a38d064a8a968c5e1259f1a3c2ed52cd83ae15c28f1c1f923c54b2e0ea8360a59314e428e52bf8c264afc81652c791fa152447a52c585a644aa95fc61304720a6431e92bea1e30804069809321e14b0e240851ea583181486052bf853a0a6404992bd856a0bba95dc5331ca94ae630290eca3b7476c8a550759316239c4be868b0c0a) (ReplayFast.packedGroup 6 0x2f5aa49cbd706370c6c5ec4fb19f6252365e481df17b13ec65f385c517d2172c5ee843b1f625234a48cbe503c62f627d8cb930176033412993a904322f3c12d8bd51f622e4c5eb825b17aa523e1b98bd8a91b2f7425481c30622054c394879b2911522e73c8152a91312a41df548786220886066822104a54fee0668ec9a196391275ac28705d536661888252895b1f9c00393fa828f051c5ee832d8b962f9a0a3d44d179a087c5e98be90556020c1278219057a00bc01583b70876051c1df8d99179205c40ef832d28fe17241f98eb517c212b40738be503923b226ccc7971cee51345e682bd028a071c5d9814f01ca039c8418bd517c2076c7a8845d07e236641b9818e828f00bc250947f1792051c25481e317c952165e484a917ca093c15e81e306c9051e5e78bc9094e2f8c2548be5041e00ac01280d3088611245f08bdf028e1b868858b92828f0e4c032803d1e9220bc3c981470dc1520e1559481a8f22fa2a3fc1df02c151f69d48bd2a8f7129c0a68be3038e061c5e64f4d87c22f9a767c39307750036005800d1d9d3cfe15e87af17a13b2625083c917ba019479f4e2181d242c218fc0f5172600f407e8be101aa02ec059842d085e10c45ee8be517d212fc71085d106220c7c5e882451d9201c27a3cf4d0ae10b5e1b98ec084e30a8c1388f4705ad51e62e28be69cb710bc72d5477a8be2f82a0ac1e30bee50542b95475862251ce7dd8bd6a8e32f5c76e8bcea8df2f5c5ea8be71e762f62a36c08d17be2f9c1f9945d17c151ae31e8be6a8d3019c07a80d2a8cf01bca31416d82da2f5aa32c17517ad3d4e15282a917aa3d4c5e9458d888a1632a31c19528c30c745ec545f87b22f9a18fc25717ae0c7c5e8507f9e0241faa2ec3ed2131516e15282a717a217145f4454b8a961162a2cc37317ad088610c822106193c4621c8f1117c9515e07180709a770af45ec47f7863e2f5a2a5c43b101a3d241df8d3b17be152c3fb8be4a8ab39145e7475b855609943ad8620a8a70c6c5eb515981064562a28c31117a60bc45e5544f810602145e98bdf087e421aa26c18317ad512e1f98be6a89309645f38b930f5e0fcc5f047af855a10ec07486311f4e2e4c5eb818903062f8c5e6918d0f5e1f763ee8620a63b2f8c885c18917ad3e9e07482ad04b24f3a788c433085a2f7c5f0808d1eb53c1e2e18be69c43058488581130b991fde2168f070fee3bc41dd838d002a0e3c7108bda9e0f0a9c318842d0c4138865f382a70c6210b43b585190a2a2f2c7ec81cb179e2f645e48e2117a209543108fa7048d38860748327104e2f5a69dc00f054e18c4074842d00ca1c5c3c18620904f51240e181c503922f2c5f28bd920f212e4260882727c62f42413d079097e3c1c5e98bdd02e22e4c2508827263a2fa2413c827236a002469d48278876085471083bb04b21e645ea8ec3104e0c447888bd8a89305b45e6544782e22f5aa22c38f08760f02a21c29125f117062e0867898f7024c0e04c7798ee15e463d544181be07aaa1fca7f150a1364544502ba5e640aa985c5392615319ea1f8c6708262f82a1fc417081e2f7aa1ec1c7094e054a8c6c42d231950ee02d83b49e83038c22c8f4100e550e634794378c46175aa1ac711176650ce00983c09ab335646b88257177d50c69d4933c9a3b35ac68b8d6f18fe359c5d5842f12e12e8e68e8ba2a85f183414151778c1e4cb43138654a0cf419c8bb45118a221daaa16c235234148ce2389232a54f14f40fe92a6a85714f49534f9f811a022c7cf542988aa161aa13c46909aa1232747c6a11d1e38a2831c6d720c5509645b8894a04f14ec27890268eaf021c0458756a847023404590d728431b142fe541f868e1ad2a0ec5350d8d506e30990c8a83319d42ea50978c0e425aa0bc0c3018303041b054158ae214d429154138cea0c22827c617209d504629889cea81f0a740778098a81b16743628652a817180c31a54098206073c0a75407a7524fba732c5191cc950161ba8ec0a807180c72450bf8c12109c85f85b2a8031e443e153ff9eb242ca9fec2030b414fee37d8070a7f315d423253f781c64daa9fac687201524ee49d895c9c6b182471a53f383fa16829f8c3cd098d4fbe1e491eea7db184c2fd53eba0361dea9f4c10b22e147ee1a88e2906d6098c8fd53e786a239529f2c2bd1c76094c1108308a7c70af4888503b821e00d2807d03b201d4d8633c85dd1d6a0af41908252a603014404f502d86aa0daa6b0c6192059354698080349a9711449b04803900616ca5d7c479261d2ea66a58baf1751352e6a5825904ae35426a5cd4b04b635829f0ca0d05a62a429efc05f01c20a8c05a42d7a772096c16b53dd8a8a452a9edc6850a863a023e0c4690d123c242a484d30f8113ce279849e8243040c0e38120a71f14fc9c7535b80924d6a9ecc0531e793fe62388ff8a7af43bc29d84e127ab016424b434985ea0d229e9c53f09394f4631185f89e07022c15d8f0299c3020c0408ce0a79f10ec03a53cd81ae01c237cc6f91c5122e645c8638a7970c1c1c553b9807a4ee29e4c03d00e54f1e01c8090a78b0d0c0c953c3820e053a9dec61127794f06083819aa77f18ac13585faa77b4cb47ae50bba17609b29ddc4490a3244523b5c44922290b5e3b582d6a773096c03853b7894e136a9dac39308660eea9d9c0830102)) (q (ReplayFast.packedGroup 6 0x2f6415e81151792073c0038bdd09520b840808f8d0e521e6c4128efd001e0f02006c00d0f5e2f62006c72717aa001c5ee8f45022a2f240e784a905c20404412800d1df91ebe3938bd51e8a051ca3a4727822a2f240e7800717ba12a417081010fee1c9c5f485cd0e211c9e3fb81151792073c0038bdd09520b84a24858c8b9b020c042916317a516367f893a107810b5e16b858c895b06245c942d7895a2fa408a8bc9039602040038bdd05c204040118029028e0ad476985cd01a603f45f0842d17ae4c543758be506220b5c5ec45cd895a2fa408a8bc9039602040038bdd00c20b84214844b08a21c5c5ef8be50f360e4c25483c08b1b16345ec83110b9a1c9a2c6cbd50b9a11045e8800717ba04545e480230052051c5ec858d085210b478880d321122e4c0088bcc8b1b2f545ec87f7095a2fa408a8bc9039602040038bdd05c204040118029028e3bf425084a9094e2f945f184511cd2163485c910b01fd1736a4a84ad88822f4408a8bc90396001c5ee82e1087612b46928bd50f5e2e4c2e68bd89a4b3d14256c1471dea12b43fb8bd528e62f62256c00717ba10ec2208bd1022a2f240e5808100c20b8438a8ec31e0e2f54a2487af1a4a12b45c94f0797ae2f648418ef5800e2f7421d81151792072c04082e102020c443758825800e2f7408a8bc90202008c014814701aa0c6c0698be1088610fc5f2882517bd11060178bd9057a514c129432d82020b8437540079e9a2e4c0038311022a2f24170802300520cb45e88bd917ae110405181cf038e072c5f28bcd179611341ba82f1214e2f4c5ea821504b2091c76b949688830cb42208bd097673eec5ea444185c211047a68b9317b2173400383110e4f051c1b245cd85660ae45ea8bd30fee09648ac4441a8be2f84122c43102a33c1c5f44119804600a45d94007800e11345f28115179210a40e7844117c20c6c08082e1088e2f7c04286ea800f046473b87011e9a2e4c0038bd1048a2f543fb8150848b051c79382b12941001e7a68b93023239dc38087271d860b84003815117aa029c7934151a91a2f9a003c2591dea001c1224119822a2f245ec94a5014602c40e781c703963c9c5f28bcd17962f54a26811702322e4ca518bd104b205442e6947682a304545e48101094205422e6cf2717aa0b840a385cd04962fa43a486310f623d1aa51c2bd2945529608a8bc902020532793cf45022a2f241708101004600a40a380d328d2035407c8b93179a071c0a686eb1cee000c79354a38052008c0a380d3022a2f240e781c703962f945e68bcb1fd2045c2e954a1902e3d4e2e88be8822b3d4c08a949597d23d561608bd8822b3d4c08a8f4517a904567aa8bd1022604545f385c90cf13d567aa825928922e4c7a68bdc8f5f1ebca258be09eab3d54218843b17c2524ea2f8bdc9eab018c3fb8f551ea604445e5808105c21c547618bd905722f4c10a8d249eab3d4c06880bd02222f2c08a811305c2008c01480a3039a07145f28bcd17b239a4a2690a7057a2fa45c98bd517a209647aa93cf17b93d562e38be69ea72f640a38365063a2f5a79dcbd71e762f9a769c0230052051c06a831b01a611145f045d38ba619e2170c2e1054200bc129949305c32f441528bd5028e00a41508ed317b2008c06982a917a600bc74282e120213b4e0118bd11ea62f841528bd517b20ab45f480a5054204040a3845117ca0d94769836106220bfc5e6836706e615f4199832b1eaa2f227a9c2ad17d2051c2228f52a8c3518441354918a061332967c1c91cb5205e218843b086e2f845ee8bdf011a205a77ac259259d1b7e2be81c903ca15045ee838f085a0c6c229814707761e5c77887db0f561c0c5f383f517c6167c251855b0c3e140c77a86df12a62f2c0d584c6a7f702340a3844927f63d14a3453fb97ba2f6c5c9842d06363f8a841c1471f753d161598bd89e5b037c0394e5d88763cb40e781c917b22f245e682b328b203e418d82ef02de18b45f184a30af239741df4f2d88760aac041806506361c5c3cd87e70df63d144064ef586360194a2683ed179a2f6c0e48ef498cf0aac1324bb39f5e2f62370cbb3078108862539434828f3cb45f08147085e52420a3cf2d17c20c6c9fd8bcd17b2077c0ed81e31792420c5f281471e462f8a0a3c6e1292a2f9c796822117ba051c5e894a117d20f4c5ed94a305522f4c2fb8c66a94708845ee83d317b63cb45f0831b028e2f4403181c31dc21bfc9b554a19e5a2f8418d822117ba051c5e8806303860ab477086ff291b4dac1e98bda8637038c073831aa90f42645ef4221a91a0884254949084433cb45f093fb179a10b4073909117264c74a438f2d17c2070c110949f8e461ce46994f2d9e5a2f9a110c22117b13cb679683f317253cb65f38bd903aa077c0ed81e3179a2f248418be501be0f941ec8bdb17ba00fc7969164a93b3b2c03b549b85522f5484f8bd28df30d4437c549581025252a4cc5f70bad525e37d8076a2c717dc5ef47f781ca038418dcbcd289a2e4a110c1c303be076c0f18bc92106458c5f24147828e1fdc110414786362f240a394868637442c18d5487979a4fee0ea8bd8828f2e4c0a3803d27f62f3a0a3c14701be521c77594959796076c5ec431ba89a063c18d8220828f52540a34fb18e521e6c1df4147a8f2033412980bb1f62051c5ec54958672) (ReplayFast.packedGroup 6 0xc6e2e68b93042204645e882a504b21fdc9e74075842204645e882a50b9a2e4c12c87f7085a01d216cc05f1d99046669d806b042217345c9814705b22f847728bdf06360b645f082110fee2f9c08a8be90b9a2e4c08c949685c31c9c5eb42d997ce08442e68b930b962f742e28be9054e18c417082d90637096c5e78bd71dba2f6216cc7f70b9a2e4ca2b8037001200fc01e880d17b62f3c3cc85b704321db411e826f05b10b86318842d0b9a2e4c3fb86fb0e0a1e443d8854a84232f545f382e10422172c5e842118c9a2f845ea82e100da051c3a08211086210ac5f48bdf056a0234069421197ae2f545f3821117d20d0c3a2421197aa08445e982a90c9a2f8418d85cd1726017c3ac82151e8a1c523acc21117a608545eb8bd517ce02c45ec82b306e61d1417782e717d218b4137875a8e8308445e98215055217345c98bd70c9a2f8418d8bd505c2017c0688429089a113c5f28be90e2a1c9ea3081cf17911c5604187170e2a1e0c3ac862118ce18b413782ea842317345c9821117ae095c5e78bd5291e352a108c64d17c20c6c5ea82e100da051c5eb87410f2a1c9c214844d088e113c5e78be517be2fa4108808522320ab476187af1c3d1d065eb864d17c20c6c5ea82e100da2f9c2e68b9300be051c5e9808305521bbc7618f450e82034c214844d0e2a2f943d7d461221e2f223a0c08d0b8617fa393c64d17c22f54170806d17ce051c3ca918b088e521a326cbd517ce0f64170c2e11a4a2f745f385cd1726051c5f0864d17be1d045e9808b1ea22f443938e5d0c7a2fa484c82ad0f5e462c12b8bce8e831c9c3268bdf17ba2f845f3874117a20ac45d947418b9a2e4c7a487930e822f9c10a874517d22f6463382b31e6d193632687271e8a0bba72ec147229a1e526a6c2af1d6919366928147011a3d445e88bdd17ae523c5f3863d17d22f84323864d0d8e17345c982ad0f5e095c5e78d4b17a639745f2842d063614447f18bda9a970abc8924d2597ce03443938bb38bce0bba3eec2150eb51ebe2e68b9306364f3a3a2c63d25791c9ea2c8bd88b9b17345f346df854e3b822e6c5cd07c22f722e6c6df17aa516ca238bc907e62f84a268bcd06364c74007c42d038e129c2e6800f28691b7ea3687270dbe2fa2393c3f317c2051c393945d17bd1b7e1f68bdb07e62f84a268bcd07c21b7ca2e8be527f62f7a393c44b056a51a22e6c1c7094e1b82256c42d1f0111067ea8be485af00f406a8f2d00e22f3412d80f917a9092e12c87f71e8504565f385c317ba0b5c07b8b9305c22f545eb84410b8a2f4412c82a5179a1fdc03b8745233e1bec39d80b1022a3b5c0f58be504960d9c1888ec117b10b5e5f3872717ce0b5c1f78be285af2f9c5eb82e117aa12b41f98b93054a018c2208bcd0fee11140a384d107ca2f6c01f8f5517b2457406982d7011207145e542d7888a051c069944f05ae3b7a256c5c517a20964a258b92888351345c9844104b21c9a220c7f7088217345e986fb095a1c9e2e28bd08b9b51342c6c077172512b60a38bd905820dd47c34441a89a2e4c07d8445028e022c15d8f031eca01b45e48bdd030e2f8c25380771eb242cc8b141198232172c5ee432d8c260a7a08cc43707261e441dd411588720462006cbcd17260454006946e85c33cec5ec411585ae051c08a82b51eb90b5e0468bdf17ce10cc08cc3d917b900367aa814700d600345e8411597aa2f645e68b93022a2f440a38f5528a60d9208acf55028e0036008831106ca2f62003c031000e2f7416b8bcb001a10a421c843308822f92006c00d022a2f32006c2e1065a00345f28727289a2e4c08c879b0e0a01da08cc00717ba12b45f4800d17ca046422882d7179600c485984418f5e2f7a170c4ad17d211045e8800d17ca008c0148115179a51346a58b9304b22f5208ac32d095a2fa42e6800d17ca1c9c08c811517920b840808d4c895b00345f2832d0e4e046416b8bcb000e2f7408a8bc905c204040118029028e12b45ea8f6717c216345e681c721222e4ca34844917be0214388458d865a12b45ea811905c2001c5ee8bd906ee03e417791b50c5a1f743cc44ad800e2f742208bd1001a2f941968727023204545e482e1004600a4a24858d038e2f34a268fe717263e9c5f0432d823211045e8800717ba0cb47aa8be917b20acc15c8bd517a6512479f86ef17c21d243cd90b5288a2f7c2b68bda865b0b5c5e5800d17ca14645ef85030232001c7718bdc823300345f2832d06361fdc5f0811917a90cb60038bdd022a2f242538be3094200345f282d7179604040118029065a071c0a58bcd289a16445c98d2517be0e4c2568fe717c220343cb8e7728f62f5a256c0d121710cb62208bd1000e2f745ec832d05660ae41608bd517a62fa404182152892446a196c4a11cca04545e4844117a20cb45eb831117b2001c5ee84a717c6051c75f8bb304b212b275fc44117a20b5c5e5811517920184170802f22b2387c5e982111d0a0bc45e7909f04de0d9c75f8bd4865b1284196811517920b8408086eb1ccb00345f282d71796008c0148147010a2f7c2248519253e034a196c00d17ca0b5c5e5814701a20cb40428bdf1b3314642b9432d822a0cb45e44d2588923992412c4490f5f14642064727804600a40a380d50636034c2218be0801b00bc0068bd117b20af46cc800d17a2)))) (q (q (q (ReplayFast.packedGroup 6 0x407480a431b8cea49b457542d78d2a19d416b8b410a6648841aa82f1a4da2c9a16bcf0f103a1e343da8675054a09c69368b1d26362912125c6950d2e2b3478788130fd61ed41258ad904e229b430582d705c319d4339814127a60b6e18682d987424d8a138c69704962b6478788130f6a1a54566827105af2b1c152c4d5048d09c633982710742202a138c6970ce6092c56c8f0f10321bcc40987790fd6202c3098fcb0d2e0ebc1d3917d0c1219b42d9822704e21b6456d82a5056b184c9f682990c36233a152c8e1111609a45a442718d2e1a3c56086dd267a098c7138ab484973c3c40987b50d2e1a5456686730bc6092c56383ad1015092e23484d50cf614cc24583a107462b642dc86010c32228c53683531569091e23483a30a66122a122c67524d908be00e812b1ebd050e11b81430619054616090a4828f042c9c1411981ca1b7a08ac6c3038101d615a864305d901c60738fbc80230154992400d81be25c2003c007062205445e8800d290651f2003c5cd0022003403a800717aa03fc1538114800f05445e8800d000e520c5e9400797b205445e8807102322f242e68b93002201d406a8007028e087c1088bcb1dd600f45e782871d0908468548e850eea14e463d415197ae08442e68b9300ea03540a88bcf1dce1bf439f800d17b20a945ea837305d209bc1174211801a0ab45f482a528d62f520a8c00d054a526a038c00d0b9a2e4c0388bd1054a0ab4154825717aa2fa45ec8bd317ce2f3c5eb83730c7a0a1c174407197b2003405982468023003403a80f917aa0a9c5f482a528f22f42006c07500e200440069089085e10c45f28be917ae50145ec400d8b9a054403a80ff00e20034a49415180e200345ee8075017a051c40b8150802301c40068bdd062208445e8824502322f2403a85cd17262f8484480fd179a00445ea4211801a2f74a3b800d17ba10c47a9400d82322f2403a85cd085a10ec21c8be121122fa40068be480e32f641088bd100e2091ea298119179201d406a80bd0b9a2e4c1298e3b179e096c5ea8be701fa03e42e58be1179a2f74a42909080e304645e482d70c9a0b5c12386fb0f221d445ec821117a201c416c8bd504e20c8419482db17ba092c5e7907b17a6087c1968e84849701d484480b9016e001c12584ad17b50b6e03a81191792073c5f281cb17963fa42e9427180ea0b5c08c8bc903962f2c5ec821117a201c416c8bd501aa02f42e68b93000e051c16d8bd304e251c216dd0a903fe0bc216bcbd904222f440388119179201d406a85cd1726017c76f8005007a1bac5e7831105ad01c608c8bc900ea035405e85cd1726001c0a38083010a0204055800300162f4c5ef8bcb00e2087c85486fb1d0a1dd438f86130a26053463d93751f0908465ec8119179217345c982db06ce084438082e10e762f340e394408423084412342e186ea2f5a16dcbd900ea02f40a3836085b304645e4807501f22f340e380d50b9a0b645c9421197b204645e4807501aa17345c9805f04b2095c5ea8be7179e2f5c07e80f906e62f845e681c704221f9c77086fb1de24dac16d8bdb001220341e98bdc842304645e4807501f22f340e380830102514410842db80ea03542e6807317250b5e10c8075017a094a125c21920fd084603a8119179203542e68b930106002c5e9814d231639dc5ed870126d5046608c815d023208445e8869505ad084608c831b04961e4403a821101f22f3407e8be10232128406a85cd1726001c21691b521662fa45ef85f717a60aa438681c9104e110216bc24b0f2201d41088119094202f44028bcf22223c6c25d820f17ba0c7c1df424b823201d42e68b930422092c5e886950df6035405c80b7000e0b5c9b58bcf17b6201410c832520fd092e37d8075042203f45f08119094203542e68b93048e095c5f38bcf17ae4dac5ed918b17a60f4c1548bdd085a5184386424780ea03542e6858c842304641238bdd097e2f9425a8be30b9a2e4c5ea821117a201d406a824b0e721eac16d8be1085e15e422c863102a10b6e08c824717ba12fc5f284b517c601d406a80fb179a07242bd81f117ae0d9c5ec831d1f85091e5ea821117a20a942e68b9304b2046425082db0df61e4476b8247002a0ef216dc5cd17262f542278211823201d405e815d04222f7425d84c32221084608c815d17aa01d406a80bd0b9a2e4c10886fb27725152108c11909421e441df843b29010466a328007028e058403a85cd02324224a31416d89ae136458c411982da04645ea416d8b9a2e4c003814702c201d407c9466823317342298075058605b407f407584221fdc03a8bdd05b6046422682e117c9046603a8bdd0b9a2e4c108811917a209645ec814700da421c5e9854b0df63b5c377454b8b9a2e4c1088119089f2f4412c87f700ed0c6e1e48bdc85b70c6c5e9807517ba01b40a382db210e2f6216dc5cd1726017c10887f702322f44152807517ba111c5ef8259089a2f9485787670a962f842278be90c620b6c1b3831b17a6051c8088bd886370c6c108811917a20a942e68b930fee017c0418ee10b9a2e4c108811904962f42326c1c717990c6e03a8bdd28ee0c6c5f28bd900ea2f74036843108562fa45ef808d1cd1152e03a949286372f6403a8bdd00da051c217843d086a2f845f48bdf05823b9203ac07517c20c6c08ac11517d1) (ReplayFast.packedGroup 6 0x1a1426c852f0d3a25dc409881110361ed43de87e5284e44dc255846f0b06011c0e3811f01ce1c747b94be185ea3a1a5efc61b23b52f7609c83af09351c36302870c97b71a2479491270d992f6636d853d20e6405a24bc3a7092d2f5e84a869e97ab14f47444bd38a6648725e8c53d27f918be317836a8b4707f42d14bcf888a05422cec59d20bd2f3678f9312979717a491d4bc988e6489c7c8431f8db20c7a5d9c60724912ebe34a84ca97270ce49cb81371d512d869a7840901a6159e2b3930a96bf1a445d7867890e321c4319475381061d4a2cec59d1cae16825acc2b305d602ec83b4b4986763f02547d06f0f650ef617b9272856317a41de82b1151e1a0c34f88190de62d2431c4a8f8562136430185e3151d2d262bc883094d304cc0ca42b18aea0ac4a1f8a930a5e19fc1de85e3155a180c9f38a7c919718442df42b1969218ac5a483bd1526134c54d88cb0d2a0f2453483430bba0ac49d483730bf52d261de8a9309a62a6c46586950792178c55683431692089c5ac8e450bb92d66549861b0746463a534c34314d22d2696e89b494d3178c5568603044e38ec2ee861b0c6a20043ff87eb1c6e48fc2d848cba71212542f193a4877b15d453484d909a617a446388cb15362d24a1f83bd14e64e249c5849505ee190c0938219250e00d21dec5e90aea2d24a1f834314d217a42ba8b49287e181426c85e909a62a6c26885750d2a0f241de8541241e4baa1dec4d909a62a6c1e4869506220b0c1de861b0bba4ea42fd93e506e50ef626c868b0c5a15d41de8e82969329a426c85e905a62862534c2c30c5a4f8453f85e915262a2c2f18a8f0c062d2424a8a690d0e43d440c88110de638dc9f7861b0c6615e43644b498bc62a4c5458695079213442e28b4906863c3418793890cee4f8c265816307052d269d283431c760dcc9ae4b4189a6471259fc66521ee17ea582c8af0d46405440e85770f1a4c4a56dc4d712b12b362698246954b14cc77b4a9d8db240f237ac4690d0a1bd2536c42d212129560e381ec92e325c44d48351134d25c61aa8353138d14760d281a903ba1472470cbf319451f1607990c4814f136c3e187c50f221ce41e080b1014e07b2467c4390af6128c1e0940109b5228e3c986fd0782029c039482d886a15ec2ad4827a36e3bfc79648179a663b1c7c5480b820a4202028c1bd00a206ea3fbc05700a606fa3d7c61320c91e6608581a68f2b35042098c188f13042c0e881a685e31b1417885be8f07120423f8e528edb1b5c81e4767a5f619e23acc4ed1ec11d163068609153d1d063068aa28e7f112c88a47278abe4c2a38ac02f003a08f2386c4550c651bbe30793d1267a133488e465d8db2185c171865c8dc7189c7d446dfa5f60c32338c3a322f916f62f185bc8c9b008400f85dd04a64ea4068908c8c874e8c9c445d3846e04f418645cd85ee0ce480f45ab88f60f2c265458d86723f022a5c3cb0ba9130e02b804d032112ee01a81272195125617b83391d5d122e10385a4889f0d444e64441859e40b21decaaf08aa2aa21bac08d089242821b9c6c107090cc60ee9280865b07743ba43258ce619dc198431f85c60e1218dc2a922b10bc61d583b3092a4bb2138c2fb025640ca125c6190b7d091630d939c829305243398d9e8293092c34a86750ce6052412282f1063614e418f832515ee0dcc1968ea1107a1e346b0827115190cb617a86810ce61504252851f062a065c3b88779261a0cb21b9c6a310261de418e832d9ac22a32192c24b048a135435188111c6e3a842a0831b0a7219cc28f8197048a1354351881d0f1a19d434a824b02920c7c17883251ac229dc9368aeb263628b2192c4d51c72186c35188130ef20bd41a7826327390c7e29c8b4f161a481c3519015102615043bc851f032e3c141a89294863709140a4869506362d3c5b592070aa2405218dc2f11ac20914125832506362a742a8901286371a541258325063e0bc412285330cf624941d085b90c023c5c451835306350c96122824b0d2a135418fc31f15190bc612291cd05e22954339853905e2052412283731e1e20443b788130ef2092c3408a2d05ea0c7418988071c520c92178c24b048a05241b991cd1e1e204c3bc867305e20cb429c85e3161a0c74552437389aa178c5a7432d8292178c5b542f185e20c960a486750bc64a52178cf0f102238dc122814904961a3c34083671d4215441788b0d160a177c30c85391ee10bc64088e371d42155c40e878d0ede204c3bc82f506a23ca47829313054a437c16282d10dc509160a4869516be091459382f10bbe3c3c5268b61103a0b4c3c68f2915fd0bc634a814916be29341788d6115290bc634a8245164e1a0416bc3551bd2406c3c441498d02052486642a5862a12947504149849619ec34a86810ef21ed416b8325054a0bd417884d508d21a8c86f90151c7219c4408814b029215442d5876f06260ab419686bd284e24941d2811f0e321d44395826503360d3a196c3491e0a0994398819a85e3092c15282f50d2a0c943bc86750ce60cb45ac853905e23c140cb851f06e615049824373905a3e22196c67b0a5618243fa82f186a20bc2152c69504960c9457f87b505490c961928b3f10610c963bc8af705ea14e433a867324da2c741a8834b032e4074418431f8cea2cfc9368b1d24b6291218ed30d032e)) (q (ReplayFast.packedGroup 6 0x58225dd419078a4bea0c4c9f10312327a222c44518e2036c5f5444581ca03645f6440780ca10ec7794189831208640c189f1009a019c76e8e3b23260f6c1e29397010e023447041898312060c4f8807b009a019c15f8e451dea173c3a385d1057e08647b1833907ee11145fd8e690976034c1c681db0c26383c2fe8ea30f26101c63547938f2632ac21a8cac8f2710e42198cb4880f36cc6458793191e1e7420984070a0a2fe25fdc087011a32a45fd8413196d062610c89f107be05fc0c4830b2196494ca0c4c778d2e1d1a467c487119d1d1e17b874693e30fd41f083f3030608640338dab1bd6432c0bb8c870a8246942d28c7713e232e46538e0f081e32ca4f8c339236227c42518c8c98ef150463c857b18ed31e663c8cb8990f37ac6d58219009a178c2e482f7219604ec0bb8f630b8a17a42f383f507e6060c0338e011c0e021c1488cbd1b2215a46434e07843237ac0338e071c1f02345fa8b929c0f36ac1f9818311c13806700828727d93806700808b010e43f414d86c10b4d38068d8806717262fd47da88e098f315f463c4deb809a178c7b185c51961379671593949b670eec6464d918cf233062408db2997b1d6423d91d8997707f429e81ba990f32f465d8c871b2233026d9c47f006936ae02685e31ec617140b290cb19634ea49f64c6989b229225fac39d26892fce26384790add23865f988e117ea105c658418387da060a0a6cc69029930ae6d58d2119ca30ac2c08e86949b135426c8a4c9b5b0d0c1c14d37885a10c42158e029a27003c6d6415388763ec40a94c4194ce28641678a40830731046898c41219631040c18d3707aa50641854d918c6238ba69bce3b02e2327a689c2bf1d911c46218863108b1060e3888d131c7634dc0c18dc098d3129c7d8471187aa0fac3888d130432094c71d82a11bde003c6f24711838e31041f583d507ce08646348e171c0e040c2538d13275220141298d911b660a8415f808301ca1c4421d8e1c9a27432c620c12700ce08649c38ff11bd60c447f483eb07aa0f9c8068fe7011231047038e0f0866344a620cc4100fa02240be8ff11bd60c447f483eb07aa039c8078dcc9883021c0448ff11bd60c447f483eb07aa0f9c0598d131882381a689ce010f2e39dca1e8edb1a2538061df8ecf094e384a620cc4108223802807c1c7085a003c37581071a25403634b8dea9fe305941838c969bd73fa41f583d507ce08641298e3b02ca0a840be8c9f1b9a37ac0078dee9fd305dc0be8d2a9fcf0c1483f4fdb81f20ddc1764fd58a6226727b6c20701fd38be7178b7916d2134c5ab4db1842a0aa41324ccd9b6212a46d44cc78c2609a42fd4c7d801e33a263ad49d029d31b663681cb038e331a636cc6d038a31d2637cccd18fa07146374ccd8396071c6664f6b811646ba776c0811dd939d62528e648f8b076c7ed46ed81ae4f3a292cf6d071608140a8404b80ce012c81d42bd809e0ed210fc1970dda087c15c82c10a4a0af4104816b03060d7406180671eba01e498445ff8a6627b2292c40b0bfd0af60cb86ed043e075416082bd01a2149436287c527de15c23e2c51f0ce63daa292c2b9058217ea10fc16b030603cc0ea80670f8a08341bb821f2846034a10fc40906ca087c29185250d8a11442fc421f8812019c240847f1c3e087ca108fd4843f087c7268e750c2601248ea47c583aa08241b046ed832e019c07987c51fce14e47ea808d02a21bb42fd4fe78a723f540ea85ff0582054486b820306c13f5606284090a4239a42ff47c58a7203cc033808b0f8a10242908e690bf21bb630986ed02ee3d7a0dcc1b9038214e49934fbf81060a8c7704fbd8d8a1b049524fbb8c3217b42dc934918513ea633a85d69f4f18243068aac9f1b18144114e418ef21f2c1a5866f1c813a46748850a9eab3d544094f898c122b0a7c3c5e30b753e16225840c9b871f4c3e887811076370a7b0c6991ec13e06131933c9ee718ac2fc4f599eb21ce27b8c06d07fd3d9e266930f09953d862658f5d864a0af470f4ed981864bcc76c4f598e46399276cc6991db240aa7aac7b5219d19a64118ef71df619a47614dc3a6763b0a6ddcdbb1b2618c46e142ff85fe497a5e6cbcd0d453d4e2a0814526093d4633a84ca86330c641ae4f4d822651fa28ec51d0a4504e62a29014825304a409c80349d0f07147434f478c0e49725e9c60917a52f3e07d8bce8eb31a543ac4f45838a4d5a413c03f104d3d0e21c9488801f039c0074f3f838e054a79dc0e723193cde34492169e4f020c9ef4bdd89ee2f725e8c6db17a1122e230848a8f8b019c3e24f17885a3eaa2a5c6950a953a8e1458ea29e231794a1c407581fa01d2783c0d71f7d3c0e01c93cc9dff128c9bf4efd80d64dea172c53705c91e260d687889deb18442dc4eeb8c1e4f42773c07f27653b8e23893d6835707640d54edf81e23fb276bd13320e93b4e03393689d9b14a49474ec788f2491a199c2ff06653b0e1a8834a9d83183c9a14ebf8a62403275ac0ed1fd93a960769178866314641984e8980ae3a92743c0d903d939960e593c29cbb09cc9e34e5783b6421a70fc6732339365678e85b29a9714c41d184d9201d350609d928c9a7714c430487f49a4b14c4a144ca38a9241aa60cc6171f952fa63b9831297cf152477b4be58d1e36542ed8be38b760afc722458388d2) (ReplayFast.packedGroup 6 0x502c31982d508a60fe41d0940322a2096c5d646e18a820324063806d00d601a42ee869706c6152c64d46c98ae64a8449886830d3a204471b88130f6a01b403586c90c3617642f189290dc2091c48845738ae64a84498457389a2172448c84d5122215cc03680690dc2154425184a5123e32bc481905702f20f942cf46e180da01ac8ed861b0bba19cc9b2457389a2172448c80cb018e15cc950893109aa2444357c13b1205172684585410b4624c436986ae8b4701b40358bdf23dd127e06580c7125a214c24f85c90a7a24c434186e10b4615cc38b84d120491c5e37089190b9224c434e88130f6a1d1c38b939112211d1e27887171221168e496849f10a6117c36b85a28e2f14f436b9105048e24a224fc853125a222c89989310e2e1d1c24f89188e8f4b9c44547178a62114c34187171222136434e8e81102615042a4891921160fbc1f18fb917a624a238bc6830e2e3a042a085491232138c845471789ae3a6c48c449f89da019c24f46e180ce117c273849e8b93117c03385f109f63dc224fc5e71ee1120e4458407a2664b9c49843f58d0a1a1c46a43bb86a626d2146c60105190ca633a86770bb649e4a0c418389ee3a5433a867702760d0c754849b0312060c06184ef222206441f683d50bb50626033916683073a5433b83430306062215fc05b1fa10a362fc85fd057642ea110c60d115d06265ee9397074e37920c1c2f91d2905c629f849e82a72a2c54a84d5151900366ee8dcd087237346958dd7192e00345df414d8cee0c32060cb710a8a2dda059d2d51d4102be8b081c0809706240998fb500ce013410c818902fa03041f0804b054239142e485c502660c140b8814518ee0ca4638807b07e6179c1108311016602bc0bb81830e8e054c625828d020e0534621428d9a02105c6074153816602bc15582a7051a0afc1dd84a702a50eee6728d4d19b10afe0838edb029a1c8c39c8c2b1a9a309420b8d88851b0afc76d87290e461e6c39c828d185635346c643298f324d8215fcce91a9a3372146c4ad276a37d2110c311016602bc10c93610f320afc15582a7051a35346d48daf0442339a15fcd111c320884704428d9b1e336c6c58221820e0532025c21900ce1b8471d8e0f02e208843708e3b06220a340c4804d0182178c09385e700964e9c0998359034a3d8c14883f302ee073c1f081831bfe306c1dd80dd01ce3052146c1cf0952522c7a1404b851a062410c804d01821b842f18133024e04ec7b185c502fa38ec190832907e605dc110854107c205c40a291a518e2060c033936100961e64241859b071a3ed409d85c50bce2f2c18885410b4a05148d281cf168a1c5c1fa82bf080e115c71789f08e2f37fc0e78c7d18361bae08384a90ba9120e0168087090643f4290428d8312086402680c10dc2178c7b185c51c760c84194828d009617e2370c171028a2fac060804d0bc617143c942bf857e03a464342bf885e073c03087951a0a0afc6648cd90c62020c72d439d8a321dd2110c0c10312013410c80670b92049c099830518be1b84026818302e206240bb8c7101820fcc1f085c9043204cc1828fb5044210c40a2839d038e1d1c073817d00ce0eec1888253018603340688cbd1b2215cc61943bb80c21e5460387170dd61e6c00983bb1a0610446024c0780fe02146034795810237423a3c1890432030418285c900950e763a38c170097023433c839d00951d1e208840f182508861108d3d1a8a19e460e87948443071c1108c3f2762311c62284a70baa19e40838e33181108860e3807f01b21d1c6fb8df1087608823a3c07f08261d1c7028dfd0cf2307628a8449261d1b8606083e107e631c40c4817702e2060c2e485c502660c147da8c1d1c3638647048d471bf2312433c84a7038e0e3c06c84130dc238442148515261d307660e8c43001e312e6fd84171895310e6f984171885307669f841718390fd61888145043217242e28133060a19e470787991a6e31bc1fa80e919163854701800f1a850fd61fa8db49917021403087170dd61e6c08393b51a091e660448e431b221e62643c0e71a41306e60d8df098fb33fc60484131a0d317e0448d91035117567d8814e857f339463e8cc4818301346438f6303120864093807b02e2051403382bf0d2e094463b80c106b2506c2ea4c3599ee37246958c350396317a2eac03501a60f1488b40c182e2051410c8183057e31dc1288697009a321c7b18189060a04cc093817d18e2398c03380c1197a00d46c883c50c260fdc2ea8e0f1eb6186c2fe8ea318660d7c4fe855113e90afe0268183057d321e0c186111aa931e694f859e98e305fc0c44c5f808a3e8a60dcc3f082637f25fdc699099619dc25d4bf985960b4c5574bed8cfa19fc5aa4beb98ee4ea25a2c08300fe021461349f181ba039c60d48e185a60b3c4c8479d89e214ec24f45cf8a660e8c71a4189809a060c2e7818906720afe10c8253057e4ea477a8793a7da3d8a3a3c38f080d173e8658dea89774a1c6a843f59a26349a0c4c189061619dc2e283e107e605c40a2818307ea179c86588051c761d649ca84ba8a97152c25484a51bc1152e6f184a71bd912ee62f8dbd1b6e36ec6dc84a7090e2d120c4c219009a019c18582f704a6030c15f84ba82e30864026806713e206240b281710616044c17b825309de4e5c06682bf0a96))) (q (q (ReplayFast.packedGroup 6 0x186c71b878d08a64fbc1fc84fd1d423ca4963454780da019c27b88fa89571a1c876449180d2019c27b8746829b0d1c4a340af815e017442b84f7015e031c05c806900ce04ec0c6820d029a4652057c05d031202bc1a38133061a251c33b8d9e815f02bc02e817904b604cc18686771b3e23bc87a83510de10da627b8e9903cf19dc804411fa2aa22aa057c05d04b602bc2ab92a7111604cc186924f0cee367c4a388ef127e18242988351237902be02e825b02660c3433b8d9f110e0b4c4a2405d82f2124402e811f015e079c036806902660c3433b867506d2134426a84cb11110da6343869d10262f4c40e878d10261de412d84ab22ae21f4448836910f512ae40e878d10261de412d82d3059624144c088c306d318648fd41e7815e05e408f805d0586124406480c7254e222c26c813306b6179c343825b0d3a204c3bc806b00ce2ea443e83511e0a47045e2882118c502be24881e7254e1244099818903ce05e408f8687090a031c05c80230032222c29784d90d3a206c3f284ab06d2026c05744ab831208e40bc8491023e079c25586871116136434e881b0fca204471b852f02661214034806706d206342768f0912a912ae34386f5111511be34e8bd310250da60f281870b0e114c37041e782f2047c12d805d0922079c40983691116136423788970596230c11c8bd3130111be26c825b059e0b4c43d823917a622421b4c4ab0921079e03480670d42134426c81e71115047e02e811f0295090e23292b28297062412d83470f7a262a08fc05d0922155c08f85e72856222c297825b058601ac03480670266226c0c682cb17462ea426885a3118e0da411c8469243e261208fc55700ba0b0c242818904b6061c44d82cb118e179c036806b00ce009c00c8ba907fa08e41da405d8aae12440bc80cb0192031c035806900ce0174099846f1136151c250868d0f2a063426884fd111614bc1b185711e121f04651854920d22d045e188370296039c6bb803b0f7e090c08f479583ca07f45a0888a8a8f155c0bc849108de096c036806912ba46942a08795225511be12d868708de07940fe888b09b21a7440e878d06dd11be343825b026601a4033818d09a213f4276869d103a1e341b5825b06a223d434384d10d3a204471b8f091115047e03986fb0dfa3b1408f800b08de151c3f3479586a2242a2d1c50109da2572248c06d00d21e54248885d234a15042d14491909a1e54248817910a63984033806909aa1a8440987b5111641c408e818d0a5e44dc1d0881b0fca21b48a68de707de424c03680690a82348c2be8ccd1909214e3ca84d5109a124427e914d0192031c1b18da2909b124412d884105a621b241fc0a300e51f86036806918ba31342538c5a8f7b0b4c44d47958aae21d23c9cecb1cc9124624287931cc2222c0bc818900d2019c3ca818d023a0d1c036806710ea12442f392928f2b134428084ed10ea1a844088e371e1221723c9c4fd08be1b82248c4d921b6124237ac6091a951b86036806707fe17b4959417982f221222abc347031105e60bc84ab89fa019c03481e783fa3ab20bcc25b1116155c250817909a2140427b88e711a62b6c342852f08d21bd440988110f6a1ef489b80470f261b84255846f03ce3e3a3c9c549111505e60bc806900ce063408e86f511a6019c03487478276063237ac5571116062426990710f76206c4ac86f48aaf05e4034806711aa13b40c68133109105e6445818903ca061c0bc855711aa48bc8b7854111a644cc47384d91cfa450a2abc18902f2061c0f2888b0aae1bd61a388e68aaf01b40338adb09ae204c40d87b50fca411446c90431906234a24fc06d00d213b49ac41898aae096c24f86f50e8e062442b806900ce1c5c445893715b620743c681e5262623ba0c4c6f5018e02e4276878b031204cc1064747818e02e4034806709ee06240c9813504191bd637a849f8aae127c4a385c989ee04ec0c44557893e17242ab84fd031204cc43a455784b6127c2e480c9018e01b4034806711161d1c8d88133031606440f284d109da242c1ad895d06a232246dc836d0952155a3a3c49f10ea17262e4888b0deb13f40c4806700d2064c37a813304b60d4442646f583ca45b412d45c980d2019c29784d90b9207943c5818b0e8e047437a45c98b9215d43ca91b1223e1a044bb806d1cc234a40348c73095221722e4c4d904b617243c9879507ea1a7440e878d262623d23cac4d90a5e01b403484ed234a06242a0811d0fc11e4e2e481e50e8e1e2e034806709da064a3a3c06900ce217438bc1330315172626c852f00d2019c4ac846910261ed4246811d228211a429784d912b2204c3da848d226e011c08e881b0fca12842ba80c7017201a403386e10b0e17249fb86fd1d8a062c1068417023e040c0828bef035e31aa370c3f512ed1b260e481ec8b9301b40348067172e12a45db457382823ff49e945578f16450a24fd1310bd2032406383631b81096e203825b0192031c05c806b00ce220c17788dd06c64d1c6c9448380d6019c5d2440780d601b42f3917284b7096c203848309da2462203c88b093e101c48c449fa11615042d1924084b7096c48c84e70b91096e27e8573093e4a8449886c90aae1564341825b0c361b8212dc06d00d2096c65f84a91c15096e34e88190de620fc036806b00ce178c49488830c06) (ReplayFast.packedGroup 6 0x47481748978a7a07f40dd81ab031d2246314862b01a5222e33e90e6910f0ce444348898742500a443c13b1d51220e24e802508ee11d411b8231006921f605e8e5e90f7007c13648758a524f6a436c0ef05dd00360068f6a90bb00345fd4799801a1e6242bc00d1b21214e0068cc08977003425d484d801a383a424c00d197914960068524908300347444129801a04a23f0c00d1f751efe0068ed885ff003417f47bd801a2d823cac00d179d1e2e0068e568f0700345c94767801a2f6236fc00d0dbd1d1e006878286eb00341ba42f1801a0bc238bc00d0ecd1b8e00686e28ddb00347724011801a0042375c00d270d054600681508ca300349844647801a4ef22e4c00d271d0b7600682dc8b6b00349cb45a3801a478a2cdc00d260d0ef600683bc8b0b00349714557801a4bea2a3c00d25dd150e00692ec89ff0034979449f801a43c2248c00d1851120e00690c488b700348514407801a429a16fc00d05bd0fd60068fee840300341004385801a39a21c0c00d1f5d0dfe006859a86f7003472940d3801a034a1bcc00d08b500d6006803486cb00347154363801a38c2176c6bd074611bc3328667220e468a149d0490cce430212bc53307461bd43328667220e45f2122c2630bf5090e753927b24cd027e04f88f300a6232a0d2d32d030f03bc176414b801a33049c680348197098c12240c98276410a063c00d027a4bf205cc0f92375025e36b9202804f093c954400d804e00341a2800d092244ca036c2ad0dd901ae1a186db1ce50036013834309fe003442040698c124d9a033c6771ea1003600686c30d8a101c44580270686172403384d109da01ac9c59389023a05ec9e58069213e4c5c71c406b818e009c1a18067012e003436180c906ca0e1c0bd830b0cea01b40358e3c812f019c27680270686101c2d1888b0196032406385710a920d946df4067804e0d0c27f8875080e009c1a185c900ce222c26c8027068613fc42b4069928e41a44ae4067804e0d0c03380690326009c035806726320ddc6de400d8a8e1724006402582960c32011c141201219dc9e940198282402433b8498801b101c1c2800d0aae061c013806b00ce0064012809707020dfc12b8d9b0046178c11e402380d6009c006809706fe01a41bd832f070a101c2ab818704ae1b643a38239018e032c2b880b903ca222c036806b004614c423292b302f60c2c0d286770cea177428f861b129a0de476b4097804e0d0c006806b00ce006401280970d8e090c6cd85b50c2608f2121c0c901721e54149817b06c60baa04bc407001a02e401380cb00d6019c2418d59012e44e4171830f02f6090a1bcc3f50b09025e01380c901720bac3238650801b009c1a18187080e0e142ab82570a86101c3a3849f018e101c0658571111601ac033878b04b200346cd83ef1a3d003606384070196009c2b886d91116032405c806b00d2008c04b837905d60cbc13781a518da00341f787170dd631cc2be8c908dd701b46dc8ced08721baa006c02706ce01b40348067001a325c1f18c348a87009c06480b9003200942a186c68f1701ac68b80df00da01a40338d1d0dc30fbc6b842578196031c03580230ae20c240d286770a3e25346b782571aad150e1c582930a860baa0c3c187070a101c44580270196031c033857106862e7c5de857d0dc1061e1c284070f16155c06580c700ce008c0bd81870616069433b85710a3e25345de4795804e032405c80190ca20e0414982eb220a3f423c5c407070a1d1c033802706862eea3a3d36f12751b860f2802700d2019c370834303151b860f2849f03022ee403383ef177d127e013806900ce4f121c2c06d00d246941c2802700d601a419e8e1f093d0e1606380c906ca0e143708027068619443c546e18192031c1b28541080e222c013806b00ce13b41a18dad225a4c6434086e10d3e136440891c911a51b8637088e68e2f21d48098848870b009c06480b90d82183c30982eb06860e12378c54512ed1b8601380c9018e02e4035806706220d946b18bb504ae09646a98d9321c237022abc027068613fa2a5c2cd1171101e20385478686009a2a1d1050479101e27e840689ff009c034806703f61c5a248c4ff080f009c03480670412064a1b1c6150dc2191495842e78a6e40d212dc1972621062621683c082f3140c206414d8a06066a0a5c677093904960a08170823f184c363402783120ce401340af85960d5402ec6872445009e0c4817900ba02bc01381250cf61a1c18382390296047c1d686f10921047e036806b128a22ac08f860717ae186c2f185d8829702e406482e704b618542f6897d1ef6221c455860d11160d5416585311ca9049602e8189029a009c2f18546804f02bc113805d0312032405c80270032009411e8307068e101c44d8947130a13dc248904322de1bc44ae83a10c120d8c177898b02961f842d987f30fd61d3c40082610c72038c092436392ba25ac06580c9018e01b4034861720c6222c2b5854306c6152c64e4407880e05e434380af03120c1c11380c901720bbc2ab84f7092245bc37883a10e8e26043048e488e8f0e84343825b004e0064302940312aa224487a82d3103222e43f0874d08ae049413046f19b8e1e74730455782f21a1c12d80af044e0174036806b00ce24fc44389450c0643d4169940317ae204440e88b90742)) (q (ReplayFast.packedGroup 6 0x188c8fa4d219a4226d26a5c3510fea1afc3c3878123f534fe69f8aac98b336742438c589a7f2dec84b8b3a9a7b34fc69e4d478346147a5fbcbf71a8b214c28f4d439a8607ca2aec55d0295350e04d80bb0ee934fe1a9835515e134f653e835115110e7e33b839e9a6f18143048b7a97d31a2c3658be9106d081e10381929a57102c1cf4d29a81e0a62693c0310a3930ee61d841f1bbd1ace27c84990d861aca647cc8f13ad348e9518e4e9a430d544f04d1f86ca2a1a68ec60f0bf533d633e8e6e92b3102c4ac451d881614722edc1cf19e90ff61e28f0107fa176a689c4091fc134461d18b5695571814304860d1555341e33a86771e25341609e8231046e2f3a681c3531f264c32680d0c919d10eee1dd89d499db2eec18443cb87960ca2674d1cf251200d2091c10302450ece17883b294d30d0c0fd8a6899cb19dc23a81290619197632e913c914f0aec1364345868a504c453465da1d2197213acd49183e09d46ae4cd9882e35aa62dc4131ad12f9e20b8c1e86e7034405f8be705d60dca2d0c3810b410c0e08e830318b5333663886e8800f00ec01c800686c719cc1b14cc981a23912662cb670aa22dc25f3c0d11df11a363468be696b30e2c5ac838699830e8c2d74c79a17a3cf463c49f78a6214b44fb4cbf8a5a26b265ec52d139932e61d18b1c937b14b44de4c8b991626e2564d21b1591096e12d81ba8b5f1fac3da85af0cd6123a65bc4d508dd2ed62f18bb4996b14b44ed4bdf8a4e350249bcbdf06a224da659c96b218132be09d90268a8707f429e81331fca06ec9ad92aa87674cfc01283b30a8532b60718072921708e4872912106120ea41d885568917122c485929e995708c436f4c0fa1ca303a654c53d03fa13f409981c1037641e4922818d194e3f1a5efcbdf1509329e872823904e240cc17c8c9f8922092a64ecae706a62a0264dc53522fd0afe1d582be85b30b649744c918aae0c2254cc2cb1531166e11a92748ae70b3454043ab8ae643ec1d5859a857f4ba40a082bf0ae5323e1aa89aa991b439413887e099170d444db425789b2095a388c0e90e21322606b8e5c90eb135c43a4a6d81be29b22a3c547004743ec0114bd9a1f62f62643c5e324992f5636d8bd4803343ec00c4c8585663f6a603c081180d2fb633d8bec99070c8c7a642a58d120a92108c1db042131f622894148faf07343eb4be58bc22f923dec4790f7920b60e4882c80e307240384c778dae5032639c2ad279d278e30992be8c8f22dc323459b8b3604f247ec8fd09b2135c4f14c7193920d4c4d549cba32e272a53aca7514fe0d4c5724a7586aa0d4453a4547a1f6151a637c531246d31a67808c6380b20ed2543ca8721fd0b6616c8572950f0ebc1d38a86973f2e7c4ca4c5f86ca367a62ec9d106a626c2626cc4d13a1316e9008678989b0d444ef4c3f89ce30fa625c5330a6229125dad24d24a647d2011c14100464f4c11d8bb49893078c83b45bd847616f2623c329078a155a622c4fd18871b6c7904c3f88f215749084c2b88f230aa61ac52d13352556299895493d714cc4f54c3384120652615c4ed242130a63428687159d309629f814111060ebc1d385430462125e1b28496983704ec186449789ee126427b8497025125768f6895c981f1f8411c8c0f182f049c1864c158a6614b45a54b9789b22be24b5cb9712d5304e29989e8927f481c49f4c0f85f20bec602c49120612fee2989298930b26144ef4bef932e0d544c84beb8f8a076c82d830a97bf0d4c5754bd9828215cc1858bd3875e0e9c2ab430f8a6214cc563415b82b61d6209ec309061e04f42ab4bcf818e155c1854bc383c6077c2634bbf818e3c725dec53313ad0d8e92c8362977704dc2ab49bf8a6226fa5dcc53313752ede299899891e7027447944e18aba13823cac79505310a6e076829a976b08d41b240198a7e050499f8019093211dc1bd49fb8a5a27ea5d6c52d13f12e8e0fe8fbd25f23f9228ec5350a392e7e1a98990972f0d441aa8a7886370d4418d4b9386520f2c2ab4b6180a6015c0e045a38b4607025a2c5330a622d42543c365150d2b6e6348a5e952b08d411d8a4d86ca4e5249dca4d12752a2e85b8e9308c92a1e094919494870eb46e349f18c4a44524c5caf309ae2bda0b6c16d164e135458e48fda3e6279a249c4930cf11e568fe829a8cbb23f432e8795063d26161aa89b091e723cc9ad8400930311a490f43fd80960ff24b5ca8706a62bb22c2c3a70b09257691a8b6a8acf11e42b3495988e614dc28e810b0a45255629689e4929b02ec93b449d8c1e188c329449ba32a126c24e84e30a6e15a24a3c4730cf1251622e846301a524fe9488b4e9277290c26b8a44926f0d5453b4931818e0702496d3d5093124a634185290a8a3a0248fc10b0351160e2a4858282bf057c42e4919823a432a488c2cb1e51242e29a85a70b42157c1bc4905a53e122a481c4fd0ecd23ee127934c8b3b214c9a2453b8c0e0b3c9f3437f85ee432c19c837f06111386238853b21de13842ce48f58a6a3fda477c6092379239e1a9922091bb102c2fc48d9a1aa417246ace371df63a842a088c71e09234e2a2913a918f065c8c346a18db6431a18dc2f50d0638e435091c11026204440e901303921de43b7878d087a0d241898f2901ca0c6a461d1690ef522ae1a187678406434c3b38bd09137) (ReplayFast.packedGroup 6 0xe8c1494c798c1a26c263bc5331355318e08e85ae97ef14e45fb401f803e32aa62ac6111ee52c162f38d4c8f3319dc3cc466986a219a22d1cfcd0b45173e33f85ce91bb0d44582456381ce4b3a0a5cc1702950bfe3448ca285fb0bf417f413788aa22e2094d3230ac604a466393891e36331c30981368253158c663861327120a649d48136804b14dc09488dd075e009209bd02f1e1a049c09b88dd0cea17e426685dc8d430d0c3504c49a7ba483449442dd8c260b725fcc61320c12f4667a90ec8ac74e245fc448b97a2158c2454c4587920ca49194c3b859a22025d4c45f1751306e1e484e7175d11861d185b280f7118403d8f6c982f0224046852097f3006c34d902f026605f25efc1fd18f23f924f8c61b23591d6e30885fd13e24e72245d0d306f21d6a175d0c309160baa0f9c53f003a04fc0f94bd58ae24ccc228865894f70cf43504a798a62413216ec567238e14e468987bd05ba099c14c49a790321bcc40987a1134d169610485a494e318345064a1b832a06440e98160934f1ff438685478806286a125c26913c506064d3818121ca09c41258547092129be44888dc9437186c8d949a78302269c1254a018686242a4d3c1810c3243941d883a90dbe34a41348dde8303060409988b7061a151c17d8bf891b31b1c0e081fd0db91d6e2738bd4830316340c044898dae50720c0c8b70d3605f60be8181091113860c18c128913236434189a71e1e20443b7875b09c2269450d8f0f10261fac0c18c711402095c2448a7694030e8c89f44e18eb61a0c30490ed140229bc4de8bb9137e1b6c2704a6f8d063c3c408876f14370d7c17a83130c3608fc9f74a01997a30fca08475b9e1e20443418c5d14f643b45558a710eb6183453749a7973e28040c18bb691b3286c53c852712e23c3c409881d10621de43c6854117be2ee45de931b197e23644d34a7b975a274460988d5138129e666089710c123c3c40e878d155629c453c875b9e1e20443b788130ef20d7c418843d0c5a1a0c17a834906260904306875a94f33e2498d8a6e94e3183453c4a1b9436149c6a08bb6943725c4500c68321da0bc63048c768303060446583a90762155c786418183020bc44b886830d3e0d7c409861b0ef24e74927826306922ee48de860514e10bc617889710d061a7c40e878d249e29ec8de8bbd1bd2269a178c971176e282450d860d095506060be82f11a8105f60be8c1718c606041dd8bed1f4e17fc41587bb205e122408e8a008a3b14d428f448986860824350806b051a312490c428d8db6306a0becc6309121684817817d023a305c33a8677051a14722d0c3430a4e47fc62286db04121a8403584fd0b4114767878813187646f2244c17d182e318c33b82f30cea0a341ae897105f60be478791bd1026204440e91ff176e2ee45de8c1312aa1fac3b7878d0a3a39ec1b5931b1bbe09544d585b309123152269c60f0c46179c04b428d851a2aac269933c98ef183450a4c6382fa19dc6da4c1b84122d6260bc17d05f60be45fcc49111952ea62f3849c9277235492a44d3a752179ca4c417d982e306c0be8f0d188206067d385ff07762fe49518fa717da17fc1dd8d231dee186c2a0818109fa179c22f8c76830317fc1dd84d282fb306c18686831e1a04dc4b8817d0a4e2edc5dc8bbd12aa1a7c1af8831102620742a0843d0ef21e340a5836b2636083c16989a70eb60d220becf0d026e31049808d43267a4ea477586230c1e0d744b886830bce260404b830911ba102c0c0817d277e318c2009205175224ec6d54d4392e234fe55591bc998325c48de4c418c223e1a61dcc71198231724c0c623267a3bac9d484cd0bb1134e4c084d297f32fb41ae82e91a7e375c3ab8d4f1caa08ac5444bc9a73a46cc13680d1222929ee306860514f526062ff8fa712e2260249dc93b187526064c089b505962fe25bac0bb24e10066804801917911c5638a8aed96ea07cc0298d428eaf2bb462042ef89a243ca061c0b701860bbc3ab4de182ee0ffa6dfc6150bda3dea6d8cf011b7d34d605d8d348e871d0c6d84bf997da39542694aed97f22cf45fc8aec9baf28645258a671bae290213ec35504fa4a2c98d4ddf824e04dc01a4ddd8c0e3746166827e96eb1fdc7af459b8a720684117454785f2166a1c5c231046e0c0442b41b9a4da04cc0fd8343205e0bec1c583871f5a06e2249c60516e9008e6e88a3c8033151c1d5801900460c04249477786a21dda6ebc67f212d374651d825714693726304860514c536fe631943b061926964db835313492bb61668a888deb2b9457586f515d929c63068a709b7b095418944d396462cec59c8b2d08d2134c90f4dbb8a5a27f2623c5e31ac116f62de85e3188d260649d89808a4b0d0c2924db9a3ee2d526dbc2631d1d36d65e993949b6725148c24daf846a30126d5c93b218136a6302860d142d24ee49d8a6114a6134c525498194ca294c4c08a4a9b3b0eb49ca4d918c1a18145574d5783e6355c9304d8d9b1a2782500c9ed13ea41c45004d8f858225626c6c35113a9362e087803496eb18245ba4d89807a515a6bbc6e30bf534ae4298d2a92b347ac9a8851e91bb17ec04588dd006904a64ac812899eb199467a498b8a0e388c2358b4289ab262c26a84d915fd355e02a8d428e630714083819b0e6236c26a9c53315ed354630486be9a9b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b66bc806d088a053c73b87011e722f12222cb99193232042228c72819b3bd428880cd0c7e4412066c0cd234218542fd8239213926fe032808508663b824c0c1091e0221023fbcda31aea09645e0449b878a0ca2096c473027e161401a888907a204b424d46ef8a7e410c94b817108ee355a329c5e70dde1a5c4c0445d8bce013215dc45d0ca501364df9189009a189c3618057003a2bb491387f7032e427c10d826d0576195c22986d70db2014c08a81e50da23a1472682631dd62b645778bed26723e9c69e86bf0f020d32577caef06a245b2577cd7900452b667268aef160a2b64a4c4aef97da2bc499c8fa71efa29f256cc6810292135434e881b0fca14c42c349bf937e022c10d85ed1dea124497f859b0ad926fe2f6821b213e26fc32b4627843609b484f86270c1e195226bc4d71c49264e3368993167d2a9633f8aa48b273f3c62a909c883b19f430687eb0ebe1fd489f841d050913ce1a88828826b04d42794297a7b20a5c2c9431f902620443e58e37063d036e06d8fbe95331c7c3c884a9087250cc8b24a91807e01cc9fb80df1a352a1e276907893a7274c16982cd14fd274e54882cb164115ce2b98a0f146e0b3c528457393a615cc595427d859609f2526c0d11e9527ae904840c93a70b4c54c471388a21c4a4e3cd67087235ba358c5e10d610aa6224856e842b0854154875283173edc0c542338c3208cc2df429b85361e524e1c611256926fe2fb8bb0891f123c9d2432f9e2a0cba4dec64310b924ee9a0893a8ca7183c3718652937719f469d49b98d2e4cf47269436875f08c442b433f8a020cfa09fc13f075e4f4a4dbc5310a662a32036cba118223464696806d1a7121760ae87591092093c70f466584d222222b0c66520d913a623d80348527180c299829283e702540f943258c262fd42fc420789d205743ac83c9064a387c7ae91e71786093c2b0885d01a601e410349a597ea3baa4cdc6e31b651efe9f685fd0c524c3a1e1c7bf07863d822e4c533163916162c285c8927713c46e381351d360ebc5ef48ed8db206e2430c6db03711b9e09486e7044e030c3048f0f10261fac2d983a110c1222629c92c30295218611b823102660d0c0fd81b924da218468286c3022a0bec1e281bb052234ac9938dac8dcf16b4061812902660d0c0fd81b91fa21b0c5b042ed8bba0f742eb429385da0a4a1c3c6e7070d176e44485db18d522260e581cd19290b7611382dc90eb1a0c45c465d99624fba312cf0d177640ba18fd3dd13e235ea105c6230bce4cf436c860f025f427c32a40c384160c7c0978025046e08c411386091e1e204c3f585b3074218940618a4c8c4b3e7c526412f825e082c20ac025044e1824787881d0f1a10542a5c97117a1105629892291faa4c6c4d7431f825e082c3048025044e47fc32e420b830618240978025044e3c3c40987eb0b660e8c1d088111c6e082c11b8231063e506c1a185b5078a34ac4f3935f13c9082e01282270c1204bc78788130fd616cc1d181831e1e205433d91ff199904be1058415004a08dc26980c30462347c0128609044e1a0c78788130fd616cc1d1812f23322f42097c025044e2ef45db89eb05a604ba20ac0252416082c26984150c12089c3418f0f10261fac2d983a10f3a0c1c4b88624882b182401282270d063c3c40987eb0b660e8c64788ef082a152a32ecbd10d061a7c40987eb0b660e8c8cc462586ba18245e8869f10261fac616841d0b65082e0c18025044e182410584d30d0e1a7c40987eb0b6619745e883a3102238dc8bd8c710c26189232ec6870db6149c20a86c70c26060c2a5c9eb176e152c63b46258d420a1c59f420b8cba1824012822704162f444d28bf9063f18241138f0f10261fac2d983a31375082e012822713862ee44de84f120ae1a0c4444151a1d2461418f913d0c4a082c0a8465d8db62ea2247c5e70cb900960c08025091e23b443a922b237923b60948181004a313243ac025030221d460986af175921d624791bc90a3048418a484b9b6e4cf2423cacf25ce2b62247c58d091e18040128181138231e4343869f102620743bc878d23f62742247c129030200944ef446f9eaa1a8a0bec3a3091d04be30488b9082a500a012c58d02fa04a4645846f06a21a1c4b888511e1e0d7c408861b1c6e331c423919919ca009454389ce804b04bc4b88cc70c260d44428935f004a113a423cf0f102238dc40987eb06be186c4b88613196e19c44e59407167d11be094817d12e2184c64586870d3e20443b788130ef211bc8cc884705ea0d7c41883130c36150411f93ed0bf2098c1a78197230e276c266855123de272a423c17d0252322c237919912e2184c343869f10321bcc34d86bb11da211c57782b5275209a46728a8715d61b7422a870d228a186c57493ef10ea272a423c12911da05f4645846f233204bc4b88613267a179c3118269004a2602237c6870d3e204c35e86bb074632dc23785af1396134408e830d0cee271c86e814521e505f64778531133624ec42586870d3e204c40e87790f1a149c1b5931b05a605f430986c723f6273c36b89d282fb1a6c423817c90971a6c4df89bd10963c3c40e89b702fa1e3464d8f2905a6270a4cdc12913361a1c4778bbd196a1a7c40888d5138d266e09489b89327098c713493b91de2edc296899313361a1c49d89948527) (ReplayFast.packedGroup 6 0x3fc39787390586105c6b2819d08373a1c2088ccf03d74eec6b4419d81e235ac06a8b8b0aea15fc69a85030822106c6b48519199e07140f593e703390f7625084b314da31fa13cc071002a086e6b280f787d235c200ac0eb175603c46b58d67085a03547f1400981e235ac6b780090af235b400a80db9ace01c61ee8d70802b02ec05e80bf01e235ac6b7857d1a2e0fd460f80f3175600e407c8d5f0af235b40388d6908aa105c00a8d651ae6445415380db225e0fa497240db9ad6105c6b28d5f04de09e41398d491aba016c10d9189111216dc6cd8657134101c60788d6b0afa345c05d80bd017e0fd45c940099ade1ebc6b38009183e03dc68b80710c7235a2038c071002b03e46af80f3175603c46b5842f017e105c2fb8d651aba445400a87470ea9005613982a3072e0194132907b041e00546a486eb09021c2c06d81cd039e333c0888c7e8e173bc437f83c1171e12a47ec841982c631fa07bc07f00ca03c46b5842f01aa072407b8ee10e8e2eac20b8d6504ef0fb46b840f780e203c46b580f7175603d46af82a31aba17dc2e440f7839201c430d80f11ad610bc06a80bf171600e43a3870b0fb2104420c841b082e35a46b291150bee140c6ae855b0d12393c13b809080e335cc07b8d5f01ea2eac07c8d1700ca03c46b580710c3e1c0c3a387aa905f140c88a40719756345c03f80f11ad601c4406c6fb1e0d03de03f806501e235ac15386310e22158c3d58d170dfe03cc07b40098f5e359c6b780091ad203c46b58d6f081e35946b480ed1a2e07240778d5f01d62eac0788d6b101a3574151882e901b01546b480ef01d62eac0788d6b101a2cfc14591890b6e35c259fcbab174a36246a4480d81e235ac37d87911e9100260768d17039203bc6af806501e235ac21780d500121c1437f87b11f7e1c445cc400981da345c0e480ef1abe01940788d6b085e035459f87111ae617dc6ae8fbf00123bc4406400981da345c0758bab00123cb2406c0f11ad603ac4068baa967f03b468b80eb175603c46b580d517422cfa3d7c7af168a35a45ca8c1f174303bc5d04b959ade1ebc5a28d69172a2eac07a8ba19742357a5cacb451ad22e846af80f917292e8615382a31733052c6b94b9581e235ac68b8f070e021cec20b8d6507a246dc6b64b938822307a5c7d2e51e052d160788d6b081e1cc23d7cd6f0f5e307c07580ef01da357c5528bab1a2e03c46b580d5167f017c3d587a90dfe01c40018072954b03c46b587111ae6170c6b849b787a235b23d7c0f11ad6105c398cd650dab0f4c6b8466587a6359231cc0f1082235aa2e4c4111ad10ebe0758be6861f103c6b4417382e631fa15ad1891ab9052e2fb8d5c81fb416c66740fb8dc235b207bcf07175503c606a80fd01ee03c460f80fb1a2e2eac01c8f2d02961bf43848d5f017a32240488d5d04de42720dfc5190355052e37e87091abe3da46a44057875e0ad462581bf2672015c1658f0f103a1e34794814a84fb1af402e41bf80ae312c0df8227045602e45fd41bf80ae0ebc15a8c4b059609bc8ff85270d721af48d8830f06d609f43c382630ebe1de4142808f02964c440cb933d037e0ba41ae8d4f060e364a1d7c665168a015c62582cd075e1a6c35c85c90252204c40c82270ebe1bcc37186388ccb149c54e43afa67247fc36a81b880af015c4db85270f5e4ce41d7924b0a4e435c9c48643046216721d7c6e70c7e2fea02bc3af00ad1726787933880af492c28182b500ae4ce435e830f0d0e1a7c40988110ef21dbc0a590dd1c524c444a8873127e9015e02b89b6875f46c48ff4057a4962cfc02b438b868e341215ac5310b9102e62f791a080af02e429390d700ad052e2988d5280af1a4c5a4926705ee015c1d740b998962d1435e830f0d1602e42a092c50a621ae435e8aa5163902e618791ff168a1a2c29390d70d720e2c113866510721bcc961829f056a02e41448269126200840a546658a4e435c8ff86cb0c36184c14f8cc727da17e405c8289081624c21c5c35d0a4e435c34785e91ab60e2c6e0429f8c260a7c7bf80950cc92cfe4db8527209d220e42986508eb745ac48845bf8a7e050444142718bda1d6c77a424b8c3209c42df824b09212bbe5c793e695db14f481e48d38d16234a56cc6f3128b181c61d48f3a0ce4d7a22ec45d2679201606f8ed08f07432444847478dfe3c1a0bcc17903351c6e39b872d0e721c8c0838e650336128428185688e2f1174927402d805a0f2c67446e38d7a4e7a359c11d03ca05140c742b782760adc35946b18c0e49aa323d1a11dea016c308823517263402320c68f0d6102ce34580b3062518fe11c81808a3b1a3c2f2871a89131b4432a444586761a5c7548cc7064a2d2402b8d8a856f19dc74e420d95420b2c52c41018a821472026c04d0202188c32b4007800e01ca080c6150b76013408086410939040630a932a819b1854244404d9dea0e5c046804d285a1e0a026c08d087e468477a9115072e016c02687470e2d01362318ef5234210fc88a804d0ce603341e79172819b201410c86eb117a4cf43618d471df901b633c8e6d022e1baa026c0cd0c8e10fc77a91150a32468460e808d0c2a0f3c1f383e308be118c4a293330dc635dc15b917704d63c6436c86eb009a23cc106806d09824b4a036c101094231b46bc806d1b4e2f1c6508b9518e9)) (q (ReplayFast.packedGroup 6 0x43203bcbab0dfe3c1c03b8c1f1b363eb46ac410d82f6345c6b5817f175610b40738fe31ac903fe073857d15321cd452a40f9800a105c07acfb3183d03ce2078d6908924b3497b857081e305945d540ef877203fc73b8d171cca1e2466740eb82c6345a05acf070e021cec07584a3094e35bc63f81631a2e16047438ccf082202d2075c3b9007239dc3e38d6909b616042bc8d171ade209466781631cca31fa06ac3db175502ee7c18c1e816f500426e4043894e00e69ff8f06802b05dc68b401186ce2eac071801126ea358a008c055000a3bbc6a490bd052a0a3c6af8ba5275e3572004c16f18fd001600a8c1f01d62eac02f80ef1abe00146b780391a2e07240788d6b0afa0044217800901aa02ec05b8d5d00860a2c5d28f390df61c04382873b0f623cd40f88703199e0b2477640b780be07242be842f01060a8c7938fbf0ac61cec37f81f105a63ce2021c009017a010a00ac0f11ad6105c6b2801101e235ac05f84110029010e111826c807302ec05e80bf07ea307c00880f11ad6105c2088d65002b44546b440118a06004460f80151a2e03e40798d5e802b004460f80f11ad600146b7842f001203542be81c91ac600e463f84171aca00540028d6f095212944db8d66802303c46b580051ade10bc00480d501da345c2be80111ac600e60e48c83094200562ad87df0e7a07b2008c0f11ad600146b780ed1a2e15f40758bab01aa31fc52a87390e6a1bfc54c8a91028e19946b34005801203c406a8005033a345c05b80111aca00e45d58a910df61c04395873b002a010c6674015802235940788015001235ac08b9171061d00560088d6501e235ac1d78015199e00446b28009000a067468b80b701e203545d58a910df61c04395873b008707b42ba8d351ac6140c641819b020e31fa00ac0111aca0024002819d1a2e02dc33a867701e235ac06a80bd00722eac02f8a91082e1bfc60f80ef002a024c6af90bb221a35746b4842b1f7d00e60f5801180222eac01c83eb1ad900e60088bab01d6307c0788d6b0072010c1cb85c8807303c46b5819d1a2e002400280b70b0200445d580eb183e03d46af80391fb902de0e38d63190631fa021c0eb183e002433a8677016e010c0208d4918ae04347694011833a01bc0898011032503fe2538a6c80e33d146674011833a345c0898c7f038e01bc02f800901e235ac06a83d11ace10b407f80ef1abe01c437f8fbf1aba088c0fc8085010235a46678117002107e6004806f033a345c1e88d6701fe03bc6af805f022631fc0e380f11ad610b406a80710dfe3efc6ae8223000a19dc05d8d63023235cc63e811722120842038c06f001203c46b580d500e62cfc01d80708227002400280bb02260bdc0b0419d816e02fc05e845b1abe02ec1fa8c1f01e703cc5d5881f0073002433a8677017a09bc139819c800b03c46b584a1007235940fc8bab27ee1bec3c8871f1e2e359c25784bf1ada31fc0028d6283ff1e2428c830e83f300e40f5c2791ac9067685d8d5c828f2eac7838f39183e03bc6cd404f885a00f636a8d668073128400480f11ad6358c01c8d6d095e12cc6b38c7f07d62eac01e83b91a2e39dc7328ccf03f21f1201ccd630072134400486750cee02dc027814709960e5427f8eb6828f051c00440399ac600245d5803918fe051e1918eb6807303c46b581471a2e071ca4f8005828e345c0e384a101e235ac06a8f3f101e0c44002835d06ce00e20a3c4a1001202fc05d80bd07ea307c78386fb0e3e051c63f8e65199e1f140ff91ea828f002419182051f8502d64128d6880e30c1462b403d895e0f746b340398b023d3c796400981e235ac0048147007210b46b384b7097a19e201cc1470072307c0ce8d6500aa01c46b680b5175603b468b80f11ad616040778d5f007a3d043188d731ae20e642e0403d828e12840ce8d650072307c0768d17016a2eac00480f11ad602dc002803b007a315c6a481eb1ace29b463f84c1097226020f5c147094206746b28039183e03b468b80ef016a2eac00480d5097e0f4c63f8d9b038e31d20a3c19d1aca01c46b680b5175600e460f80ed1a2e03c46b5858101de357c02f800901aa02ec05b81eb1ace10b43108d73054e18c4388800f1e821ea463f8003007600f43f38fa518ae35246b181c502120cac6678f011082145c0a3462181e200e460f807101da00246b180bf01764a7c70685350b4e1b6c7bb41eb8e6206760388d6d016a2eac01c8c1f01da345c0788d6b0b0203bc6af801515221c143d88aa4807302dc05f8009017a00e468b845b1abe02d45d580f11ad606746b98431054e18c478386fb0f1e18820cec00901e235ac2088d69082e35943b58c1d0a2200e468b85f31ac64dd46c74039816a2eac01c80711ada00240788d6b0b023cb4380873b1d0e333c0ce8d65082207aa05ac0f11ad603ac60f80b503df105c6b240b5816a0f546b340b581d6307c03f80f31a2e03d46af80711ada00240788d6b01aa09e46b284111ad20e5c3b588250a06333c0e280b526f2066c62b8107096102d621680650b021ccc392872b0f6202d439a8f3b059207ba2bfc4a70963059463f427981d6067460f407184f2307c0388d65033b03c466c407187d6002413c8c1f01e235ac2088d69183a02fc0388d6701fe345c85c84b10cf103fe60f8bab01e235ac0f2874707ba) (ReplayFast.packedGroup 6 0x52c6b68015000a10b400787ab0f521bfc7d98c1f1e0e2eac0b2817718fe345c25381c70025003e36a8d67016a06740a58d6d08a6016400a803d0aea003c5d5817f0386307c6b48f07076a1c041ff873b0f8e16dc01284df0946129c6b78c7f104a058c0a7cccf1d0e345a007c6d51ace052c6b6842d08a600f42ba816502ee31fc6218d170b4e129c00781c701ce3cec36b82a100261cd48a782c9029d067600a80050339070e0bf8b92835b3c1c0f540b5802a001405a819d872e35a47f68b92816b12146b382771756052c6b6817f016a307a0bfc005002a3eca0a5c4fd007901be07c8015807a15d400a8c1f036a06c468b8ccf038a01bc6b2814b1ad6039c0f687390dfe4fdc5d5819d02fe35b20cec03d002a307c0378d65029635ac0da8d170362333c0e2857501ce07b439c86ff27ee2eac778819d035a359c2bf8f16835b1334187419d80de35940a58d6b002a307c0da8d170362333c0e2803d0aea039c0f687390dfe4fdc5d587370e5a140c9e084b0829701bc6b28015183e06d468b81b1199e071401e857501e62eac01f80f181be3d5c0f6406f802a307c0da8d170362333c0e2803d00de0f3c078810d87ce2eaa078c57501be07b439c873b0dfe03c49e48d4881e34be4a21828b052e357c6ae89c71e4d01be00a8c1f036a345c0d88ccf038a020401e85751ad6039c0f687390e7a1bfc3d8806f1ace01942168ed101e22eac79c93c908b20b1c6a48fad1abd03c66b5806f1ace10b400a8c1f036a345c01e857501ce05fc0868d6c80df01bc03ac3d5175501be00a8c1f036a345c0d88ccf038a00f42ba8d6b01ce07b439c86ff00de3ce49e48d491f5a0f4c6cd4015807a15d403a8d65002a2eac0788d17029635ac07fc0d71e0e03fc3808d6f0e761b220a5c14b199e03c468b8015175601d46b2819d034f0f8c6b6419d8112001478386fd0e021c2439d91b71ade358c221878b070205a66ae8c891abd052e078808f007a14f48f440f1802a01d46b2803d035a07d41018ccf0832072c07885950b3235bc6b68e750e421cb49e085030a0a15b46b440f19756035c02f807f1ad635c407880d5085a0f4c6b340f1901a2eaa06ac1cb0e3e1f9c76d82a106220d6c6b14015802a03c46b5803d00ea359406a817f1ada15d41ea8d67085a043625880f5838e295425380130e6903c603a80ef87ce359206ac0d903fa345a03ac07501ae036400a8baa80eb00f403a8d6d01aa31fc0bf85751756105c6b585991a2e29543a3873881ab043403ac07518fe035407880eb999e00f42ba8f070e021cec74380ea81ab01d463f810903b206b468b84131ad205945d58827073a35ba03ac4d100ea129c2528d671ade00f40a284171ad60f6c2ca819280eb00f4268876701de1e5c03a84171ace35ac2098d69099a140c06a90f9199d035688681ad1ade345c41380d481df00f42ba8e770e76399452a8ccf035a345a03ac38f008a15d49be8eff078242cc6b58d6f016210ec6b485951ae6345c7ee826f00ea357c139814a807b04cc0028fb3007a03bc5d580f387e635c2077cc1f00fe00f4079843f01de3594002805f1e0e035c37d86ff0f2235c41f783d91ada359c77f8d6f08ca1914327864b0c76357c6b982a708763b847d581c309422f52079c0f301ea04360b48d6c81eb35c40778d651ad203d42098c1e81eb35a401e83d91ace10cc0778d65000a03cc0b28bab007e017c0428087033a06d40d88d17199e037c7968827038a1bec6b787e70886078415080d281e735a401e800518fe35c41f783d907e635b46b38bab094e03cc01c80f481e703bc6b2803f0826307c0da81b11a2e333c3c98f2c81df00f405dc3e51ae1013e2219148807b35ac0868d6d009e160468b816318fe35ac0868d6d009e160468b803d1ade03cc6b281f91ace129c0d383ed175603bc1dc8e771cca333c28c8d69007202ea0d3c10d1ada07e46b5804f0b02378468b404f81e635946b581a702c631fc027803d1ade069c0868d6d03b612842538d67089a4b320edc1a703f2359c0ed81cb03e107e6079873083e33f4c66741db821a35b46b5800100261bec0ed8cad1755076e0bb81a781e6359413b81a6829f46446af40138f221c7c1e08013029d069e6b58d17007a35bc0798d65175604cc0ce8c1f01ff3c1c380873b083500f60798d65021a35b46b580ff18fe05945d580e3034e345c0e491b71f3a00f439c84a30dfe359c78393c907a6307c6a48fad1b35069e07f8418807b46dc39d83b9007903fe6b5810d1ada03cc6b280ff034e2eaa07fcd6b01e635941ea8d6701fe00520d3c03d01c6073c0008a99233503ce0868d6d1ad603cc6b781f11a2e069c63f8165104e2eaa0d3c1c901ce10bc2bc84a503f2156c28181a7199e041c79141a7821607fc0d381db1ac507fe0d88be683f3039c3ef873d14a907c66b580f31ade10bc0868d6d0af2058c63f84a503e2073c66787890a06156c0bb87d917561bfc9fb41f181e635bc0868d6d1ad6058c63f8e751cee1c049fb814782ee2eaa079c1471a2e05dc08681471a2e058c63f8d6b17564fdc37d871f03fe333c73284a101e5051e1d0810d028e31fc0f0816507f2113425f8570828f35ac0a380f883d7307c0cec0051f6505ee1f08d70828f071c6b5810d1ada34cc20b8c1f03621c6c667411380de064a086c0db01ee))) (q (q (ReplayFast.packedGroup 6 0x2c60388c1f080601d46b58fb5013b2eac071801480eb02c428d8071183e01d46b78d6d013a4c2c0e88fb51dbe345c5d588271ac902760588513001e410c0028071183e01d46b7843f1ada100c62b86ed01ae3ed404e8edf23fa2eac00a8d65004a038424389ed1abe184c823904f216d035e0588071183e01d46b78d6d011a100c0d792c31a2e029c05d8bab01be005205dc04926b600d40a38cc6814f15ec0078c57071a0e5c1cd8d651ace121c25180a6816301c460f80751ade10fc6b6800f18ae4b4488a84cd081a06bc6b28d67071a233c68b40758a32077441280310ee901c66b6800f18ae023c02080711a2e036405d80071ade01d466785190ada359424380b118fe04842ba914681634ddc7f2914680eb01c468b80bb1ade003c62b80071ada04140e2810903c2046438e8f8b01de359439b856d0e5a0532038cd6d011a003c62b80751756035c7838071199e202c093800702263592038c075175602c46b38f070df61e4420180711ade1464003856d1cce35942508fea8163100c03a80711ade2eac1cd80dc80eb02c41ed80b107aa01d2058c0b11aca0f9c00340b19ada05ac63f8d67001e315c24380410206129c07a8fab0162048a05dc40300e235b406c81c90af6001c0f683e70e7235947788eff07b6359a038cbab01ae00566b68d69011a003c62b8bab0076017c00280bb1ad615e421780730df61c043c8871f0f8e4e0463f817702d235942438eff09b6359c2668503208601c406982a10ab2005449e87e682ef1e446b484470896359c6b984a3236905a605d8bab1ada35ac0078c57007601cc37d8791085e1b546b384a3077d01c60078c5703a607640388d168177003c62b8bab007601cc37d8791017635b46b28eff02c7359c0a7c3d91ae103fe9ff807280b73e6466740079ae2001c6af80ff175601d40a7805b0b6e207c13782730569001e07f817704de2eac03a800f18ae05a40828ccf000e35ac2088d69072e20946b781631a2e32146b1414f9ae2053c1f68074829f001c0a78177903e2eaa0b4c00f18ae010407f8bab1e623c1a0a7c26f011e00140b492af04e903fe13b807583de35aa003cd6b03de35ac2e4800702ee35b43168d6b001e315c02080ff1ade15e42178f4100e903fe00381771ada35ac0a78d170b0203fc03a414f800e0e5403a80dd811a3c1c26688250a06049c667400782ee35b43168d6b01ba003c62b8041011e359c2088d69011a0e5c0a78d1702f614444128c1d0ed6333c24c850302fe2eac093800682ff0e5c10f82bd0bda01320bdcd6b1ace10b46b6862d1ade15e47a0845917561ea454c816b18fd053e2088d6901ba160479d87ad0e7607b474381c9029d05de6b58417043505ce0078c57094212d4a048c7e82d32eac6a48d5f174a3caa0b2c0051fda02341cb8d052179058e2be80fe829f333c4128d6e824f003c62b81050df61bf43958709033600140e68d6f1ac61124241840702d103be0078c57020a35b40938f8b01de2eaa08cc0050dda04646af82b31ac504660078c57020a0714397819b0a06001437681471ae604640a5c4cd1acd04660e2808100ca10ec08c41478582358a093c00f18ae07146998d6b01be202c6b2856d0a063d12089c5030ad904260f2800f09a2063a07ec00f18ae041421c84a30fae140c2b68d6501f33bfc07ad2691f1503ae25184a902e635b200ac6d5002902d60f081d718fe295468b4059830a2eaa00ac4fd002900f61878d6a802b003c62b801518fe040c6b28d6b1ada05ec5d593f70dfa3b147c54015802a05ac6b28d6b001e15d40028bab27ee1c1420087b1081e35a404684471eca170c2f38d730e2230cc6af82af27da0ba200ac00f02f60652007c015001e31fc0b280eb175500560028015007a3ecc60f87010e76003c63f857502c6345c7438fdf199d003e0938145016a03e45d580591ace003c6b2801507b603d207cc14b022502d60078d65002a00f405a8d6f0b2a03d607c8d6a816b02d4667814b1ada39d473b8701028e03ae00a81ac816b3f4c05a814b028a01646b3803d0b3e0f6c0c940b5828a01646b3800f1aca052c00a91711ad202d40c983db00dd02d60078d65007a1654037c40f1ad500fe01f8f2c80b3003c6b28015000a3ecc60f8c5b000a00547d98c1f00b235ac1db814b1ada00f42ba80b518fe129c03789c70b2a345c07593e9199d03ae7ac8e86816b052c6b6800f1aca00540b28bab1e0e1bec3c88eff1ade4ddc075406f802a052c6b6800f1aca00f42ba84a71f561e5c73b87db1cca333c08591711ade073c2ad850303510166007806f1ac9003e0a58d6d007a003c29a86d51ace01646b4856d0a2235bc2cf89c709461e240b18ccf0bb631fc08385d480b300540028fed183e00f40a58d6d0aea10cc02c8bab02ca31fc0bb8d1701b203d202cc015000a003c7f68c1f029635b401e8039094635bc0e1858b1ad5003e0a58d6d002a00f42ba86d51ace003c6b58edf183e01646b480b517563c1c01c87010946129c39d8d6f18fe16540f08d171d0e03f205ac00f07ce35aa02cc14b001e35ac1f38bab072e023400a8edf183e1b546b380591ada3c1c37d87010e3e1cec3e380b5090a0ed41f291a106f604240858c7f199e129c73240b5829635b400a803d0aea4edc26d8c7f094604240b18d6f22e2053a007c6d51ace) (ReplayFast.packedGroup 6 0xe460f90b31dbe1e5c6b287c7090e13748fe80248023001c68b800103a6359c25080151ada128c6b7803f0022001c68b8013007900fe6b380151ada128c6b78013000e345c2ca8d6b000e345c01ec0091ad2103c6b284111d6a307a00ac0071a2e05bc0004013800e345c000816f00261284007803d003a005450d403d8942001c68b800103a600540b0802f005200c45e74015801e3aa2009c0071a2e05ac0004011a66635aa000c00f18ae31fc08180091ad2359c21980071a2e00046b580111aca104c60f8013175601c46b781d70b2a013c0238fab0f2e1e6c73b8705107e4c7a009c00f18ae040c0048d690866001c68b80491d4a06146678d6d0396129c7c580130e31004663f80011ad6359c0088c1f021a00246b483e3008635b2008cc7f000235ac0048d691ace10cc0038d17001e315c76f81af199e072c0088d5f07ce2eac01d80e1034e129c03980130df5004676f80551f92165a000c00f18ae040c0048d691ace0e4c03280071a2e02140028411081e307c6b280551d6a42f475281b7199e072c00880e301d22eac6af818505120a446b68d5d1a92129c0008213002d00460e5800f18ae040c6b380071a2e00246b480110e421c8c39689bf03360a842828d6f03ae0fd42288d73054e0aac6af82891ab900460e5800f18ae040c0048d691ace10cc03280071a2e021498f9165094e35bc6b681d7030a2eac01d80730022035437d4007802a35ac0048d69194a00f46b38015000e35ac2be81c9001e315c1ea803f175500f600a80071ad607240048d690726014c6b2803d1ada128c0c487970e7634ca029c0091ad20054037403d802a001c6b5857d01ce07241f583e900ee1ce40f64015800e07240048d69001e315c0298d65008e016400a83f107ae2eac6b380df00e61bfc4df4015801235a40298d65000e003c62b8d6d010e333c00a8503035600f200ac0091ad202140298d65000e10d40e480591ada00545d5800f18ae121c2bd80990f8601d426d4099801235a404280531aca001c21a81c900b200545d587d500ea20b2043c1050a0a3e2c8af937880eb0f6c1f88d67094635b202cc059000e053c6b384a301f5016605280591756003c62b80531aca011c0048d69000e10d403986fb0e021e443e38fab1ace0f5c6b6857b210901660048d6900a635941c88007001e315c1ed83f11ace233c6b64053834e001c0e4800f18ae15ec086803f807603c2003c0091ad2001c219842b1ace35ac01f83cf1ac900fe6b780091ad2001c21b8d73001e315c01f8bab085200142098405183e3d140438ccf03ba051c069403f801235a400384331ace10ac1ed8d6a807b003c8804007800e358a00ac05f01be3aec01f4007802a0794007819501e600546b68d6f001235a40078c57000a35ac0038581183e021c1c28d73007a2eac01d840f1e5a3d046b286fb0c6201543a88d5f013642ac7d6826f1aba35241098c66807b35ac0048d6904ee329200ac0f70dc2359401e80098012307c02c80068013002468b80591ad6039c00a844900e9005602c8d6b0012345c0298d65002a003c62b8099013a128425784b31ace31fc2168fab1cf24db204ec0990012345c00a800f18ae02746b384cd221a140c1ef8ccf1e8a2eaa04ec099002a02745d5935b0146163c2c4811e814702745d58fb5013200240078331037614e42b581e31ac5027604c80091a2e003c62b809d0aea0cc44108cce813b01646b580531aca4fdc380873b085a019404c80091a2e039c0468005016a034c150809d1b32333a04ec081038a201204cc0091a2e01646b580e700eb35bc0e4857d03da014c6b280150e721bfc9fb8bab00ea0f7c6b3407580a6359439c86ff27ee2eac7788d6f01d63c5a02cc6e10029002600a86e1002a35ac06d8015001210b400a80590132014c6b2807517564fdc37d871f0dfe038c02f800522ca35bc2c8833106ea333c150808103963b8204cc00f18ae040c0044075830a005202cc0531aca005403a86fb27ee016203ac4a100a6359400a87910e3e3c5c6b384af02e635ba038d16509521ca43cd8faa80a703dc00ac01500e2014c1ea8d6480a701c41cd844700ea333c0298d6f039a003c62b81051ada3e2c38c872b02f101c60298d6f1ada359c0078c5700ea333c0828071183e03e40b28d64802b014c6b78075199e01c460f8d6d080600145d58015013a038406f8d6b1abe345c21f814f1f5a359c04c81b701fa19249fc40998946003c62b8edf004a359424380b71dfd014e224800f18ae01d4667810500e2307c6b68005014e3594029809b26b600845d58f8b1016103438c80a30a063e6a029c00f18ae029c6b28047089201d46678105010201c460f800504de0264010804900a610345d58d490a06017c7a28d1706ea0a841338d5d042609943aa86ff0dca4fdc1c781631ad502660538d6500ea01c460f8005013202ec68b81b7016102ee0078c571ada01d466781051f161c740e288171ad604640f081088163184c046800f000a06ec1ba82671ac60e142fd40a780e2059460f407580ea35ac6b680a71ade112428c91151aca003c62b80b118fe040c7c587190f224df40a540b1814e06fc6b740a780ea35ac0388c1f1ada100c0078c570af2027405881af1a2e072405380e703da1ce439a8723270231fc0ec811102ee023400280bb01a5)) (q (ReplayFast.packedGroup 6 0x204c1a9866b0f6a135424691b11391008e13785ad004600a417b9389066e4e94757402982de0d542d683530d061bd2011cb050dce182c2d6816b02de0d54011822b059a03e465c802881f31b9c34d845504ae03e20b9c60b237905be34180570c1643b20b5c6e700ae182c13780cd04562f441aa8e2d04ae2cda00ac16f004a089c0b58173133a27741aa82cb002a3c3a0b9c025044e1824298854a82df05ac0618609135e1a0c298825721da221c647416b936218349158985237905a630b82e3053644f20abc47102ae4e520b2c03302c5055e2388bdd110e0e9c6a0853702c6055c271847121e5055e0ab84ef0069058e309826902bd05865708b7711a62dc20afc5fb1f0a17f20aac3c708fa13a4265414f8ce219ac078414d8c0a182456f414b865a131a0a3c3a323ba03c209ac6db04121a8403582b305d504be50182d313bd02961a980a4824f0b4c1658aa6824b0d447994123a4ae284a08cc3471795044e87d85be80df1b442f5806e82231a3c759410d8cfa3de2084c06f23661b641ae804c820b18243f585330746318c6ca40ff85a6036a07ecb210c06184c2ba80570d3646f436e91992246472c58d40fba6463c3c40989bb2332331c41889150a8215242a28b19163614e4689856711120b7c11b829e81f321d459140d786d22f64092814106020b6a066c0f914ce035c52f8501068e033452880fb14922f644d040fb968241a435987c081f303e452880d725ce297a07cc9a101f228fc06b8e9b15b603ec51086e714c61a8c4088e3701fe296423c80fc81ff035c9af8a5e81fb060411c86a310261de450b8539063a28c207dc0f9147e3a6c52480d715b60bdc34c938b023a11bc52c84790cf103e607c8a212362268207cc0d7062203e42688adb1d3e11c40618d9d14c503e634d80d706ce1b7452f90150a8a29644d091230c02237451840f7a36232a201dc6230075003e00e800e81eb17145f140f38d0a135a078c53302f903661aa80d881df11fc69340eb8a563f12074c52b26a5038629f8134803f00ac00f40df8d86149206ed1b10a85036e302888081b3181c80340d7934246c427e853d01ae07f444c92dd02663c2c0dd8b61031e225c17d82f90aba41e206bd1b10a7a035c0fe834714ce40fc09981bb032e288451f8779262228c206bc4fd1156268206ac33d1bb103361a385e90d69031e1a383aa80e3115453c406f80e24682029d33d04ce188c6638eeb206201bc2ef84910d86014c32940bb979a001a01dc6d10c1e179424e803b0ca90156356861100a902de34f881310321d7c37987fb01963d1a05ac3a91aa902c6068840c814f0d4435f87810cd23b0c8298553042e1d4a052c607105502763078717224609c202ed31b06aa469c3c3403ba65a4812003c8ff00762bac02e8b11000e2c34373938b066e190c08e8183005e015c942885d15fd001e02e8b11030208d411d803b15d623fc2f18343000e124477a405d807621ac575403b945a0d9c04e805d00762c4202ec09d145a0d9c34d805c813b46c44e7403f868e4b7201dc03f161a2ad4575809d161e180c169803b0c36028e31a92ad0ffd00ee04e803b0c2623fc2fd85f9275247c41cd838b139d0276a188f10807724dc01f803b161900fe2f0803f1ac229dc1748aeb05960d746d2405d95d62ad4588868700ba2c3431f82d714ed01765888aeb156a1a1c47f80c30d3e20c41af8149103a150430d878d263629dc3098cc727da17e49d482670bba111c266839b0a72222406380950b4500ee55a8b0f15d60b4c01d805d162100ee347803b068e0ada01dcaeb161e0b4c301867d007500fe7ba8615007e40c204cc3690049025e4538bc8811b0b4c9f340898bde507a043d32d10d901de33f87f480eb4ca42dd40739b7e17b403986150b72025c066873e80e718542fe91b30c7a427c8d040718c1e04bc9ce406fa3f222f2032c13325ba07f429e8b611fa1016e6838ce8800b1a242a4800480b307a499880e906e1015601f85b880a701342408958809f3c3c40e878d0d7618bc1af4049a1ae167201cc5ef068900be017886b007100fe1e88be4807300e45a8851d005d00e60178039151a00fc5a780478c3208e49d5403f80ae2c7452282d30c0619f49f38af6805f00fc5a78b53007a1b9c3048ac7163a015c01784aa807f2d4c01c863f151900f65a9803f163a00e4546803d005e010e02b88ee807f279c17b926c807b18fc5a7403980722c744358b530d06015c30690ed06a62bda01cc05700722d3c33e860d244a291201cd21300722b1c57b83550d1644a406586f88077015c72a403995ee0d5402b803916a2181c01d91bd16a500ee01c8b51059e0d9c137805706760ba45c6853a8073426c5a9875b148900be1a88af680531a0ca014015883a204a009cc872342128410c83c9176a0c440098089011a374c6e68cf7276a1e5c73b8155192e0c9c6e04013a34208641de8bb480231944888400f805200bc0af40098686001e0188029005e16d2002c67f1ded00060008731000200246b4840f029e35aa000c0071a2e00040b58bab001e315c01d8005002200246b48d670726001c68b80391146307c76281af00b5001600880011ace001c68b80091ad2003c62b80051ad605ac5d5803b01c603fa002c011000e345c00080091ad2359c0078c57000a05ac5d5816f1ada) (ReplayFast.packedGroup 6 0x2aa08bc08100fe15f422a80b90cb23b047978e8d17f902e609e85490a7202e205ec6c30da202b422a813d0a9202e682e895a815b020403f8083017101b603680ac8173249c00388bb12f2414c80280d8815b020c0408ce31dce008468e905105d2336c6688631118a24bc16580cc8157020403f8083124e24dc00388bb12e6414c305877d0f021d8c35f80d90a4e40f44bc406d8102020c66f8ee7004202ac368905119b60204041806d0af233743548ce081573b9c0108081010617cc96c8cc300da15ec2808cdc80db020403f8083124e001c45d90530efa1d8c01d80d912f10086055802100da301c03f80850106309c61c8f950f1502ae010806d00fe02140688c0723d630e2036c0ab00da008405680d1019e111c1b080bd035602e2056c68f015902f6010808100fe300a056c0ab00da0084266840d13d600c405681ab264e02e608b807f187a30dc5f884a912a615144a740ad8042020403f8c0306323002055c06d004239ac05580cf03ba0784603856909d63d9a055c06d00420aa47358c071e6a444c33c40a980fe020c1a08c2080db14e4010808100fe020c0368bff2696300a036c021010a01fc041819f00da309c8088c3880db451c054819f00fa01b43de80ab1e3102a6054894d00db02fc05e81a1004201f405692c90816184c29c85a302622224134806d053902b6010853900fa021403f80830a36309c13488530262168a054c07d004214e40548613033e04c405593ed0bf2099c20485a28157184c3c140a98c2606840cf80a7006a1e0c66340a78c2606840cf803314dd01b634788408043008430b93930da2306402b806d02421ecc053892111f224e41a8867f104618244b389e30516412a053c6d10102021428585450fa220ec05389131d4211ac12188d0814f0204042850b0fa220ec3e987810a8a020c8298ea121362332036c081010a020c4938961000e00bc8ef9052804309bc05080a9015602b404080850106008403680b9124e258400386050a5a414c053877f0cc2400205cc08500fe04843cf8ebe80db04f44bc4021804201b429c80b902c624bc049809500fa0204041890720a61e0441e8f0912b641742b284eb0ace15040698ea111ca0d040ae83c282c70204041845519b633ec145828905724d4414f40b9a0a22dd47b7406d804202544bc86050a7201b4493807d0102020c003835120a61e0441e840b01722fdc42985410ca23a8446f40b98c2602040418269277e2e0466a93510d7e461c02b406d924e02040428b830a461484239854100ae19a4003402180421b0403680b9033e003604980950bf217f4134800d111102e603680210da206bc0d8826f010a01fc0d580b902421e7c75f813d81020214041892f120e25a47489052824302040418efb0242248482988f882431f2404080850a1502e60508003015202ac0568081010a249c4bc8961000e181429680a70cfe2e245bf812116f901b605c8021228e06bc0d8809500da146c4448409043a39b45af86930d4e1a9483c818e80db008403680b8822f06ac266869122b6133c4f580cf230501b6266828b0da24144360868f0f7e01b42f491d28173008436881b100fa020404180b9022e249c2498973000e19f41a890530efa1e043d286bf00ae03fc27a9040822f01f401091470da2414436081af0362025408b86d120a20f1420583970356474c355818a822f045c9cd813d11122934206413d8126058c663819f0f05045e0d781b3012a09a4133803523d638fc08b86790d4a34c2010c1b3023d002e9d6813320b213ec5d1813320b214f400581fd0381002e27d80a100160204041935b004206bc0bf85f5189e337466b90811735008627d853d1f2e01f479e93d900420d1c09e417f8142002c04080851a122e74628908119f905f6450868b25e105e647588cd24b621fa052c0a502f213ec89a417982f221da0bdc073130d05e60bc889d119202944e189870c1614f436d807f010608ac81e898d059a09fc3b081830fda11844a44179a56e02960bd8085010202940bc886b12da060c4a48ff30fa220ec3e687b700fa0d0c75088e9271626f408e907112bd05ee052817910d615144b6417990d625fa052c86b10ee14e44bf808500fe14c454e898d1d7e1e9c0bc89871486252433f8c4711920294486417992fe021403f88770a722a744c68ebf0f4e20243d187b708aa14c444e807d128a23240c1894907462b3485f82dd12bd03fe23b847308ea05940f9803481fb1b9c07d80fd02f205b40bd8ee9102238dc784817902f603fc017417982f2030a0bdc6e701f603f40618023150224746128b2704ae2c6207ec0c301fa05e60bb80f9018505de87d8c2482df0d4471489511066201a07fc685196d03f607d805711de0d44341869f102238dc0b7802f1e122bca07dc0c30dce008c34d860901f603f402b8b050dba3c3c8de881910220d443798e3702de00bc1a880ff0c26448c558935f15e903fe71680ff141905be12b800681fb3a6c06140fb81863a6c373802302de00bc53f80fd0dce008c0b78a7f01f600ba0b7c6e704ae2b040038b0507922cdc149883121ba13442a091d682d714e414f8b61111100a61a88006804700a40c18022805300a4011826f01f3050427b86ee805309bc20a402380521b9c9c4938b044e047401180570c161a0c78791bd1c96)))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c0548006817b2a74293822701020214041834d069e1aec336866f0b6214344b340a98102020c29e845f123e05448c48cd280fb000c4c186e72712089c483807f010601f41188aab118a0d4c141407d8006260c37393890c8602f411e406d902602a40368907000618fc9c4938b046a01f2036c003102602a43af807f010618fc9c4938b044e08d403e806d118901f603e86d9180a17b4085862719c102a6001863f0f961de43af8081010a02a448386d90c2a01cc003850b11f2448c42740a98006060411380d90152228206cc07f010601b61a9942e80bb0084036881300061b9c3bc805d11c62404054c08101063fd202ec0030c7e000c373805d235602a445a80850102204c3e58ff3115a1e847fd9061117502a640987a10151017600186e710261e843af808500fe181c06c822700ba224c42189c31d7e223206cc129000501b6010806d014a02f603e8081010a01fc321833705ee4e249c582310d2e19e405c8cef185e06c43cc40b98d2e043c5fa8034814b16b4040807f0106190c19b9389271646246108cd3221206c475c406d90261f2c3d0875f000601f4040808500da18fc9c48227014a46ac1de88b1206e22d4054c8f51ff622ea052c07f0106181c02e828306a621fa036c75f00fe020c9c48893044e37749c5811d27120bdc321807d117e46ac118806d0976255a036c7cb0f6a0204042903712ce23d44b990710306250202ec07f01063742010c00300fe020c010892f00da22a43038885059a3c3c409875f04fe089c115805c80db21544758021125e01b4001863f1256000c78788130ef2180c34182f700fa0204041835f069e186c3368325198e2efc725406d8006020404188d10d0e1a7c40987791fea23aa010c0210dae2bb442a405d830224aa010c003004224ac07e91b110a9008642a800300fa060431f82350e2e30142cd82708017414c4524003814a000c42a806d108a01fc04188430596002c35c805c8017000c052885500da211405488590cfe0084437884305960d54005807f01064c6c72a87870c161d7c434827b044e412a054c0a909f2002a054c00b000602a47ba886e8153000c0528855108601b442282cb00fe020c303805c80db02a4036800310c602040428ff3206e21640ab885e81531f4c3c080a880db0294001806d10a902b633e8d50815719f48df406d80da002c001884f01520d443c08779107a1e1c784885f108620cc745886e80db184c00580a500da02b4493406d8c26002c03680ad000d01b603680810106414c3bc878706a2184c00580ab015b1b4ca0e40ab90662232036c6130016000c03680ab1936219a055d41d12f102a600180a50102020c427905310a901b636886d312f1002e43b800380161d7477d80a5000624cc040808320a62432005c00300da232400580a5126601fc04180d9131a01cc4c3890911390286278858480db000c48680a5000624cc005806d1df60d44050895f02ae252433f853310463e34304817b131902860528003126601b43bf87d1014225b477d835100fa0204041868925e2150496180a9129219fc29988231f1a18244c687e1130d02a6001800b00da1dfc3e880a1268225b2050c003010202147f9894902ae40dc4af406d814a24cc01dc0810106414a010c35500fe020c01d400b8006002c8d888e880170294001893312fe020c44e800b11920b2c37c890c8017000c0528933004225b429c868b113a020403f8083121a0d4437c877725e20b4c2a4857d131a257c6468d41130e173c4a44003814a002c001403b8c0e0a02010c081010a142c758935e8007000c19d800300da0204042807f185e02a4677400380da0084040808500fe020c1ae80ab0006229467c8d87187206cc82a8907059e368415781868007008403680ab06ba0204042807f0106414c3be878119f230e45c88763107a06c40d78c611a5e000c75080b901b200ec47240038102020c8298781107a1dfc3e880850a82000c46f850b1e12236c97a88d68007020404190530f0220f43bd87730d16479430d82f506a2028400180ad00ae15dc2428850815b4e1435f40ab8102021445488eb124e23441a98f050efe1e043e8883d0a163a8478489210a824bd448d406d804202040368541015a02ac45488eb11a20d4c7828f251d4102ae05680ab00da15040108081010a01fc04180b902f2414c978877d0efe199c34587630fa2143c2fa80d911b64e4c47240b98102020c0be88a4815b02ac03691470d2601f4040807f24ce04ac19d82f716923004904837b1d4502ae03691470102020c055835d19a902ae04080830682334a054c1b124cd01b603680a9036202ac933834706ba020c6be40a9815601fc0418c2301520d72055c0210bee3934037c68f238501b603685f700da0084040807f010617d40568c0b170e345403780b91a1a02ac0d28ceb0c6204f449789070a724174978868912b502e682880b91e7a1b448bb887a815b01b42fa8021015a02f41579204817b17a405e848920a102f6040807f181902e62f89050815b01b42fa8021010201fc05e8c09170a01bc05580b9034a339c68780ad199603b40da92d9217a314c354817119fe342c24382b1059e244a056c0810af6342c3568cf081571b4432c8ec11e5d01be01080ad0da201bc05540bd80da17d401080bd022e02b403789730cfa) (ReplayFast.packedGroup 6 0x23b45b7404596d6016c3418a570d3e204471b939910321bcc40987a1010a09bc4b280390c2631bc30284550e1a036c30d861f05aa17e420184230ffa011404883a10e0e044c0878b4b0a9e136473f408594ae016c33d8a9f06a602ac5b78187059a0212055c8ed007102a678788130ef20d7c05e834880b700e402d80a9247224ec94d40a98ca6016c5518b0b06a602a45b88a5b0456182433e8b73059a02ac738904d0eca105c142405b8072016c0c78b0b00b6296c0548b710c1219f401c8533032a2dcc0469321166506560c58ad700b62c2c01c80a916e2182433e86172642352c599405b807246c40548b71032a2d341d1929b044e2c2c304867d0072016c0ce87ef09e64adc599419d81522dc430485b280b72b5c0548b71032a2d341d182270c12016c3f485b280b702a45b88b0b032a2d345b6819b16ba0bd43458237046225bc71b876f1d420c542a0814500b5066e5478acc832b00e44b78c24831f0da45a640a9988e065458580390336270c5998aa3031e2dcc16783530e82184405a85e302be098c054419b831e2dcc5518b0b06a61d045b69239032a20a4379894514b5065601c867f14862d320c7c1630071062e8d88038830f180c3038a9e817b186c12240558c364fb42228054814b19f430480ad1caa222c73886f70cda36f2027c0a5017900e601c811913f9010e52b8b07153e2444597403980861a0c0128227009e194c01c8cbf13f630d4166869f1172204c3af86e28073013c01c91bc809f010c01c804f0d721a0c95c860d1541013e021818b0e89010e0278609007246f40218025046e08c430990c91a3e2552027c63f0072065431f8b07031e3c3c40e878d102238dc0218187165e4c4c755804f03ca150490c8b6e831f18fc01c80c315a62c1c1af88c30692063c0cacbad2379063e1318601262d010e31f804301862b4c5838b6b05ea4b9c5ad815707922d2c26c901321be15040a291a4808718fc4fc8039110e010a0c5c63f00e627dc01c91bd0c1a26b20c4c61301724c8c2fc40398312113c01c86bd10ca276c4fc886b13fa030c17b938b2712190c08e823119d21a5c4f78679250a020c4f24039889e062431f823913b600e44fe4189935a0d4c4e641878012180486493890462190c01a8239067e269419293231a6d061618880c313be04be18880c30d0e1a7c409881d0f1a06143bc899f025e4cf41318e2913a10616626836a82ff4ea42fd417d927e36e2067c0cf017e0aea0bdcc2501f105e633e860b244905c635880cb1765047e29e811e82d3089c14f41638e2e09c2026c35d009a4bfa0a8cc171a8904463a1865a81e708ac1aa841c8113221c07e406f93ae46c4013c0f302a22c8c013861b273a01569d4806e804f054459180f301122c6402a86d3005e3cdc41c86f3004e1c34590405582a22c8c0888151164603cc02a864082a3009c59080f30c2235541d08abb0d0e1a7c4d3802f0bc624544eb864701ed03ce55d8027163e046459186870d3e204c51a80f314fe274c1158a75083903ce58f8b2315761a1c34f88130ef2030c07e861315ca0d7c17a861b0bf6098c1a78197026632ea013c4d30a3a009c58f924f164618fc22e89d6804f2c8c07e802702a23f02013c0fd0bce4c8c01382f70d2e008c53f802f122a08dc7758b050806215c58c80f316350546591833901f9052e19c8010802f0bdc04080828007000c00b414380063b4209ec003250504d60018ed48263000c387410f80061f9a03ac0031d79004608780110bc61a5c1e285d1066622dc1bd91a08023178c34b85d72326009c12883c50bc6175c30888b7236601d40088853099904ae095810f8bc623ec34b8611116e3bd417e8491021e0c2a095c12b03021a5c1e285d1066622dc1bd412b8302178c34b85d72326009c025812b026237641e88ef4826313442008611116e46cc1d882fd10ae1332095c3cf1de9048608b8c91046216d208bc237215903b627e813481b333b4817401d87f606141fb4009803a002205ec20d166102a68d08ef5044e0eb494d8e46814b49bc9318a82810b01c45b5408382860d92040c231049e09a4112407f87361772036c37d05d1018e9c58eb680bf1a2c8dc405d916e04ec1d68a95076500ee22a860511960e8419a854721d5008633f8fa08017018c02f825e8007000c409805c8007002c3bc8003004218fc036803b00fe04ec113877900da1f2c3f58081010a055c30488f70b6640dc1d082e711f101fe001807f061a19dc17b919501f901fe001814100490086052877900da1d7c010807f00762294484887e80db0084040808300d902963af8021000601fc0418181044e00ec452930310fd00ee3bc803b0041002e00180210cf6029405e853301b2002c0c088bf06aa18343fa400b81021d7c11380a90ef20084041800a81b302043bc80210006020c31f806c817b1d7c00189410302089c054863f115902a6010807f01060d54a1740a58f4202f43bc80210102020c82988f080fb0e84089406da0a62402007c1ab001e052a010c02100bb3c3c00140218042000c040807f10261d7c02e806d00fa1b6405480d90dce0cdc9c4938b091e183c89180a5065e05a41458beb1801036636c860f224621a205ec08500fe182481c40a990261f2c3bc87eb000604a40018081010a2a7405e890111f21b9c2858643066e)) (q (ReplayFast.packedGroup 6 0x1568d881fd01f63a6c0f2805515921a1c8058351172e001a02ac1fb236207f407d81e50d46206c40e87e50f1a0db41a880551a4a2c1458940ab804e1a0c3788b3480ef134487983c917e5015605d8b34801b2c5402a8b3b1312003403b834309da26f457082f5079202ac0608a05260a49b40a28066815713b41a186db041201ac5e1838680ef00345b3800b00aa2cec0c18b550a5628140dc81fb02661b0c0dd8197211d01c60a282ee80bf48447a9875880ab01545028a65001a002c58a8351254e2dec419878d00be3a5c0578b550a5634dc35f405f94ca2c5402a8a05254e2dec169800d16ce33145ed4055940a00340058b7700be2d9c8d8846d1e122b8441a87790f9635ec2018b1506a201541a486c504c617f200fc033003d0036502800d167614e458a807100be0152038c00d162a2cec9538077015501565b3835116ee46c42a4805515c10036430800d16ee01c458a400d837207ec0068539266d00361a186c11312341423f840b25ae0032038caad00e214c45568fa7236202c40c18bec81632b84345857506a6340c0b0868d1dee065c29c932f16cd017e8d88ae1162a02c45bb8367131201c45568e9b17da015c05b800b0a7211e42b380550a82147c0cb8f050eee017c3c081e50c361afc69b8cc71a260b7c0b540559d42015491640b796ee3a6c5aa8a6505ea02c4250854526be43648959305106a0b1416887cb2162101407540b186a22c52057ce9717d902ae7948a6505a624445bd8c9b155901de1a889890f0e1e143c687791c6e01dc2058d3700422d5423988d515c21a5c32889471dc60bcc5b3834b0d12065c08086cc80ef3f5c5b386890d9a1b2c2a0861b05ca4e140108b5480ab079441a877900a901c659d8a6526361e1471b87870ef21e3459d83550aea183429880210fea2d5432f86630d9a3b0c2a088c7018101568d8813304b62b82023c2311e1900fe15382ad04b900ee01c851d0076272c01f8039275a2c9c0238b29165600ec35d891d00aa1c3440087ff0fd638dc05b91e5044e2d2455e4047807e011c01c403f993a00ee01d8b2b0a3a00e201dc03b164e4a8401c403b88aa14c401d8b290c0618b433e8039123a01c487580550ae500ee01f880113b200e428e8b2b146e18143089059018e2c9c037805708aa19fc010803b0eca089c11c8a810ae62ecc0658636807f00e428e8b2b0c0a18444ec9059018e01bc02b807680732cb451b8039150200fc594860d13b2290c037853301ee05b4457835315cd00fe057903e80733c3c4098039165618fc59480b1146d00e63f5863f165228dc3018039044e08a41168025015600fa058c51d165a02bc54086170072089c0129019236203f2057c22b007102ae48e80b70282044c1138bd3061900fe57387b50fd6245c03789d90ce2053c2d4811d061a0bdc55e803f165a437441881cf0206000a01cc0ab015e1fac59586030b66276401c80b0816f16cc1d0811301630e8c03740af8fd602ac59586030b6219ac5968f0f015e2c9c01186dd1502184c18f800b22462762057c7eb01562cac30185b3074202bc07080c2815f1fac30185b3074202bc3ce814113b102be17b810500dd02ae269851d165a247401180fd150202464d2837e810b3d8c176405b8c220242029c1851381013e36c82e30c2e3124891800a808b157c0d181508087184407a817e801704640054039868e0b62005c05b009e011413780390016058c0218f0e808b0114055804f00b618fc583404580b6062c01c800b015646040278045010a2b4c5b592e716b63a6c5a584d91095011602780450016248c0298b2e8157013c005803902c62a7a027c00b00b6062c3078039203203f2021c81d0f1a0114021400b80b6062c0058a1d0d0e011451c80ab009e18fc0c08a11044e02da005c05b0156013c0c5804500162afc87a881310321d7c379863f03022a0c113817106a62ba2005c0ab05a6016c0c58f0f103a1e347948ab301560b4c02d8f0f103a1e3440c874d0016204471b868323ca3a841b5836f0c3a187c35d81c9117215f405e40ab809e062c022805b1662033456a8085015e2a82027c18b008a016c0278b31019a2b54343869f1026204440e87791c6e1dbc3c691e51d424c6c21e8b091c521f744a8404f83160114058804f01560114058804f24de016c0c586030d061a7c4098811103a1fac3bc876f0f1a036c99180e681b70b4c50e816f145502c602d818b01621a0c3018bd70d3e186c409881d0fd61e3406d80e71e5228ac02d80fd0d061a7c40c874d001620743c68f290c062f5c30f88111c6e22e422984310aea2acc750845706de15040f281c90b3e04f42788cb715e9039e30980390316016c341804527da17e49d484cd27de177459282e1196e009a06dc05b01fa1a0c022803901b649f4a0183a101c30e8c070806e81b7016c341869f1026036c53580f31439036e02d80fd0d06180c5eb861f0d3e20743c688111c6e22e421885751d4240b41b781c9116602f607381428163062c022805b165e2b4c87a881d0f1a02ac93f836a81572b4c02d90f5103a1e34408876f10261de43438045165e09bc0b78b06814304fc0504045808a016c0c586e6813b1b6404e4045808a016c0c080850c2202d4308815f213a02c42c9409182be025c135909c810b18fc02d4045807221845838039008a) (ReplayFast.packedGroup 6 0x46f44be8da8809300f40138575000201240c1801502ae01da024c001112a05ea01ec0270aea000402b803d133e28bc523802709b21a0c34e881d0f1a206c3f288111c6e000444780490c5a012c457860d05e2013c51e8eab1e5201642a6854f0d960a9c03a404b804e1a0c34e88111c6e00041a88353147a013c50a40498002009c341869d10361f942ba80cd1b924b0422a909311ba0d4c49485410a9228f450a800b149e04a41188695079214e423c823717ee133c2628049150d00f6013857500ae18fc0258a2714121364110804b004e289c31f8a09007a0d5451285831452009c26c8181046a00fc2ba8055009a033202ac63f0139012e01e863f004e012c1a88353141a282c26c8583141e015404e80cc80ab060411a803f004e15d4026c4551252002c5da85390091012e0c0863f004e15d402b804b237a23045388daf09b2166c09c800a809718fc013857500ae36a48de403d8c7e009c2ba805713322e7c4c884d90441009e000807d007a009c51e8a5d143e04bc95380cd0096184c51783510151012e0008a3d0cf6285449d804b212d009e03e803d004e01cc0668caf09fa18440c082350c7e01345058bb50086355406e8c7707420152026c073019a32bc3088d550c0e060431f867b00f22edc5f787f50f0e265c470836a804f060403e803d046a08ec31f8001284a19ec51d8a13004e425c06685ed009900f603e80090106060431f8235116e301406680871426181c0c18057007a46f2043c009180a0d0c14640838686000452e8903133d01f600091b1133e0ce4095403f8476060201ec353000d009e293849700ad00060008027007a19dc23a847300fa00943098231007e057a03ec07d044e020a03ecf0f004e000440987eb0c1201f42d94083807a079c013403d804e00f46cf80c280d3184c14c8087053900fe0458082807b221c013c03d0186000407e803f011e00f4373802706a219ec78788131022207440a87791c6e1e34034836b00160b0c06180010c261a0c4c98eab22f615040b4408f807a030c00080fd23021b9c047802715622bec04b8a26811f00f4061800101fa00fe7878133023e07f408a8095011e14f40dd8c7b0a660e8c30486132192204c3d08105084e0be417d8453014e0cb496d403d9e1e204c3f587b5007e00f2044d1ad1c4502162938ff700ad00fe48c814e807b46c434d8f0f10262054000867b004a08dc118803f00d226ec005803d01de216c441403f804a0004118823723324e2ca0d8188804730fc00540018112000437385ad2712190c8c4860f264617ea000c0b70c06008c04486e71e1e204c3f583110b5a4e243218337044e4e9411e91890b66000410781110d2e060c01f87490f3602ec30d808527de360407681528177360c78788190de645d46c284ad0b8635fa01fcf0f10321bcc3a6831104920934163803f281502de01180890dce46c44d94023804602243738f0f102238dc2d693890c8601ac11e835906ae00ac1bc90210b49022604480230aea02da044c08901763c3c4dd8812817702ec05b8a84817702ec0448f0f103a1e341b580b7154e049c09140bb8b5a02f405d85750029006629f80192012050438a40bda3624a9c07e40b7816e02ee05e86090cf60224787881510261fac0608025044e02ec2d940c1818e26a45de80c0818f030c17b8f0f1026031c08289aa818f3c3c40e878d26363c3c4098995176e239a060c08902e502f601189ae81770e849b391a90015022604480bb1e1e0bdc40991b1020a323a05dc0c301fa02de29e813309fa07f406e8fe503764d6c0c68c3f03550226044868309e21aec34f88130fd6035c4b840a78342029c01a40ab8c12118204bc6030d0e0b4c45c90f5102238dc18880c301fa114c755854125b501e61d488b70c2208d41bd859b012e057a026c04d234101de52e92e7149d019e29f84f701fe05944968c5e80ab19ec84b8c8700aa18fc4928a0c80ab19ec84b863f141d012e35e804b00aa20cc78f90f480ab0d7c30d806704c617ec36080551d56150402b8527063613449f940678d0e4fac71440558d0e20d441b883d0ef21dcc3c6844102dd012e13e82d32669003e007815d067212548d884ed004a012c0c9400f8156003c10483390b9a505c103400f817602ac02a81f709da019c24a837703ee02dc055815d09420c8403b80d51926365c2e585c521a2131c6e5800f1bb6396467982a7087638846ea4077849e0c840ae869900ee03149f883cd0886055403c83f918d20642033c15d24a24b7c90a8067017a113403b40558156015443e92cb0b9902f603385cb1bb102ee19c80aa816f02ac0ae869909ca3fe423881d701921322055c05501560824058c0c300a502ae02a80ab02ae060c00a40ab80aa030c05b897509da02ac0578343016207dc34a83c901762ebc03384c70b563b1c786812109863d8a05dc14521ba001a05bc1e500aa13b405580af040a0d0c05881f70186015c05d8943016e0f2405e814521ba2be205ec695068616ac2658077098e03646648ec6816f1a1c34e881b0fca02dc2c340bb8d0e136434e881b0fca4cc405bc02523fa30c420884171b9e37141cb943a8163030c4e040af8186061456140ab818607941b3818515922f3455b405583ca07f474d81fb236213b402a80fb004e1a0c59a80ab12ee002c2a084792421))) (q (q (ReplayFast.packedGroup 6 0x20d4366400d85ea1a2c1a887f510463bdc9f381250ee23bec2aa855301ca0c4c10a8e288003000400640fd800236ea07dc0011b1903de0008d2081eb000468840f380023642077c0011a6d03ae0008d3c81cf00041dd40e380021d5a070c0010bfd03760008fa681b7000491840d9800221ca06bc00110f10356000897a81a700044a540cb8002263a064c0011269031e0008b46818700045b440c180022b4205ec001160502ee0008b62816f000457840b180022ce2057c001167902a600089a2814f000450340a1800226d204fc001158902660008aca812f000453040938002227a047c0011525022e0008aae81130004554408780022a22041c00116f101f60008adc80f7000453e407980022c5a03bc001157101d60008afc80db00044874067800229ca032c00115c5016e00089e080b300044ea4053800228ca028c001153501360008a528097000450c404980022902022c001144500fe00089f4806b00044e2402b8002292a013c00113d900960008b56803300041d083a3001a08e41198c9e802f11cc00540158016102c2cd837a801f038c09a4001806a003c00b801509a6000400c802501620c041464019806a005c00a80010cee14f40228c3f183606ac0b38064800300d4000800f002a134c00b8aab0032012401f8695079230fc2739233004e305401591bd27de18ac245896a809349d400c403f802a005c01f8018808b005c00a803f89fa037200cc0350002003c05884e1006a005426980171556012a00ac017006a000400a8b0515560064915804a803300d400b803d003100ae7b185c50c99009e1e491f5249a0ca41b193548033005401a8e9b00ae005c5828aab237a00044b540158056026401a8017005600fc15f8301002a052400c4015802e00d40078015000230a401392e7155600045b28a97059a04da01fc017006a0054555802b000248ac02691bc8057005c01a800f00560054555803f06ce012400b8035001e00ac00a8aab007a00fe000869b02fa015c6148cb2802b082c22e8014805700d4000800f0d3605f402b8c29004a00ac99e86230bce4ea47d49274805704a400b803500022aac6594017806a005c094802b007e20c411885410c2623d400080450a9227fc1a181171111011600089f3046e222201fc017005604a4007869508f239b402193ef0c364b84615402b801e0594021803f000200d40078c290016184c0158bad008a154434f91db1026186c3e58088808b00044f9402b802e218401a800f2836019c0154017806a0004007867b002e002c0b28653008600fc0228bad030a3134567814d0fc5011600b8035001e194c0b28043007e4c8c028800118520594005941b0c264fb42fc8263080613342ee86730d3e204c3bc87cb014230544c58551008a2b3a028c6130d361b747e5802a80874ea4129862b27d900fe1e486951c7900ae000869b008625740be9012802f4c8c01a8001001e506c3098027198e4fb42fc826304ce4ea42058409002e19cc34086950056176401f84d3008606140968149127e1a8c409877925ce011601d8e291601010e0008846807f003c01a80170ce6000402986130bf2102420593ed04ce331ca0d869b007d00ae34d85e70d3e20743c6802b007f14e489186dd04021c9c06980931261005e30985f90812102c00793ed2752099c1ae80350002506c01385d70bba0bb42f383c907c20f4c1ec905718521a7c40e878d002e14d401582010b3e145441285c700a2155a015c001030a02bc626883315bd005e000869b0dba24fc89187f7050e0092007c2f7002e00d4021800f23620052007c043006a005c01f8aab001e00040948643047a00ac8d881830b42317449f88ae8087005c01f800f01da00d401f8001002e2aac34b8f0f102619ec8d889850086251c60987f4808700044c28bad1a7d00fe00b85e71371005e021941b0c26003c34b8679002e0164268803f008a24142fc837f0672163444883fd02b2171470f4017806a506c34b86790002005c01f8c1480b3506c309800f0d2e19e478788111c6e204c3da80350002005c01f800b008a17e430d80591f820c3418192431685016630980450bf218a434b8679007e1efc1338043283600d475180590a7a127c10081c1037a0c1c72140598d2e19e4309803f0f7e0a1c01a8ea32836005c6d8804314f6000462688af067213f46e2841f1861011634b867901022132021c613001e1a5c33c84671e1e00d40228057008600fe34b86792836020401f859c8087204471b88130f960004005895d0a0e100c02185f8808b506c34b80170cf1010e30d914a807f174c11b8024801f003c01ac611030218fc05a8d5500b600fc45b8611016a060411a80350aae18fc2f18ce90296010c4538fcf0c5618a42cd809f10ae4dc402c806d008a23f400480350b6a0d74183811b02ea37ba022c8b70c2202d401a853511ea0114174807b01a501b608581a30a260c2c06986c700da01ec34d80090db9010e01f88b70c2202d40c08235006a052c0218d550bc601649ce85d907aa00240c082350c7e009c1748e851af101662ef86230296042202ac0090921013e5da8219190d013600081831309012e0008c5d2379012600089ff13d200042c189f2807b06e493681fb26421b0c33b867516c23e42013c049007a18fc5218b9f004e15d45218fd50c7e) (ReplayFast.packedGroup 6 0x34144858031000200648d8807900ca0bd40cd80c325120f1423d83cb006e017c1f4800b073d00de2a288f300e24c12010c3430005001601285330cfe032c001803b10561eec0028613006e020c010803900022b3406180138c86004a01cc021000a000c11c93888043019401080c30d160094299867f0076001432e861b1c9d00de012800300d603f4623846b0205008600280250cfe00ec299882b0f76000c2348021010601ac07880e0804314cc33f868c800b000c04580050c22032c7c38d55046a0152002c0cd004a19fc01d853310521fbc00080f512c5000e0018021000a029a010c021000a036c01d867f00b602a4046805880430014013401385ee41f40408ce8800b46c4001803b000a004c03a80790cfe014c169802101d64aea010c03b00060014009807700f2014c169806d0042028a009c0b7000b00dc001803b06ba001405780c900de027c024867f05ea004c01c808701c60ba46818d93032e3ffc0998da324c2316201cc0290043186c01040298d162fa436588390de620d43f58c470c6a000412a80aa8043184c01b85f90bf64ea409988d9012a0a2c18686df0cea01fa009c53300dd0016001803b000a019404c80450cfe14cc046400d8a6600aa002c00500ae000c0998cbb032e4c443bc87870a6600949b9802a800b0d74001803700760014099803b001a329c5f6400d86a2438c91e8f32800b038c1748aee8007000c02c8005000601d49538007181e00040cd8b050179000e00191b10006004c0028c0f17da00ec06d80fb01ae1f8c01f8339022e2172001c005181e004c0018bed007609bc01a80db00b603640064003800a004c6078bed00024a9c001803900dd000e02b803b00060d4479987f50f0e008404b80d5005100860f281330376065c0564013800a303c5f6803b0026015c010806f024a0d4401381e51046000c77d91b10266096c04c4021800a043c00285330cfe004c01d804b06a200843fa8781106a4cf413180671c5201f47848b050181019ea0d80908097001400980398162066c582803880271b5c0859152800b019c02d800517da019c07b80db009600ec3fa878701120282002c067004e019c025803b011e01cc06d80f70cfe1afc3c0809d0bda027c05880050672004c01c408f81ee19fc05080db0fea1e1c044c91100b1019e01d800301d6019c047861500e622dc2f680570b7636bc1178089032e039433f90d921c6001a047c03b0006012c000808f17da000401d80670d1603ac02585330d7e1e0404e83a30149027607580b71f020d22033c0670cfe2fb4069809c80cf00ec00180eb009602cc000808f0a66019a047c08f00de05e43b68056816703ac039805700cf019c8d8807680cf00ec3fa878700ce012c48880b2809700ec024802b009619fc1aa80210a661e04054805301a246c402240d186aa1fd441a91e50692186c1318d1c807700ec07980dd11821834050809d813a493c0688daf006e0222068c717249e4bfc818939d089620ba044c0ff045d01a634c810105ee19e201dc1110c0a1aec077811b011200ec068835d00ca1a2c06682391ac201a446583ed04c60d2437c877b0ee6044c4a840d181a203ba08dca0101dd044e12a8259174d0446304810f981e0002081c0f100010396766802e81a308e42c640c5827603144438c44818b138c811810f08e240a4877888707a6478434a815b022603448888712815b14a42a283510206390433380e481131814057403b8c0a01e201bc00302221b0c3048001116e00ec01b80f2807732342f6924f1dea031441792fe803f00bc22a80248007044429e853f0006007c056811b011200ec33f865f0056023c36691271221046e03780b10cfe234c059d1b1013d02b600f8003022214fc03a867f0075022600f8003022214fc044803b0cfe197c012802b0d9a449c41940898006044429f8c8d17da007c01dc527104638dc77b8667024500a601780970cfe11ac0468e510236020a00fc0030a7a044429f85270a8a02c4003802f0cfe007c35f878d012e48944198089010632340568000803f18243068605000202246468082800714f408880290a8a1b1429e802901d614fc088800300ea00ec000819b017a04cc8d8801f00ee43640cc930505e6174c680403b80da00da001c0eb06a203240018001006f08e4125400386a214fc037853d005203ac35b8111033600ec024806f08d6032409991b1003e027c17a868b260a436405987f9028a072c08382410b52212401b8002805300a405840ad822211ac304853d0cfa149c05688230f1a38dc09180d58a8a15542a980d50162049479482c505a2050a091c5270d8a39444f886ce80cf46c4033411f90c202a2035c11d271613f4350806b068641dc0ef9102802f005c08784988237100c77541138a0615ba005c40b0015044629c800a821f14dc005410b8a6a002a080c4790015033e3048146808f0be402340c5818a033a030c4850201000e0308002800b14bc00241098c06200a082c4550e1a3a0c2b088008207370c284410180ae14ac07ec8f500150386623800081b703f407086af01b5037e3048000817f0b8c36c80bf01be099c080810303aa400a081c0bf01be099c08081f707110406874899a81bf0b8c05f86d90c2e06e43ca40bf953a43a417186d90c2e118c32c80bf01bd03fe0d0800a81cb)) (q (ReplayFast.packedGroup 5 0x1a2c002800d0016004c0738001021a1dc417a8313048200ec5f690e3062a041c18b88351d4207348f2861d0c3e1ba43db87ed0ce216a40078051054a091a007c10d0e960b34115913f04c241341d2800e802b004c05440098006002c002862d003616f42f18015068600240768309046a0dec24880b5078a1b041b98b591516007200ac04f1881004e001800b068600f499081fb026606e411d811501363eb40318382800f01d4002800300160164029806d00f6004c00c89c30b26001c201801523a22b643e74019801600f40014013a642000a006c0db0006218402b400b8006002c50080008017002c001800d023e025a006c00d001600ac1d1800508aa0064009809300060d0c09080a900660d0c08b84ed14d204cc01683f307da3192006c00b00560e8c002845500260114345800d000609bc1b3803b023a40bc11390bf021221c402082a70ed10066005802b0006013400c8001003e01ac0cd8096803f002c0158469000603c43d98e370152218478480968027002c015800327124e2c1138239023a0004009804d08d2033a005c0210006007c9c4823900024e2c08e8231044e190ca0d861300c2002c0098023017217f414386a08047001401d83a3019e16bc23488010e1a02ea009c0032836004a010c003003e00dc00280032716190c9c4823101a6184c00582390002089c01d802f020a15242a28069018d002e05c800a803f001431680030076008404c868b0c2600e4042801f005e01d4438861b0cba031c0138be105fe0514268834302664992010c03100460bd4002802104720004113826f000600ec345861300c20e8c05580290fd21fc43f9861f0c3a002c71b876f0f4e1d3c2018ea1062e0c542108425039e115c318813104c21c249e340238042089c11c8001004602ac3f887bb0fd600c40038025159a186c32e80bc804702ac3f887bb0746000c03580cf01d211a401180bc8063008411c8001044e0e8c05587f10fd61e9c4008005008601f430987fd13e21c32010c0050076311c000803101320e8c309804300fa008422a88010c66186c005865d08061ee406040438006218401a4031800600c402380490c36184c005804301fa52442ee86751e19012601880390006218406d806b0d16311c000803b074616bc94e4039800600de43080268063000c0189321004d00c600180211e1a009402386750c36506c3098043001601fc3124025906a4792010c003188e00041d180570076226c2d740199402000a005c61b0bf1001600280210016000c05f938900360c2431285e70935002e002820b000500160538003000a0094065807906a6022c43080830042) (q (ReplayFast.packedGroup 2 0x4ec27b8016800f0284002805b01ba036c000867d244a02a2002c1830007000c00283370022000c00580052712004c006822701ce000401d8bed0dd21fb40558018800b004c01a8005000e002c00980e7001a0024000810d106a1dc434582f523ca186c00a8313047e00649f7800e8033004c013400f800e) (ReplayFast.packedGroup 1 0x8c800300ba000400580070003037c00480010cfa001400180c5001a036c07d87e3007d00360bb8002801703e400140098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29668 : (runProg 6 (evenMask 217) (s29668,get4 s29668 0) p29668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h100 h102 h115 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z5040 u14 14),Z799,Z799⟩,⟨(R u100 Z1870 100),(R Z6922 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2772,(R Z7821 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4136 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,Z5238,Z1100,Z1100⟩,⟨(R u121 Z2128 121),(R Z7218 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018⟩,⟨⟨Z387,(R Z4399 u93 93),Z387,Z387⟩,⟨(R u90 Z1316 90),(R Z5553 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7376,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3355⟩,⟨⟨(R u76 Z588 76),Z4682,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1652,Z6245,Z1652,Z1652⟩,⟨Z2472,(R Z7648 u28 28),Z2472,Z2472⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5099 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1945 38),(R Z6972 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R (R Z2848 u51 51) u53 53)⟩,⟨⟨(R u7 Z302 7),Z4195,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z5289,Z1129,Z1129⟩,⟨Z2189,(R Z7264 u31 31),Z2189,Z2189⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4439,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1378,Z5614,Z1378,Z1378⟩,⟨(R Z2345 u125 125),Z7437,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3424⟩,⟨⟨Z632,(R (R Z4918 u14 14) u84 84),Z632,Z632⟩,⟨Z1712,(R Z6784 u31 31),Z1712,Z1712⟩,⟨Z2503,(R Z7699 u31 31),Z2503,Z2503⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4050 u14 14) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R Z5125 u84 84),Z919,Z919⟩,⟨(R u71 Z2010 71),(R Z7020 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2913⟩,⟨⟨(R u71 Z324 71),Z4232,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5436,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,Z7291,Z2234,Z2234⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z485 90),Z4567,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1430 76),Z5754,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z7474,Z2401,Z2401⟩,Z3498⟩,⟨⟨(R Z704 u94 94),(R Z4960 u14 14),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1791 u51 51),(R Z6852 u31 31),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2644 115),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4088 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5176 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u100 Z2074 100),(R Z7139 u31 31),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5497,Z1222,Z1222⟩,⟨Z2269,(R Z7341 u52 52),Z2269,Z2269⟩,Z3319⟩,⟨⟨Z545,Z4623,Z545,Z545⟩,⟨(R (R Z1603 u93 93) u127 127),Z5799,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2432,(R Z7586 u52 52),Z2432,Z2432⟩,Z3530⟩,⟨⟨(R u71 Z749 71),(R Z4989 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1854 100),Z6896,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u115 Z2694 115),(R Z7778 u31 31),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),(R (R Z5059 u84 84) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u117 Z1911 117),Z6927,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7826,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z2154,(R (R Z7248 u28 28) u31 31),Z2154,Z2154⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z415 65),(R Z4412 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5563 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z7384,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3373⟩,⟨⟨(R u76 Z592 76),Z4688,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1656 u94 94),Z6325,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2481,Z7660,Z2481,Z2481⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z868,(R (R Z5106 u84 84) u93 93),Z868,Z868⟩,⟨Z1977,(R Z6982 u28 28),Z1977,Z1977⟩,(R u117 (R u115 Z2863 115) 117)⟩,⟨⟨(R u7 Z307 7),Z4203,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z7270 u52 52),Z2207,Z2207⟩,Z3114⟩,⟨⟨(R u76 Z470 76),Z4446,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1385,Z5619,Z1385,Z1385⟩,⟨(R u62 Z2351 62),(R Z7446 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3430⟩,⟨⟨(R Z650 u93 93),(R Z4924 u14 14),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u100 Z1741 100),(R Z6804 u52 52),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2515 57),Z7713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u51 51),(R Z5154 u84 84),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u71 Z2018 71),Z7030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2920⟩,⟨⟨(R u71 Z328 71),Z4247,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z5467,Z1191,Z1191⟩,⟨Z2238,Z7300,Z2238,Z2238⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z509,Z4583,Z509,Z509⟩,⟨(R (R Z1469 u31 31) u61 61),Z5761,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),(R Z7491 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R (R Z4969 u14 14) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u115 (R u100 Z1799 100) 115),Z6884,(R u115 (R u100 Z1799 100) 115),(R u115 (R u100 Z1799 100) 115)⟩,⟨(R u115 Z2648 115),(R (R Z7746 u28 28) u52 52),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z5212,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),(R Z7165 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z344 7),Z4363,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R Z5513 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2275 76),Z7349,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3323⟩,⟨⟨(R u76 Z576 76),Z4639,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1620,Z5814,Z1620,Z1620⟩,⟨(R Z2448 u127 127),(R Z7591 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3546⟩,⟨⟨Z778,(R Z5015 u14 14),Z778,Z778⟩,⟨(R u100 Z1858 100),Z6900,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u115 (R u100 Z2700 100) 115),(R Z7788 u31 31),(R u115 (R u100 Z2700 100) 115),(R u115 (R u100 Z2700 100) 115)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5065 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1928 38),(R Z6937 u31 31),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7836,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4166 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,Z5274,Z1114,Z1114⟩,⟨Z2162,(R Z7252 u28 28),Z2162,Z2162⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z424 65),Z4430,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5570 u93 93),Z1341,Z1341⟩,⟨Z2323,Z7391,Z2323,Z2323⟩,Z3385⟩,⟨⟨(R u76 Z596 76),(R (R Z4904 u14 14) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R Z6577 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R Z7680 u52 52),Z2487,Z2487⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z895 90),(R (R Z5112 u84 84) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1987 7),(R Z6997 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2888⟩,⟨⟨(R u7 Z315 7),Z4219,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5421 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,Z7278,Z2221,Z2221⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z477 76),Z4462,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,Z5629,Z1390,Z1390⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7456 u31 31),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3446⟩,⟨⟨Z683,(R Z4931 u14 14),Z683,Z683⟩,⟨(R u100 Z1754 100),(R Z6829 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2582 u52 52),Z7724,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4068 u14 14) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u115 Z961 115),(R Z5162 u84 84),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u71 Z2023 71),Z7062,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2924⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,Z5479,Z1199,Z1199⟩,⟨Z2242,Z7332,Z2242,Z2242⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z517 u12 12),Z4594,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1504 62),Z5771,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2413 63),(R Z7520 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3517⟩,⟨⟨(R u71 Z733 71),(R (R Z4973 u14 14) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1846 100),Z6888,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u115 Z2658 115),(R Z7756 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4112 u14 14),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,Z5219,Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z7191,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z364 71),(R Z4383 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1234 u84 84),(R Z5519 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u100 Z2279 100),(R Z7357 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3333⟩,⟨⟨(R u76 Z580 76),Z4650,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5826,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),(R (R Z7595 u28 28) u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3574⟩,⟨⟨(R Z783 u12 12),(R Z5022 u14 14),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1862 100),(R Z6908 u31 31),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2709 100),Z7798,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1939 38),Z6941,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u126 Z2816 126),Z7845,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4180 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1124 u94 94),Z5282,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),(R Z7258 u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z431 65),Z4434,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5608,Z1368,Z1368⟩,⟨Z2336,(R Z7414 u31 31),Z2336,Z2336⟩,Z3412⟩,⟨⟨(R Z620 u14 14),(R (R Z4911 u14 14) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),(R Z6755 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z7694 u28 28),Z2498,Z2498⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z908 90),(R Z5119 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),(R Z7003 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4226,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5429 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,Z7283,Z2228,Z2228⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z481 76),Z4559,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5636,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2384 126),(R Z7460 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩,⟨⟨(R Z699 u94 94),(R Z4953 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1787 u36 36),(R Z6843 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7734 u28 28) u31 31),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5169 u84 84),Z976,Z976⟩,⟨(R Z2055 u36 36),(R Z7119 u31 31),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2928⟩,⟨⟨(R u7 Z336 7),Z4338,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5488,Z1205,Z1205⟩,⟨Z2254,Z7336,Z2254,Z2254⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z525 76),Z4610,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,Z5789,Z1585,Z1585⟩,⟨(R u63 Z2420 63),(R (R Z7529 u28 28) u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3524⟩,⟨⟨(R u71 Z742 71),(R Z4982 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1850 100),(R Z6892 u31 31),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u115 (R Z2662 u113 113) 115),(R (R Z7764 u28 28) u52 52),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z3753⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4116 u14 14),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z7198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4391 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5545 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2284 76),(R Z7364 u31 31),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3341⟩,⟨⟨(R u76 Z584 76),Z4663,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1641,Z5850,Z1641,Z1641⟩,⟨Z2459,(R (R Z7603 u31 31) u52 52),Z2459,Z2459⟩,Z3591⟩,⟨⟨(R u76 Z795 76),(R Z5030 u14 14),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1866 100),Z6914,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R u117 (R Z2766 u113 113) 117) u125 125),Z7811,(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z5044 u14 14),Z800,Z800⟩,⟨Z1871,(R Z6923 u31 31),Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z7822,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,Z5239,Z1101,Z1101⟩,⟨Z2131,(R Z7239 u31 31),Z2131,Z2131⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z389 1),(R Z4400 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),(R Z5557 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,Z7377,Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u76 Z589 76),Z4683,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1653 u94 94),Z6269,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2475 u64 64),(R (R Z7650 u28 28) u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5100 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1948 38),(R Z6973 u31 31),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u117 (R u115 Z2852 115) 117)⟩,⟨⟨(R u7 Z304 7),Z4196,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z7266,Z2194,Z2194⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4440,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨(R Z2346 u125 125),Z7441,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3425⟩,⟨⟨Z638,(R (R Z4919 u14 14) u84 84),Z638,Z638⟩,⟨(R u38 Z1729 38),(R Z6791 u52 52),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2504,(R Z7701 u31 31),Z2504,Z2504⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4051 u14 14) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R Z5148 u84 84),Z922,Z922⟩,⟨(R u71 Z2012 71),Z7021,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2914⟩,⟨⟨(R u71 Z325 71),Z4242,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5437,Z1182,Z1182⟩,⟨Z2235,Z7295,Z2235,Z2235⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z486 90),Z4568,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5755,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2402,Z7478,Z2402,Z2402⟩,Z3500⟩,⟨⟨Z705,(R Z4963 u14 14),Z705,Z705⟩,⟨(R u100 Z1793 100),(R Z6853 u31 31),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u115 Z2645 115),(R (R Z7740 u28 28) u31 31),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5180 u84 84),Z1023,Z1023⟩,⟨(R u100 Z2075 100),(R (R Z7143 u31 31) u52 52),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z341 7),Z4347,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5506,Z1223,Z1223⟩,⟨(R u100 Z2270 100),Z7342,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3320⟩,⟨⟨(R u76 Z573 76),Z4624,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1604 u127 127),Z5800,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,(R (R Z7588 u28 28) u31 31),Z2434,Z2434⟩,Z3531⟩,⟨⟨(R u71 Z751 71),(R Z5012 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1855 100),Z6897,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u115 (R u100 Z2695 100) 115),(R Z7779 u31 31),(R u115 (R u100 Z2695 100) 115),(R u115 (R u100 Z2695 100) 115)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,(R Z5060 u84 84),Z804,Z804⟩,⟨(R u117 Z1914 117),Z6929,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2790 62),(R Z7828 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨Z2157,(R Z7249 u28 28),Z2157,Z2157⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z418 65),(R Z4414 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5564 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),Z7388,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3375⟩,⟨⟨(R u76 Z593 76),Z4722,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1658 u94 94),(R Z6409 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2482,Z7668,Z2482,Z2482⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R (R Z5107 u84 84) u93 93),Z877,Z877⟩,⟨(R u7 Z1981 7),Z6985,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 (R u115 Z2864 115) 117)⟩,⟨⟨(R u7 Z308 7),Z4214,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z7272,Z2212,Z2212⟩,Z3115⟩,⟨⟨(R u90 Z472 90),Z4447,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1386,Z5622,Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R (R Z7451 u28 28) u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3441⟩,⟨⟨(R Z651 u93 93),(R Z4927 u14 14),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z6808 u28 28),Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z7714,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4064 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u51 51),(R Z5155 u84 84),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u71 Z2019 71),Z7033,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2921⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨Z2239,Z7302,Z2239,Z2239⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4584,Z512,Z512⟩,⟨(R (R Z1470 u31 31) u61 61),Z5762,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2408,(R Z7499 u52 52),Z2408,Z2408⟩,Z3509⟩,⟨⟨(R u7 Z716 7),(R (R Z4970 u14 14) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u115 Z1805 115),Z6885,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2649 115),(R Z7750 u28 28),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),Z5214,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2089 57),(R Z7178 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R Z4371 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R Z5514 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2276 100),Z7350,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3324⟩,⟨⟨(R u76 Z577 76),Z4642,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5817,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2449,(R Z7592 u28 28),Z2449,Z2449⟩,Z3547⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5018 u14 14),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1859 100),Z6902,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2703,(R (R Z7789 u31 31) u52 52),Z2703,Z2703⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1931 38),Z6938,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7838 u52 52),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z287,(R Z4167 u84 84),Z287,Z287⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨Z2164,(R Z7253 u28 28),Z2164,Z2164⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z427 65),Z4431,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5574 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2330,(R Z7393 u52 52),Z2330,Z2330⟩,Z3386⟩,⟨⟨(R u76 Z597 76),(R (R Z4906 u14 14) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1672 1),Z6713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R (R Z7688 u28 28) u31 31),Z2488,Z2488⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5113 u84 84) u93 93),Z897,Z897⟩,⟨(R u7 Z1990 7),(R Z6998 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4221,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5423 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z7279,Z2222,Z2222⟩,(R Z3120 u122 122)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4463,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1391,Z5630,Z1391,Z1391⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7457 u31 31),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3449⟩,⟨⟨Z687,(R Z4934 u14 14),Z687,Z687⟩,⟨Z1758,(R Z6837 u52 52),Z1758,Z1758⟩,⟨(R Z2586 u52 52),(R Z7725 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4070 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5163 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,Z7063,Z2030,Z2030⟩,Z2925⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,Z5482,Z1200,Z1200⟩,⟨Z2243,(R Z7333 u28 28),Z2243,Z2243⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z518 u12 12),Z4595,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1509 62),Z5772,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2415 63),(R (R Z7522 u28 28) u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R (R Z4976 u14 14) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1847 100),Z6889,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u115 Z2659 115),(R (R Z7757 u28 28) u52 52),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4113 u14 14),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1079,Z5220,Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z7192 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),(R Z4384 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5542 u93 93),Z1235,Z1235⟩,⟨(R u76 Z2281 76),(R Z7358 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3335⟩,⟨⟨(R u76 Z581 76),Z4651,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1637,Z5835,Z1637,Z1637⟩,⟨(R Z2453 u127 127),(R Z7596 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3575⟩,⟨⟨(R u76 Z785 76),(R Z5023 u14 14),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1863 100),Z6909,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u117 Z2748 117),Z7802,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5088 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1940 38),Z6942,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2825,Z7847,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u102 102),(R Z4182 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1126 u94 94),Z5283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u122 122),(R Z7261 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3071⟩,⟨⟨Z436,Z4435,Z436,Z436⟩,⟨Z1372,Z5609,Z1372,Z1372⟩,⟨Z2339,Z7418,Z2339,Z2339⟩,Z3413⟩,⟨⟨(R Z621 u14 14),(R (R Z4913 u14 14) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),Z6767,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,(R (R Z7695 u28 28) u52 52),Z2500,Z2500⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z910 90),(R Z5120 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),(R Z7005 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2910⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5433,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z7284,Z2230,Z2230⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4562,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1424 90),Z5641,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2386 126),Z7462,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨(R Z701 u94 94),(R Z4956 u14 14),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z6844 u28 28),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z7736 u28 28) u31 31),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5170 u84 84),Z982,Z982⟩,⟨(R u100 Z2061 100),Z7121,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2929⟩,⟨⟨(R u7 Z337 7),Z4339,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,Z5491,Z1207,Z1207⟩,⟨(R (R Z2264 u12 12) u36 36),Z7338,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z526 76),Z4611,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1600 u93 93),Z5790,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R (R Z7537 u31 31) u52 52),Z2423,Z2423⟩,Z3525⟩,⟨⟨(R u71 Z745 71),(R Z4983 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),Z6893,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7765 u28 28),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z3754⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4122 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1097,(R Z5232 u93 93),Z1097,Z1097⟩,⟨(R u121 Z2123 121),Z7199,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4392 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5548 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u100 Z2285 100),(R Z7365 u31 31),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3351⟩,⟨⟨(R u76 Z585 76),Z4665,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1642,Z5860,Z1642,Z1642⟩,⟨Z2461,(R Z7633 u28 28),Z2461,Z2461⟩,Z3593⟩,⟨⟨(R u76 Z796 76),(R Z5033 u14 14),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1867 100),(R Z6915 u52 52),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R u117 (R Z2767 u113 113) 117) u125 125),Z7814,(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z5045 u14 14),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1873 38),Z6925,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7824,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,Z5240,Z1102,Z1102⟩,⟨Z2136,Z7243,Z2136,Z2136⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z392 1),(R Z4410 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1322 90),(R Z5559 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2310,Z7382,Z2310,Z2310⟩,Z3359⟩,⟨⟨(R u76 Z590 76),Z4686,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1654 u94 94),Z6273,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2477 u64 64),(R Z7651 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z859 u113 113),(R (R Z5102 u84 84) u93 93),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u38 Z1949 38),Z6975,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z305 7),(R Z4199 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z7267,Z2196,Z2196⟩,Z3103⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4442,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1381,Z5617,Z1381,Z1381⟩,⟨(R Z2347 u125 125),(R Z7442 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3427⟩,⟨⟨(R Z646 u93 93),(R Z4922 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,(R Z6796 u28 28),Z1732,Z1732⟩,⟨Z2505,(R (R Z7703 u31 31) u52 52),Z2505,Z2505⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4055 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨(R u71 Z2013 71),Z7027,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2916⟩,⟨⟨(R u71 Z326 71),Z4243,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,Z5441,Z1187,Z1187⟩,⟨Z2236,Z7296,Z2236,Z2236⟩,(R u126 Z3207 126)⟩,⟨⟨Z493,Z4578,Z493,Z493⟩,⟨(R u90 Z1433 90),Z5758,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2404 63),Z7480,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R Z4964 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u115 (R u100 Z1794 100) 115),(R (R Z6854 u31 31) u52 52),(R u115 (R u100 Z1794 100) 115),(R u115 (R u100 Z1794 100) 115)⟩,⟨(R u115 Z2646 115),(R Z7744 u28 28),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4092 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5181 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2080 u102 102),Z7147,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z342 7),Z4359,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R Z5511 u93 93),Z1224,Z1224⟩,⟨(R u76 Z2272 76),Z7346,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3321⟩,⟨⟨(R u76 Z574 76),Z4625,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5804,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2438,(R Z7589 u28 28),Z2438,Z2438⟩,Z3534⟩,⟨⟨Z758,(R Z5013 u14 14),Z758,Z758⟩,⟨(R u100 Z1856 100),Z6898,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u115 Z2697 115),(R (R Z7780 u31 31) u52 52),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,(R Z5063 u84 84),Z808,Z808⟩,⟨(R Z1919 u102 102),(R Z6930 u52 52),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7834,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,Z5270,Z1109,Z1109⟩,⟨Z2159,(R Z7250 u28 28),Z2159,Z2159⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5566 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z7389,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3382⟩,⟨⟨(R u76 Z594 76),Z4723,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,(R Z6493 u28 28),Z1659,Z1659⟩,⟨Z2485,Z7669,Z2485,Z2485⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z880,(R (R Z5108 u84 84) u93 93),Z880,Z880⟩,⟨(R u7 Z1984 7),(R (R Z6992 u28 28) u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878⟩,⟨⟨(R u7 Z309 7),Z4215,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2216,Z7275,Z2216,Z2216⟩,Z3117⟩,⟨⟨Z473,Z4458,Z473,Z473⟩,⟨Z1387,Z5623,Z1387,Z1387⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7454 u31 31),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3443⟩,⟨⟨Z679,(R Z4929 u14 14),Z679,Z679⟩,⟨(R u100 Z1752 100),Z6814,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2560,Z7717,Z2560,Z2560⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4066 u14 14) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z943 u51 51),(R Z5158 u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2021 71),Z7042,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2922⟩,⟨⟨(R u71 Z330 71),(R Z4315 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,Z5474,Z1195,Z1195⟩,⟨Z2240,Z7306,Z2240,Z2240⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z514 u12 12),Z4590,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5766,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2409 63),(R Z7512 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R (R Z4971 u14 14) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u115 Z1808 115),Z6886,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2656 115),(R (R Z7752 u28 28) u52 52),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),Z5215,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),(R Z7179 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z362 71),(R Z4372 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5515 u93 93),Z1232,Z1232⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z7353 u28 28) u31 31),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3326⟩,⟨⟨(R u76 Z578 76),Z4643,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5821,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2450 u127 127),(R Z7593 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3550⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5019 u14 14),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1860 100),Z6906,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2704 100),(R Z7791 u31 31),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5067 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1935 38),Z6939,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u126 Z2809 126),Z7839,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z290,(R Z4168 u84 84),Z290,Z290⟩,⟨Z1118,Z5278,Z1118,Z1118⟩,⟨Z2180,(R Z7254 u28 28),Z2180,Z2180⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u65 Z428 65),Z4432,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5575 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2332,Z7396,Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z7692 u28 28),Z2489,Z2489⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z899 90),(R Z5117 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5424 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,Z7280,Z2224,Z2224⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z479 76),Z4464,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,Z5632,Z1392,Z1392⟩,⟨(R u126 Z2377 126),(R Z7458 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨Z689,(R Z4935 u14 14),Z689,Z689⟩,⟨(R Z1763 u102 102),(R (R Z6839 u28 28) u31 31),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2599,Z7729,Z2599,Z2599⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5165 u84 84),Z971,Z971⟩,⟨(R u38 Z2044 38),(R Z7086 u31 31),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2926⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨Z1201,Z5485,Z1201,Z1201⟩,⟨Z2245,(R Z7334 u31 31),Z2245,Z2245⟩,(R u126 Z3303 126)⟩,⟨⟨Z519,Z4598,Z519,Z519⟩,⟨(R u62 Z1515 62),Z5777,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2417 63),(R Z7523 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),(R (R Z4977 u14 14) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1848 100),Z6890,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7759 u28 28),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3750⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4114 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1082,(R Z5225 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z7193 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R Z4386 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5543 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),(R Z7359 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3337⟩,⟨⟨(R u76 Z582 76),Z4652,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1638,Z5840,Z1638,Z1638⟩,⟨Z2454,(R Z7601 u31 31),Z2454,Z2454⟩,Z3579⟩,⟨⟨Z788,(R Z5027 u14 14),Z788,Z788⟩,⟨(R u100 Z1864 100),Z6911,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u117 Z2755 117),Z7804,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1942 38),Z6945,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2833 63),(R Z7848 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4183 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1127 u94 94),Z5285,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u122 122),(R Z7262 u31 31),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z440,Z4436,Z440,Z440⟩,⟨Z1373,Z5610,Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R Z7421 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3415⟩,⟨⟨(R Z623 u14 14),(R (R Z4914 u14 14) u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),Z6773,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,(R Z7697 u31 31),Z2501,Z2501⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z5121 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R Z7006 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2911⟩,⟨⟨(R u71 Z321 71),Z4228,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,Z7287,Z2232,Z2232⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z483 90),Z4563,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1426 76),Z5650,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),Z7463,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3475⟩,⟨⟨(R Z702 u94 94),(R Z4958 u14 14),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1789 u36 36) u51 51),(R Z6845 u28 28),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z7737 u28 28) u31 31),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4086 u14 14),Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5172 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z2062 100),Z7124,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2930⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5492,Z1210,Z1210⟩,⟨(R (R Z2266 u12 12) u36 36),Z7339,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z529 76),Z4614,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5794,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2428,(R Z7568 u28 28),Z2428,Z2428⟩,Z3527⟩,⟨⟨(R u71 Z746 71),(R Z4984 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1852 100),Z6894,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R (R Z7766 u28 28) u52 52),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R (R Z4134 u84 84) u93 93),Z194,Z194⟩,⟨Z1098,(R Z5233 u93 93),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z7201,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z370 71),(R Z4394 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5549 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7371,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3352⟩,⟨⟨(R u76 Z586 76),Z4666,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1650,Z6145,Z1650,Z1650⟩,⟨Z2463,(R (R Z7643 u28 28) u31 31),Z2463,Z2463⟩,Z3594⟩,⟨⟨(R u76 Z797 76),(R Z5034 u14 14),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1868 100),Z6917,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u117 (R Z2770 u113 113) 117) u125 125),Z7818,(R (R u117 (R Z2770 u113 113) 117) u125 125),(R (R u117 (R Z2770 u113 113) 117) u125 125)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R Z5054 u14 14),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1897 u53 53),Z6926,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2787 62),(R Z7825 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨Z2151,Z7245,Z2151,Z2151⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z398 1),(R Z4411 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1328 90),(R Z5560 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2316 u61 61),Z7383,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3372⟩,⟨⟨(R u76 Z591 76),Z4687,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1655 u94 94),Z6281,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2480 u64 64),(R Z7654 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R (R Z5105 u84 84) u93 93),Z864,Z864⟩,⟨(R u38 Z1950 38),Z6976,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z306 7),(R Z4200 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5295,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z7268,Z2198,Z2198⟩,Z3104⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4443,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1384,Z5618,Z1384,Z1384⟩,⟨Z2348,Z7443,Z2348,Z2348⟩,Z3428⟩,⟨⟨Z647,(R (R Z4923 u14 14) u93 93),Z647,Z647⟩,⟨(R u100 Z1740 100),(R Z6797 u31 31),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2506,(R Z7704 u31 31),Z2506,Z2506⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u51 51),(R Z5151 u84 84),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2016 71),Z7028,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2917⟩,⟨⟨(R u71 Z327 71),Z4246,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,Z5466,Z1189,Z1189⟩,⟨Z2237,(R Z7298 u31 31),Z2237,Z2237⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z506,Z4582,Z506,Z506⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5759,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2406,Z7482,Z2406,Z2406⟩,Z3505⟩,⟨⟨(R u7 Z710 7),(R (R Z4966 u14 14) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1796 100),(R Z6855 u31 31),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u115 Z2647 115),(R Z7745 u28 28),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4095 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5190 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,Z7158,Z2083,Z2083⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z343 7),Z4362,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z5512 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2273 100),Z7348,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3322⟩,⟨⟨(R u76 Z575 76),Z4627,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨Z2440,(R Z7590 u28 28),Z2440,Z2440⟩,Z3545⟩,⟨⟨Z768,(R Z5014 u14 14),Z768,Z768⟩,⟨(R u100 Z1857 100),(R Z6899 u52 52),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u115 (R u100 Z2698 100) 115),(R Z7787 u31 31),(R u115 (R u100 Z2698 100) 115),(R u115 (R u100 Z2698 100) 115)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z5064 u84 84),Z811,Z811⟩,⟨(R u38 Z1925 38),Z6931,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7835 u52 52),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z247,(R Z4165 u84 84),Z247,Z247⟩,⟨Z1112,Z5271,Z1112,Z1112⟩,⟨Z2161,(R Z7251 u28 28),Z2161,Z2161⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5569 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),(R Z7390 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨(R u76 Z595 76),Z4724,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1663 1),(R Z6497 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2486,Z7678,Z2486,Z2486⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R (R Z5109 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1986 7),(R Z6995 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2882⟩,⟨⟨(R u7 Z314 7),Z4216,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5310,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z7276 u52 52),Z2220,Z2220⟩,(R Z3118 u122 122)⟩,⟨⟨(R u90 Z476 90),Z4459,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1388,Z5626,Z1388,Z1388⟩,⟨(R u62 Z2360 62),(R Z7455 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨Z680,(R Z4930 u14 14),Z680,Z680⟩,⟨(R u100 Z1753 100),(R Z6816 u52 52),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2581 u52 52),Z7723,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4067 u14 14) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u115 Z958 115),(R Z5159 u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u71 Z2022 71),Z7056,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2923⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5475,Z1197,Z1197⟩,⟨Z2241,(R Z7322 u28 28),Z2241,Z2241⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z515 u12 12),Z4591,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5768,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),(R Z7513 u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3515⟩,⟨⟨(R u7 Z723 7),(R (R Z4972 u14 14) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),Z6887,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u115 Z2657 115),(R Z7755 u28 28),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R Z4111 u14 14),Z141,Z141⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z7187,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),(R Z4382 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R Z5518 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2278 76),(R Z7356 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3328⟩,⟨⟨(R u76 Z579 76),Z4644,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5825,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2451 u127 127),(R Z7594 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3572⟩,⟨⟨(R Z782 u14 14),(R Z5021 u14 14),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1861 100),(R Z6907 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2706 100),(R (R Z7792 u31 31) u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z5070 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1937 38),Z6940,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z2813 126),(R Z7844 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z294,(R Z4178 u84 84),Z294,Z294⟩,⟨Z1121,Z5279,Z1121,Z1121⟩,⟨(R Z2183 u122 122),(R (R Z7255 u28 28) u52 52),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u65 Z430 65),Z4433,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5584 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z7413 u28 28),Z2334,Z2334⟩,Z3390⟩,⟨⟨Z599,(R (R Z4908 u14 14) u84 84),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6754 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R Z7693 u28 28),Z2495,Z2495⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u90 Z907 90),(R Z5118 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1993 7),(R Z7002 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u71 Z318 71),Z4224,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5425 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,(R Z7281 u52 52),Z2226,Z2226⟩,(R u62 Z3190 62)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4554,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1421 90),Z5635,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),(R (R Z7459 u31 31) u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩,⟨⟨Z693,(R (R Z4952 u14 14) u93 93),Z693,Z693⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,⟨Z2602,(R (R Z7733 u28 28) u31 31),Z2602,Z2602⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4082 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5166 u84 84),Z973,Z973⟩,⟨(R u38 Z2046 38),(R Z7097 u28 28),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2927⟩,⟨⟨(R u7 Z335 7),Z4335,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5486,Z1203,Z1203⟩,⟨Z2248,Z7335,Z2248,Z2248⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z523 76),Z4599,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1584,Z5786,Z1584,Z1584⟩,⟨(R u63 Z2418 63),(R Z7528 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3522⟩,⟨⟨(R u71 Z740 71),(R Z4981 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1849 100),(R Z6891 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R (R Z7761 u28 28) u52 52),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4115 u14 14),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1084,(R Z5228 u93 93),Z1084,Z1084⟩,⟨(R u121 Z2119 121),Z7197,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z367 71),(R Z4387 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5544 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z7360 u28 28) u52 52),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3339⟩,⟨⟨(R u76 Z583 76),Z4662,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1640,Z5841,Z1640,Z1640⟩,⟨Z2458,(R Z7602 u31 31),Z2458,Z2458⟩,Z3589⟩,⟨⟨(R u76 Z790 76),(R Z5029 u14 14),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1865 100),Z6912,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u117 Z2761 117),Z7808,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5096 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1943 38),(R Z6961 u28 28),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z2834 63)⟩,⟨⟨(R Z298 u102 102),(R Z4184 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1128 u94 94),Z5286,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u122 122),(R (R Z7263 u31 31) u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4438,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1375,Z5611,Z1375,Z1375⟩,⟨(R Z2344 u125 125),(R Z7434 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3422⟩,⟨⟨Z629,(R (R Z4915 u14 14) u84 84),Z629,Z629⟩,⟨(R Z1706 u113 113),(R Z6783 u28 28),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2502,(R Z7698 u31 31),Z2502,Z2502⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5124 u84 84),Z917,Z917⟩,⟨(R u71 Z2007 71),Z7017,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2912⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5435,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R Z7288 u52 52),Z2233,Z2233⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z484,Z4566,Z484,Z484⟩,⟨Z1427,Z5753,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z7467,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3489⟩,⟨⟨(R Z703 u94 94),(R Z4959 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1790 u36 36) u51 51),(R (R Z6846 u28 28) u52 52),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7738 u28 28) u31 31),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5175 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u100 Z2073 100),(R (R Z7128 u28 28) u31 31),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z339 7),Z4343,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z5496,Z1212,Z1212⟩,⟨(R (R Z2267 u12 12) u36 36),Z7340,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3318⟩,⟨⟨Z535,Z4615,Z535,Z535⟩,⟨(R (R Z1602 u93 93) u127 127),Z5796,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2431,(R Z7578 u28 28),Z2431,Z2431⟩,Z3528⟩,⟨⟨(R u71 Z748 71),(R Z4985 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1853 100),Z6895,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u115 Z2693 115),(R Z7772 u31 31),(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4135 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1099,Z5237,Z1099,Z1099⟩,⟨(R u121 Z2126 121),(R Z7217 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z386,(R Z4396 u93 93),Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5552 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z7372,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3353⟩,⟨⟨(R u76 Z587 76),Z4667,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1651,Z6209,Z1651,Z1651⟩,⟨Z2469,(R Z7645 u28 28),Z2469,Z2469⟩,Z3595⟩,⟨⟨Z798,(R Z5036 u14 14),Z798,Z798⟩,⟨(R u100 Z1869 100),Z6920,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7820,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29668 ok29668)
