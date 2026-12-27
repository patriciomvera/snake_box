import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s40520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618414134) (lf 7305703374689027883040) (lf 90117)) (node (lf 1026915284114751620) (lf 105565330604086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 1103489671180615706) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 15704342539) (lf 7010555472807673069606) (lf 1400971)) (node (lf 846771849111306380) (lf 1053967664244621370) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 8560036924712169029644) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 1116978477548617756) (lf 8560172052492199690288) (lf 117108525670533)) (node (lf 101717107859607) (lf 1117019159478976598) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 1103509466550960216) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8781442893991406600212) (lf 3277119) (lf 3277119))) (node (node (lf 103914654638235) (lf 8486529189186280128556) (lf 8560262138778398425162) (lf 103914654638235)) (node (lf 869299194036617376) (lf 1130494775330652172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355929156955920744490) (lf 6493974564656153624584) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 7305793441184017317910) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138823) (lf 1138746) (lf 101166211170342) (lf 1138823)) (node (lf 1035927981061849222) (lf 8634031089679745056822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810629) (lf 1130511269347491872) (lf 1810629) (lf 1810629)) (node (lf 1693419988130267224) (lf 5682263784414951669772) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 647185) (lf 774704902646890524) (lf 8191210143922015158310) (lf 647185)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189211) (lf 1130512369932877872) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162395) (lf 8560172032700990390284) (lf 3162395) (lf 3162395))) (node (node (lf 14563942551) (lf 11543150636) (lf 909831590682116158) (lf 14563942551)) (node (lf 136352328261814) (lf 137999850315814) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 7231754255613330292744) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408201) (lf 8781559987581718446100) (lf 3408201) (lf 3408201))) (node (node (lf 2214846491) (lf 105557948629044) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1130531059214909452) (lf 14161633475) (lf 14161633475)) (node (lf 7449960527) (lf 909817293809729544) (lf 7449960527) (lf 7449960527)) (node (lf 3391869) (lf 765702106941571098) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630683653) (lf 1138760) (lf 909823892758544432) (lf 4630683653)) (node (lf 32438747488291) (lf 105557948629050) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107619411) (lf 134702926430270) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 7231799293808627335180) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 8043600157037493141532) (lf 8191327237512327004198) (lf 3288473609)) (node (lf 11879702701) (lf 704584) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 138004280049768) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 7231817312605183361044) (lf 3522857) (lf 3522857))) (node (node (lf 972878685320429716) (lf 981879282807029804) (lf 999910180299456586) (lf 972878685320429716)) (node (lf 4362592315) (lf 1103473177297993736) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 7969660047360073564168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 7453205264187376533526) (lf 3277145) (lf 3277145))) (node (node (lf 14966579355) (lf 1117009263874179124) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1103500665894404116) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 7010528434717234380808) (lf 974899) (lf 974899)) (node (lf 819740903416971292) (lf 7453277323980437848090) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1122439) (lf 136348502523990) (lf 909835987386449990) (lf 1122439)) (node (lf 1351139265060642858) (lf 1053958868151468090) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 119311307530389) (lf 1130500274633703462) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 747687707492532236) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 8486367050803601473564) (lf 8191327239711350259754) (lf 12013756563)) (node (lf 1387172460461703188) (lf 1117009263874195540) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967062686) (lf 1130531062973005892) (lf 14967062686) (lf 14967062686)) (node (lf 3424565) (lf 6494001592850987663380) (lf 3424565) (lf 3424565))) (node (node (lf 711654513434574986) (lf 1035922479140896812) (lf 8191327250706466537534) (lf 711654513434574986)) (node (lf 175926223028272) (lf 1130522262853320712) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032805) (lf 8191029983444245594120) (lf 8121032805) (lf 8121032805)) (node (lf 3359079) (lf 7453250300183650320406) (lf 3359079) (lf 3359079))) (node (node (lf 3422904355) (lf 1117019159478976564) (lf 3422904355) (lf 3422904355)) (node (lf 126457193447558) (lf 1130512368188047382) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056371) (lf 909828288926007304) (lf 2056371) (lf 2056371)) (node (lf 11543863340) (lf 792723705108496416) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548871) (lf 12214919222) (lf 891813892027105312) (lf 548871)) (node (lf 1368103) (lf 9150449851752004452406) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1130522264061280282) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 8191246156226359771144) (lf 7986798679) (lf 7986798679))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 7969786164642314584102) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 954868679756546112) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1130511270018580522) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 7010555458514021908492) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 125354795368476) (lf 8191246178216592326704) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930430971973) (lf 1103512766159634536) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 999900282278887444) (lf 3408193) (lf 3408193))) (node (node (lf 88521223348365) (lf 100059450884148) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 138001058463756) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498763978) (lf 7305631303900850290696) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539315) (lf 8191246163922941165590) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1204363) (lf 128652189450298) (lf 972868789983707174) (lf 1204363)) (node (lf 7046832167) (lf 1053942375477067830) (lf 7046832167) (lf 7046832167)) (node (lf 120959836651660) (lf 1130525562998865952) (lf 120959836651660) (lf 120959836651660)) (node (lf 136904835801273) (lf 6272559594774731063308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647215) (lf 8633850931400998748188) (lf 7453367402570055188518) (lf 647215)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 8560199054298754662412) (lf 3293467) (lf 3293467))) (node (node (lf 10805747849) (lf 819749694074175532) (lf 1071961177267748926) (lf 10805747849)) (node (lf 32439015923739) (lf 138004682154094) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029942616103) (lf 8190984947447971807240) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 8781695095570539806740) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 1053947873035026484) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 1103466581033435156) (lf 55530236715075) (lf 55530236715075)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 909817295017689114) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 116557292945492) (lf 107764488896580) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 12885426234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 134703463301190) (lf 14698569923) (lf 14698569923)) (node (lf 7986733119) (lf 828747003226963980) (lf 7986733119) (lf 7986733119))) (node (node (lf 1812111379) (lf 8633895967397272535068) (lf 7453277332776530870314) (lf 1812111379)) (node (lf 1466419) (lf 15301640264) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 1130512370872401982) (lf 1810651) (lf 1810651)) (node (lf 3260715) (lf 6493974571253223391252) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1116987273641410604) (lf 1071975470918910040) (lf 1269787)) (node (lf 4228341815) (lf 134702523547656) (lf 4228341815) (lf 4228341815)) (node (lf 8781695141208057757862) (lf 5682272789415183171592) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 101166076837910) (lf 3440987) (lf 3440987))) (node (node (lf 8191210140627843104918) (lf 136347495612468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 1130488178931875862) (lf 47833655337027) (lf 47833655337027)) (node (lf 13651122103079349665842) (lf 8191120055436793167880) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85770967367708) (lf 999900282681540634) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1122313) (lf 1026940570868416602) (lf 1071965573972082758) (lf 1122313)) (node (lf 103915728511147) (lf 125351037157434) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406084) (lf 1103489671985922086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 855774098549620748) (lf 3514795) (lf 3514795))) (node (node (lf 29139004465171) (lf 981870486714122268) (lf 882806693846089776) (lf 29139004465171)) (node (lf 30239992635415) (lf 126458065109076) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 1103500669249847366) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7453232284685629177876) (lf 3359031) (lf 3359031))) (node (node (lf 981871590588432522) (lf 9150539918246993887276) (lf 8781695118660283990078) (lf 981871590588432522)) (node (lf 106115691421873) (lf 1130531058946473992) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 738675010411118600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539303) (lf 7969786155846221561878) (lf 3539303) (lf 3539303))) (node (node (lf 12013838499) (lf 954863182198292534) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1130525562327777302) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056518695862450) (lf 1071957875511640072) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116987274648551468) (lf 909817295420342304) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548883) (lf 1053942377691824182) (lf 8560172043696106668064) (lf 548883)) (node (lf 6912598055) (lf 12214403126) (lf 6912598055) (lf 6912598055)) (node (lf 14698504387) (lf 134701181567008) (lf 14698504387) (lf 14698504387)) (node (lf 16712130743) (lf 8560199052099731406856) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652997285959254020) (lf 1117018061242564708) (lf 909828290939273254) (lf 9887652997285959254020)) (node (lf 4228243499) (lf 1053947873035092032) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 8560081960708442816524) (lf 3195157) (lf 3195157))) (node (node (lf 12282224791) (lf 8486529180390187106332) (lf 8560199074089963962416) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13134604257418382426180) (lf 5682227753418909384712) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178821) (lf 7305793440084505690132) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 12214255668) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 1130511268005314572) (lf 6644359235) (lf 6644359235)) (node (lf 9224444022773874507946) (lf 8560009900915381501960) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3424633) (lf 6125039693076896153626) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 981890281211904064) (lf 855777398695116842) (lf 1597587)) (node (lf 162734700625958) (lf 9150566945342316298294) (lf 162734700625958) (lf 162734700625958)) (node (lf 6375989319) (lf 134701315817510) (lf 6375989319) (lf 6375989319)) (node (lf 1121530463204868280) (lf 7231790286609372577804) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302663) (lf 10469408796) (lf 7453376409769309945894) (lf 1302663)) (node (lf 1450033) (lf 8634112159970596012096) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 5682272796012252938260) (lf 3211553) (lf 3211553))) (node (node (lf 14563844233) (lf 8043600165833586163756) (lf 999906881764573252) (lf 14563844233)) (node (lf 1414162721943142426) (lf 1130484879457419272) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563847118798918) (lf 5682263782215928414216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 828747003898052630) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 119852807815220) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 1130494775867523092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407344877742) (lf 7305658325498614562824) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408255) (lf 7010510430214329516058) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 122058140057694) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1116998268757737530) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076821) (lf 134704671260760) (lf 51133264076821) (lf 51133264076821)) (node (lf 210014640521278) (lf 7453178237092054122508) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5570256915) (lf 10469457948) (lf 1044936280029069354) (lf 5570256915)) (node (lf 3557187603) (lf 1035953265466703944) (lf 3557187603) (lf 3557187603)) (node (lf 1810589) (lf 1130531062570352702) (lf 1810589) (lf 1810589)) (node (lf 3440941) (lf 7305631310497920057364) (lf 3440941) (lf 3440941))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 7305793463174249873470) (lf 50031738740763)) (node (lf 864796144030826654) (lf 1130511267736879112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 6272568599774962565128) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 1297071879269629968) (lf 1053962166686400564) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56630151012419) (lf 1130496975025029142) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007251) (lf 7305703361494888349704) (lf 2007251) (lf 2007251)) (node (lf 1026906486007955484) (lf 7305793443383040573466) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 9195012228) (lf 1117012562409111559) (lf 1044953871812460632) (lf 9195012228)) (node (lf 103915460059277) (lf 1026940568519524410) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834291348) (lf 909818392046288934) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 1044925282899525644) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 954848888681562140) (lf 1044936280431722544) (lf 10182981046450943836164)) (node (lf 11437260579116744491030) (lf 9150621005030519259220) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6913024035) (lf 1103512763877933126) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 6494019607249497178132) (lf 3522871) (lf 3522871))) (node (node (lf 51129505521691) (lf 119858310889516) (lf 8191327254005001420868) (lf 51129505521691)) (node (lf 106115691323553) (lf 1130484879725854732) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 7231817306008113594376) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 999900282413105174) (lf 3457387) (lf 3457387))) (node (node (lf 15235080355) (lf 1026920777309962294) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1103469879971020826) (lf 57729259986953) (lf 57729259986953)) (node (lf 958517) (lf 7969849198544423469064) (lf 958517) (lf 958517)) (node (lf 425991) (lf 6494001599448057430048) (lf 425991) (lf 425991))))) (node (node (node (node (lf 1138821) (lf 119856096297018) (lf 8191327234213792120864) (lf 1138821)) (node (lf 100617059360931) (lf 954863182332723254) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663173) (lf 1130500274231050272) (lf 1663173) (lf 1663173)) (node (lf 66528440295513) (lf 8781623031379431981064) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11611119757) (lf 1117021359777448042) (lf 1071957877524906022) (lf 11611119757)) (node (lf 7449600047) (lf 9150539929242110165056) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 138001058758704) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 1044936278015803404) (lf 3227927) (lf 3227927))) (node (node (lf 12416376981) (lf 94561892728876) (lf 8781623053369664536624) (lf 12416376981)) (node (lf 12953526455) (lf 136354877866086) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 6272523563778688778248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7969885233938512265236) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939724) (lf 4832313396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 1103500665357533196) (lf 15235326147) (lf 15235326147)) (node (lf 1639370194860933164) (lf 792723703497883656) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3539321) (lf 7305631313796454940698) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 1035933476740448320) (lf 101166882258992) (lf 1409359877)) (node (lf 32438747504683) (lf 136351656640566) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 134701986906160) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790492) (lf 8191020978444014092300) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1140957193) (lf 819740897981153308) (lf 7969903258232626429990) (lf 1140957193)) (node (lf 35737416605713) (lf 1026937269984591944) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029609626) (lf 138002266783818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711))) (node (node (lf 14564139169) (lf 9150404810258172526636) (lf 972886383511928902) (lf 14564139169)) (node (lf 105565801250972) (lf 1103469878763061256) (lf 105565801250972) (lf 105565801250972)) (node (lf 128108608643239) (lf 828743704423596040) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 7453178242589612261398) (lf 3359063) (lf 3359063))) (node (node (lf 12819112095) (lf 128649974579252) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1130507970007253012) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908913) (lf 8560036922513145774088) (lf 1908913) (lf 1908913)) (node (lf 85770966892555) (lf 8191102050933888303130) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 73735) (lf 704523) (lf 909831589339938878) (lf 73735)) (node (lf 1417261) (lf 126450682888250) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 138004279885928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 7231844329804901122060) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 864776896133988380) (lf 8560172049193664806954) (lf 14161191059)) (node (lf 12282388643) (lf 14227783764) (lf 12282388643) (lf 12282388643)) (node (lf 6376087631) (lf 1103492972534120516) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 101166076821524) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 8191246185913173721150) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1103492968507588616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500755017) (lf 7231799291609604079624) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 7453232285785140805654) (lf 3424613) (lf 3424613))) (node (node (lf 12953329821) (lf 15704342580) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 1130507970141470742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 8781442887394336833544) (lf 2023635) (lf 2023635)) (node (lf 1116978478555529244) (lf 8560199061995336056858) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 352267) (lf 15301640203) (lf 7453250308979743342630) (lf 352267)) (node (lf 103915460010125) (lf 15301640250) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1130525563401519142) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7231871351402665394188) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 981870486714236956) (lf 8560145030894435418160) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 15301640278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789603) (lf 1130531063375659082) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 7231916391796985692180) (lf 3473723) (lf 3473723))) (node (node (lf 51129505521677) (lf 125355869110316) (lf 8781560015069509140550) (lf 51129505521677)) (node (lf 106115288670369) (lf 1103469879031496716) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 8191047997842755108872) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309935) (lf 7453340372176197894166) (lf 3309935) (lf 3309935))) (node (node (lf 125905692565667) (lf 864791188845625398) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 1130496975293464602) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543)) (node (lf 126452897726516) (lf 7453232291282698944544) (lf 126452897726516) (lf 126452897726516)))))) (node (node (node (node (node (lf 155653) (lf 954863185621057590) (lf 7453277327278972731424) (lf 155653)) (node (lf 125355399856260) (lf 8412580088802280210486) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1130511268944838682) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 8781532959386884407304) (lf 974951) (lf 974951))) (node (node (lf 1663115) (lf 15704612970) (lf 7231916401692590342182) (lf 1663115)) (node (lf 846773498580074636) (lf 1053968763756265530) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426780905495) (lf 1130500274902138922) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 8781397853597086302220) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 8781532981377116962864) (lf 954848892909928580)) (node (lf 135802102669479) (lf 125358956118106) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442787) (lf 1130534362850115672) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 882806691967041556) (lf 3309887) (lf 3309887))) (node (node (lf 86322065875085) (lf 8634112148975479734316) (lf 8560289168072744091736) (lf 86322065875085)) (node (lf 869298094524989600) (lf 1130496974353940492) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13355938164155175485482) (lf 828750301493461000) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 7453367393773962166294) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204359) (lf 125353654517818) (lf 855775199671861286) (lf 1204359)) (node (lf 1035927981531652230) (lf 981884780365398070) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613965) (lf 1130512368859136032) (lf 1613965) (lf 1613965)) (node (lf 136905775456473) (lf 5903624713299868942348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 253963) (lf 7822194192156302082076) (lf 8560145025396877279270) (lf 253963)) (node (lf 11745452199) (lf 9150566950839874437184) (lf 11745452199) (lf 11745452199)) (node (lf 51133398212635) (lf 1103492971191943216) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 7453376395475658784780) (lf 3195163) (lf 3195163))) (node (node (lf 12416376969) (lf 1035922479140732972) (lf 972881985465417790) (lf 12416376969)) (node (lf 34638576115755) (lf 138000118751274) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099005867796758692) (lf 7305541231908302716936) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457353) (lf 8560262109091584475156) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 981890277923356724) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1103512759985618956) (lf 15235375299) (lf 15235375299)) (node (lf 7449960495) (lf 972867688593031176) (lf 7449960495) (lf 7449960495)) (node (lf 3416479) (lf 792723704705843226) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 126452897726536) (lf 972874287541846064) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 954868679756480570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 138001461313598) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 7453160222693544607756) (lf 1810621) (lf 1810621))) (node (node (lf 3288604689) (lf 100066027552796) (lf 8560262118987189125158) (lf 3288604689)) (node (lf 12953460911) (lf 14630469704) (lf 12953460911) (lf 12953460911)) (node (lf 6241869853) (lf 138004682702958) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411))) (node (node (lf 972878684649324680) (lf 11543199788) (lf 1044946176573243466) (lf 972878684649324680)) (node (lf 35738356211759) (lf 1130494775062216712) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143297191) (lf 8191020976244990836744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 747687708163620886) (lf 3342681) (lf 3342681))) (node (node (lf 12819095703) (lf 704564) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1130525562193559572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 7305676339897124077576) (lf 811091) (lf 811091)) (node (lf 85771235573788) (lf 882806692369694746) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1237127) (lf 14630838362) (lf 972886382169751622) (lf 1237127)) (node (lf 1351139264859291660) (lf 1117009263874179130) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 117112149942421) (lf 134702523793446) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 765702106002046988) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 8633941003393546321948) (lf 8560262121186212380714) (lf 14161240211)) (node (lf 169332575739924) (lf 119860995244116) (lf 169332575739924) (lf 169332575739924)) (node (lf 1826974) (lf 1103512763743715396) (lf 1826974) (lf 1826974)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717))) (node (node (lf 8043492070650799079562) (lf 1116987273641525292) (lf 8560262132181328658494) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 1103503963624030216) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258185) (lf 8559964864919107715080) (lf 7047258185) (lf 7047258185)) (node (lf 3408231) (lf 7231916392896497319958) (lf 3408231) (lf 3408231))) (node (node (lf 6644129827) (lf 1117021358502264884) (lf 6644129827) (lf 6644129827)) (node (lf 15436669062) (lf 1130514567211335702) (lf 15436669062) (lf 15436669062)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795)) (node (lf 1035922481624170540) (lf 101166076919840) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 155659) (lf 12214951990) (lf 909828290536620064) (lf 155659)) (node (lf 3154436131) (lf 954863182198407222) (lf 3154436131) (lf 3154436131)) (node (lf 12175328513094792527882) (lf 1130525562596212762) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 8560181037701221892104) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887580933094851559428) (lf 16644137080) (lf 855785095410728998) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 981890277923422272) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1130512369530224682) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 7231916387398939181068) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044239291965446) (lf 126454307012636) (lf 8560181059691454447664) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 9150612001129799385178) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678076773038304280644) (lf 1130534363923857512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 1044936278552674324) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638221) (lf 100060390408244) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644342851) (lf 1103486371706159116) (lf 6644342851) (lf 6644342851)) (node (lf 1126030764498763946) (lf 7453205256490795139080) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3252619) (lf 8560181045397803286550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 136348770959418) (lf 1044926384021766182) (lf 1335435)) (node (lf 7046750217) (lf 1116992771199778870) (lf 7046750217) (lf 7046750217)) (node (lf 5302214727) (lf 1103509462792863776) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933528) (lf 6493920523659648335884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 81605370723245044590002182) (lf 9150359765465805717532) (lf 7969876236634862157862) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287955625001034) (lf 1130531061630828592) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))) (node (node (lf 12416458901) (lf 7084369473998944649260) (lf 891820490707484740) (lf 12416458901)) (node (lf 1414164371814629418) (lf 1103458883646619656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273252903) (lf 8559919828922833928200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 5903651740395191353366) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 1116998268757737524) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1130488178797658132) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943847) (lf 828753600028393480) (lf 16040943847) (lf 16040943847)) (node (lf 3539325) (lf 1044925283839049754) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 108864000524358) (lf 10000375941)) (node (lf 129204361732267) (lf 1026926274868150330) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 138001998184518) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 7010456379322219577356) (lf 7449862207) (lf 7449862207))) (node (node (lf 1812127763) (lf 864776894657544220) (lf 855785095679164458) (lf 1812127763)) (node (lf 3691421747) (lf 15435874376) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 1130514569895690302) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 828750302298767380) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 864785691287486508) (lf 1044957171689521246) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 138001058430984) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076843046387410583718) (lf 5903633718300100444168) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 891802896239738902) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 14630469684) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 1130491477466808342) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023669) (lf 828759097586614280) (lf 2023669) (lf 2023669)) (node (lf 981870490002604060) (lf 1071957876719599642) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 4899020805) (lf 1035947770123173978) (lf 972888581193007178) (lf 4899020805)) (node (lf 97318390292621) (lf 128649974693946) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 1130511269750145062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 891802895568650252) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465157) (lf 10469572636) (lf 891813893100847152) (lf 29139004465157)) (node (lf 34638307581975) (lf 128657088397396) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 1130525565549002822) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7969741118750436147220) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 11543429164) (lf 7969885260326791331908) (lf 1286173)) (node (lf 106115691421857) (lf 1103512759717183496) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016103) (lf 6125012661583527231496) (lf 16712016103) (lf 16712016103)) (node (lf 3359083) (lf 8560081966206000955414) (lf 3359083) (lf 3359083))) (node (node (lf 15235063971) (lf 100061329965110) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1103509462121775126) (lf 40136939708425) (lf 40136939708425)) (node (lf 991349) (lf 7231979435594699227144) (lf 991349) (lf 991349)) (node (lf 1116987274916986924) (lf 972867690203643936) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548899) (lf 1116992772475125814) (lf 8191246169420499304480) (lf 548899)) (node (lf 6912663591) (lf 1026920777310076982) (lf 6912663591) (lf 6912663591)) (node (lf 15772246211) (lf 137999716450336) (lf 15772246211) (lf 15772246211)) (node (lf 16577781943) (lf 8781559980984648679432) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 1053968765970890854) (lf 972878685722574886) (lf 95118293049477)) (node (lf 7449468971) (lf 116561118134336) (lf 7449468971) (lf 7449468971)) (node (lf 1549287205854937160) (lf 1103509463463952426) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227925) (lf 882806691430170636) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 8634103132980131954716) (lf 8781560002974881234992) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134604257418583777348) (lf 5903588682303826657288) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3195205) (lf 7969876226739257507860) (lf 3195205) (lf 3195205))) (node (node (lf 6936696433977169445004) (lf 1026920777309929524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 1103490769752735756) (lf 13356277955) (lf 13356277955)) (node (lf 7315742821) (lf 8781370829800298774536) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 12886007872) (lf 891806195714146346) (lf 1597603)) (node (lf 162734700544008) (lf 125356540198966) (lf 162734700544008) (lf 162734700544008)) (node (lf 7449731143) (lf 137999850700838) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 7305577262904345001996) (lf 2056427) (lf 2056427))) (node (node (lf 1433735) (lf 1026906483658752028) (lf 7969885243834116915238) (lf 1433735)) (node (lf 4362477615) (lf 9150639008433912496192) (lf 4362477615) (lf 4362477615)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 6124994653782087483412) (lf 3244321) (lf 3244321))) (node (node (lf 14564139157) (lf 100067101294636) (lf 1044942878038360132) (lf 14564139157)) (node (lf 12953559213) (lf 1103464381204840456) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118798886) (lf 5903624711100845686792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 7010456384819777716246) (lf 3473749) (lf 3473749))) (node (node (lf 6375858207) (lf 589876) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 1130496974890811412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958121) (lf 7453232278088559411208) (lf 1958121) (lf 1958121)) (node (lf 3441023) (lf 7231871359099246788634) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 119855827861590) (lf 127555698196584) (lf 13221666949)) (node (lf 1053937981860438154) (lf 116553870278714) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972254741) (lf 134705073913950) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 7969687071156861091852) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1053928081825677340) (lf 1071957877793341482) (lf 10134659219)) (node (lf 3959873587) (lf 1117018059967332424) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7453205263087864905748) (lf 3457325) (lf 3457325))) (node (node (lf 50031738707987) (lf 8412580083304722071596) (lf 7969876249829001691198) (lf 50031738707987)) (node (lf 105565935550638) (lf 1103490769484300296) (lf 105565935550638) (lf 105565935550638)) (node (lf 66527500755045) (lf 6493929528659879837704) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 7010510428015306260502) (lf 3514795) (lf 3514795))) (node (node (lf 10805829789) (lf 1117012562409111604) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 1130500273559961622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 7453277314084833198088) (lf 2007219) (lf 2007219)) (node (lf 1035913685262712860) (lf 7969876230037792391194) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1138699) (lf 1117012563415990362) (lf 1071975469576732760) (lf 1138699)) (node (lf 103915728511141) (lf 1035947767908483130) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106587159) (lf 1103492970520854566) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 6494001588452941152268) (lf 3227913) (lf 3227913))) (node (node (lf 10182981059645083369476) (lf 8043735265026314502172) (lf 1071957878195994672) (lf 10182981059645083369476)) (node (lf 11437512784544503578662) (lf 9150639019429028773972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 1130534361642156102) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7453250299084138692628) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 8486484153190006341676) (lf 8560262135479863541828) (lf 15944730714125)) (node (lf 106115557171377) (lf 1130485979237498892) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084387) (lf 7305604282303086018568) (lf 61030211084387) (lf 61030211084387)) (node (lf 3195245) (lf 1044936278686892054) (lf 3195245) (lf 3195245))) (node (node (lf 12013887651) (lf 1035927976698921014) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 1130491477735243802) (lf 57730333745221) (lf 57730333745221)) (node (lf 2040053) (lf 8191210127429340741640) (lf 2040053) (lf 2040053)) (node (lf 1105972) (lf 828753601639006240) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1204357) (lf 475143) (lf 8781623044573571514400) (lf 1204357)) (node (lf 127005875298467) (lf 8043735279319965663286) (lf 127005875298467) (lf 127005875298467)) (node (lf 1810635) (lf 134702523744288) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 8781650052977196253192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 774704907278172292) (lf 774704901304713244) (lf 7305766428382346068006) (lf 774704907278172292)) (node (lf 11879702699) (lf 12885606464) (lf 11879702699) (lf 11879702699)) (node (lf 16644776148) (lf 1130507971886301232) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 14563860629) (lf 94562832252972) (lf 8781650074967428808752) (lf 14563860629)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474179749) (lf 6493884492663606050824) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 8191246162823429537812) (lf 3260743) (lf 3260743))) (node (node (lf 8117414155484147122316) (lf 116553870164020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 1103503963892465676) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 101166076723208) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 7453205266386399789082) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 1116998270033264704) (lf 855780697230000176) (lf 4630585349)) (node (lf 58827026571307) (lf 8486529194683838267446) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 138000521789488) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 8559955859918876213260) (lf 2056413) (lf 2056413))) (node (node (lf 2214731789) (lf 7084369465202851627036) (lf 8191264187117543702566) (lf 2214731789)) (node (lf 4362477585) (lf 1035944469373550664) (lf 4362477585) (lf 4362477585)) (node (lf 9224362949183415074970) (lf 134704671424600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 6493947549655459119124) (lf 3309863) (lf 3309863))) (node (node (lf 14564139145) (lf 864785690750566444) (lf 999907981276201030) (lf 14564139145)) (node (lf 1564735) (lf 1130491476527284232) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7231790284410349322248) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424599) (lf 8191048005539336503318) (lf 3424599) (lf 3424599))) (node (node (lf 14966595743) (lf 136347495497780) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 1103489670777962516) (lf 15369674949) (lf 15369674949)) (node (lf 15973810352) (lf 8781397851398063046664) (lf 15973810352) (lf 15973810352)) (node (lf 9060401163) (lf 828755800259641370) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 1138774) (lf 1044939578161299518) (lf 188423)) (node (lf 26941055131661) (lf 128649974579258) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 134706147655790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 7969885246033140170794) (lf 10403111059)) (node (lf 12282388627) (lf 1026937269984608340) (lf 12282388627) (lf 12282388627)) (node (lf 12913148743045081579550) (lf 1103500669115629636) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 909817294615035924) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 954857684640268332) (lf 8560181067388035842110) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 1130514566271811592) (lf 105015575691422) (lf 105015575691422)) (node (lf 8121032807) (lf 7305586267904576503816) (lf 8121032807) (lf 8121032807)) (node (lf 3457381) (lf 7969741119849947774998) (lf 3457381) (lf 3457381))) (node (node (lf 105563922088092) (lf 16643981364) (lf 105563922088092) (lf 105563922088092)) (node (lf 98531217821735768159698950) (lf 1103489670912180246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603)) (node (lf 1116978478823964700) (lf 8781559990880253329434) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 614411) (lf 15301959780) (lf 8191120071929467584550) (lf 614411)) (node (lf 846773498580123812) (lf 15435874362) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470535) (lf 1103509463195516966) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149))) (node (node (lf 10537312389) (lf 10469687324) (lf 7305793455477668479024) (lf 10537312389)) (node (lf 101717107957927) (lf 15435874390) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772475619) (lf 1130534361910591562) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 7305703368091958116372) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875768844) (lf 126455380754476) (lf 8191327255104513048646) (lf 10478164982626875768844)) (node (lf 869299194305118384) (lf 1130491476795719692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076604459) (lf 738678308946051080) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 7969849206241004863510) (lf 3342703) (lf 3342703))) (node (node (lf 125905692565637) (lf 7822284278442500816950) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534404) (lf 1130500273828397082) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 991351) (lf 7453367386077380771848) (lf 991351) (lf 991351)) (node (lf 126453166161972) (lf 8560036935707285307424) (lf 126453166161972) (lf 126453166161972)))))) (node (node (node (node (node (lf 286725) (lf 100064618528822) (lf 8560081971703559094304) (lf 286725)) (node (lf 1026915284114751620) (lf 8486367065097252634678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1130512368456482842) (lf 58829979639883) (lf 58829979639883)) (node (lf 974935) (lf 7453376393276635529224) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 16643981319) (lf 7305703377987562766374) (lf 1155085)) (node (lf 1433647) (lf 1117019159478976570) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 138001058709546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 8634058096983858167836) (lf 7453376415266868084784) (lf 1237015)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (node (lf 8634112179769926238370) (lf 1130531064717836382) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 891813891221798932) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 9150620983040286703660) (lf 8781695132953935151192) (lf 103914386186389)) (node (lf 1597507) (lf 1130500272888872972) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 7010483398720960593928) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473779) (lf 7969876227838769135638) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335431) (lf 126453166161978) (lf 891803996690890790) (lf 1335431)) (node (lf 8486322024707295297670) (lf 12214517814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810573) (lf 1130514567882424352) (lf 1810573) (lf 1810573)) (node (lf 136905775456441) (lf 738671712144621580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647179) (lf 94568469331996) (lf 8781505954281794551846) (lf 647179)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905947) (lf 1130514568956166192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8560181039900245147660) (lf 3244315) (lf 3244315))) (node (node (lf 14563860617) (lf 1053936877918650412) (lf 999903583229689918) (lf 14563860617)) (node (lf 34638576115739) (lf 138000521404464) (lf 34638576115739) (lf 34638576115739)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 8781623037976501747732) (lf 3490121) (lf 3490121))) (node (node (lf 4228128799) (lf 12885426228) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 7449927759) (lf 1044925282631090184) (lf 7449927759) (lf 7449927759)) (node (lf 3441021) (lf 101166076870682) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 136348502523976) (lf 1044931881579905072) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 105558888153146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 134703329083460) (lf 14295916739) (lf 14295916739)) (node (lf 137455329837244) (lf 738675010679554060) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 8781623047872106397734) (lf 1204243)) (node (lf 12953460909) (lf 1053962166686400584) (lf 12953460909) (lf 12953460909)) (node (lf 6241820701) (lf 1103489673596534846) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 7453178241490100633620) (lf 3195179) (lf 3195179))) (node (node (lf 972878685320429704) (lf 1035922479140782124) (lf 999917876880851032) (lf 972878685320429704)) (node (lf 4362592311) (lf 1130496974085505032) (lf 4362592311) (lf 4362592311)) (node (lf 9076870068535266394310) (lf 8559955857719852957704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 765702106673135638) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 126450683002932) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1103509461987557396) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 7453250292487068925960) (lf 811059) (lf 811059)) (node (lf 85771235688476) (lf 891813891624452122) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 1368199) (lf 14630469643) (lf 999907979934023750) (lf 1368199)) (node (lf 1351139265060642828) (lf 119852807929914) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 119311307415701) (lf 138001058676774) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 792723703766319116) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 9150449837458353291292) (lf 8781623050071129653290) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150566961834990714964) (lf 1499191) (lf 1499191)) (node (lf 14967062686) (lf 1130534361507938372) (lf 14967062686) (lf 14967062686)) (node (lf 3506485) (lf 7231871355800711905300) (lf 3506485) (lf 3506485))) (node (node (lf 981871590655615114) (lf 116559775957036) (lf 8781623061066245931070) (lf 981871590655615114)) (node (lf 175926222913568) (lf 1130525561388253192) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032777) (lf 8781325793804024987656) (lf 8121032777) (lf 8121032777)) (node (lf 3424615) (lf 7305703369191469744150) (lf 3424615) (lf 3424615))) (node (node (lf 11208532131) (lf 864791188308705334) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 1103500666028621846) (lf 126457193447558) (lf 126457193447558)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763)) (node (lf 1053936879865249836) (lf 855774099891798048) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 548875) (lf 1026920779927552054) (lf 1044936279357980704) (lf 548875)) (node (lf 3691307043) (lf 100061330079798) (lf 3691307043) (lf 3691307043)) (node (lf 12175328519692063694858) (lf 1130531060154433562) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986667575) (lf 8781541966586139164680) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 1035953267681312868) (lf 882806693175001126) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 12885491776) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1103492970789290026) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7305703363693911605260) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 128653330300956) (lf 7969903263730184568880) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8634112174264247173210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418583777378) (lf 5460866824533992112136) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522881) (lf 7453340371076686266388) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 954863182198259764) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 1126030764498567338) (lf 7969714090555602108424) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375481) (lf 8560199059796312801302) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597579) (lf 105562444988480) (lf 792727003911815210) (lf 1597579)) (node (lf 7046832137) (lf 119858981978166) (lf 7046832137) (lf 7046832137)) (node (lf 6375989323) (lf 1130531060557086752) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521933496) (lf 828743704692031500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302667) (lf 819740897712701468) (lf 8560172046994641551398) (lf 1302667)) (node (lf 16040583343) (lf 8486529200181396406336) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287955625000986) (lf 1130534360165761072) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490077) (lf 8560262104693537964044) (lf 3490077) (lf 3490077))) (node (node (lf 14563942549) (lf 819749695013699628) (lf 909834889216999492) (lf 14563942549)) (node (lf 1414164371814629402) (lf 1130480481410842632) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 56631493189671) (lf 8781280757807751200776) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293515) (lf 738675011350642710) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 116553870278708) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692805) (lf 1130491477332590612) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040943791) (lf 7010510420318724866056) (lf 16040943791) (lf 16040943791)) (node (lf 3359103) (lf 6272640667264605274138) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 14228217940) (lf 111063023779914) (lf 11074117765)) (node (lf 129204227498147) (lf 1035933474257109050) (lf 129204227498147) (lf 129204227498147)) (node (lf 981901281160872082) (lf 134703731736650) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 210014640652382) (lf 7231817308207136849932) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5570224147) (lf 85766739279900) (lf 909828291207708714) (lf 5570224147)) (node (lf 3959857203) (lf 15704342600) (lf 3959857203) (lf 3959857203)) (node (lf 1810645) (lf 1130522266477199422) (lf 1810645) (lf 1810645)) (node (lf 3326251) (lf 7010483405318030360596) (lf 3326251) (lf 3326251))) (node (node (lf 50029725442067) (lf 864785692227010604) (lf 1071978769453793374) (lf 50029725442067)) (node (lf 106115691372719) (lf 1130507969201946632) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266164902) (lf 738672811387830280) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211615) (lf 909817294749253654) (lf 3211615) (lf 3211615))) (node (node (lf 10625612834976808796176) (lf 1026940568519524404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 137999716368406) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 7010555456314998652936) (lf 2056437) (lf 2056437)) (node (lf 10469212167) (lf 7453340374375221149722) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 4899086345) (lf 1035947770391609434) (lf 1044946175231066186) (lf 4899086345)) (node (lf 103915460059301) (lf 136347495612474) (lf 103915460059301) (lf 103915460059301)) (node (lf 9002984002601856041108) (lf 1103490771497566246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 909817294078165004) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 1026906483658915868) (lf 909828291610361904) (lf 46732801187861)) (node (lf 65425170161687) (lf 136353669906516) (lf 65425170161687) (lf 65425170161687)) (node (lf 6778806307) (lf 1103509465343000646) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 8560036929110215540756) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 1035922479141011500) (lf 8560181070686570725444) (lf 18143888236565)) (node (lf 106115691389105) (lf 1130534357481406472) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016101) (lf 828747002958528520) (lf 16712016101) (lf 16712016101)) (node (lf 3391851) (lf 891813891356016662) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 981884780365168694) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1130531059885998102) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 7305766411889671651336) (lf 958565) (lf 958565)) (node (lf 100064618266676) (lf 1044925284241702944) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922938) (lf 8560181050895361425440) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 1035927976699035702) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772377291) (lf 1130494776672829472) (lf 15772377291) (lf 15772377291)) (node (lf 136356019617974) (lf 8191327221019652587528) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10537246853) (lf 1117019160485757030) (lf 999900283486847014) (lf 10537246853)) (node (lf 4228243495) (lf 8486457142587358347328) (lf 4228243495) (lf 4228243495)) (node (lf 12691900403601495457864) (lf 1130531061228175402) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162391) (lf 891813890684928012) (lf 3162391) (lf 3162391))) (node (node (lf 10805764245) (lf 8634112140179386712092) (lf 8191327243009885143088) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425541) (lf 738667313829609480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 8560172037099036901396) (lf 3162439) (lf 3162439))) (node (node (lf 8117288054694580748428) (lf 1035927976698888244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 1130512367516958732) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 747687707224096776) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 7010483408616565243930) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 909820594223661098) (lf 7158066364012550996100)) (node (lf 162734700625928) (lf 126456051843126) (lf 162734700625928) (lf 162734700625928)) (node (lf 7449862223) (lf 134701584252970) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 1035913683047710748) (lf 8191246172719034187814) (lf 1433759)) (node (lf 4362477613) (lf 981901273039798344) (lf 4362477613) (lf 4362477613)) (node (lf 9224371956933029675210) (lf 138001998348358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 7453160227091591118868) (lf 3277089) (lf 3277089))) (node (node (lf 12416458889) (lf 8486322023603420708908) (lf 1071964475802632260) (lf 12416458889)) (node (lf 12953559197) (lf 1130485978969063432) (lf 12953559197) (lf 12953559197)) (node (lf 108203214755541699262988326) (lf 6124985639985762959368) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 7231817313704694988822) (lf 3490133) (lf 3490133))) (node (node (lf 10805829787) (lf 125351037042740) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 1130500273425743892) (lf 14295802051) (lf 14295802051)) (node (lf 16040927409) (lf 7969741112153366380552) (lf 16040927409) (lf 16040927409)) (node (lf 3473791) (lf 7305658335394219212826) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 119856096297046) (lf 130854233079918) (lf 13221798021)) (node (lf 1053936882281627786) (lf 119852807815226) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132995510293) (lf 138003608797278) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 864776895194464284) (lf 7453340383171314171946) (lf 10403094675)) (node (lf 3959840803) (lf 1053968763756265544) (lf 3959840803) (lf 3959840803)) (node (lf 52232909938767) (lf 1103490773510832196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 7969714097152671875092) (lf 3522861) (lf 3522861))) (node (node (lf 85231410240267290920763402) (lf 8486367059599694495788) (lf 8560172060188781084734) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 1130512367248523272) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273498697) (lf 828744803935240200) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 7231871356900223533078) (lf 3375461) (lf 3375461))) (node (node (lf 106113677910173) (lf 15301640244) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 134702523662358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 7969786148149640167432) (lf 2056439) (lf 2056439)) (node (lf 1035913685531148316) (lf 7969885237237047148570) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 106507) (lf 1117012563684425818) (lf 828755801064947750) (lf 106507)) (node (lf 97318390243469) (lf 1053962166686400570) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1130514568285077542) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 116558702215196) (lf 7453340386469849055280) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 14630469718) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 1103500669518282826) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 8560054943508725055508) (lf 3391803) (lf 3391803))) (node (node (lf 51129237069837) (lf 8634058105779951190060) (lf 8781623064364780814404) (lf 51129237069837)) (node (lf 106115557171361) (lf 1103466580496564236) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084363) (lf 7453178234893030866952) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211631) (lf 1071957876451164182) (lf 3211631) (lf 3211631))) (node (node (lf 15235113123) (lf 1053942375476838454) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 137999716401178) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 8560145008904202862600) (lf 2007269) (lf 2007269)) (node (lf 425995) (lf 7231871362397781671968) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1335429) (lf 1105978) (lf 765703207124287526) (lf 1335429)) (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663117) (lf 138001058627616) (lf 1663117) (lf 1663117)) (node (lf 1693419988264583272) (lf 8781695088973470040072) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 6715389547731715719196) (lf 7453340380972290916390) (lf 253969)) (node (lf 11879702695) (lf 1035933474257289280) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 8560145011103226118156) (lf 3293463) (lf 3293463))) (node (node (lf 10805764233) (lf 954857684640104492) (lf 882809992917844030) (lf 10805764233)) (node (lf 16711622839) (lf 9150621013826612281444) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867797004484) (lf 828739306377019400) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293511) (lf 8560181044298291658772) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615890572) (lf 119852807700532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 855774098281185288) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 7969714100451206758426) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 9060401224) (lf 882802294994272304) (lf 1409392645)) (node (lf 32438613270563) (lf 8634103147273783115830) (lf 32438613270563) (lf 32438613270563)) (node (lf 5704933443) (lf 16443179172) (lf 5704933443) (lf 5704933443)) (node (lf 2056381) (lf 8781316788803793485836) (lf 2056381) (lf 2056381))) (node (node (lf 3288473613) (lf 819740898920677404) (lf 8560199068592405823526) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1053958868151468104) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956382669815962) (lf 138003608961118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408169) (lf 828747003763834900) (lf 3408169) (lf 3408169))) (node (node (lf 828750302433935496) (lf 94562832302124) (lf 1044943977549987910) (lf 828750302433935496)) (node (lf 35738356244535) (lf 134701181370376) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777063) (lf 7305577260705321746440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 738678309885575190) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 14227767348) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 1103492969312894996) (lf 14295801989) (lf 14295801989)) (node (lf 974947) (lf 6494019600652427411464) (lf 974947) (lf 974947)) (node (lf 774704907143184412) (lf 7453250302382673575962) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 126452897726550) (lf 972885282658123844) (lf 319495)) (node (lf 59926672416811) (lf 136347495497786) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400518164) (lf 138004682539118) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 105563585773596) (lf 8560181056392919564330) (lf 12013723795)) (node (lf 100067571941522) (lf 1035944469373567060) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827034) (lf 1130525565414785092) (lf 1827034) (lf 1827034)) (node (lf 3375413) (lf 1044925283436396564) (lf 3375413) (lf 3375413))) (node (node (lf 120407194837147) (lf 94563771940908) (lf 8781541996272953114686) (lf 120407194837147)) (node (lf 1581121) (lf 972852294155173896) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 7453160220494521352200) (lf 7047274569) (lf 7047274569)) (node (lf 3506533) (lf 8191102048734865047574) (lf 3506533) (lf 3506533))) (node (node (lf 1335331) (lf 1035953265466703924) (lf 1335331) (lf 1335331)) (node (lf 13356253318) (lf 1130511268676403222) (lf 13356253318) (lf 13356253318)) (node (lf 2056419) (lf 882806691161735176) (lf 2056419) (lf 2056419)) (node (lf 94561892663303) (lf 747687708834709536) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 1155211) (lf 15436144742) (lf 8781415882289246978086) (lf 1155211)) (node (lf 792728653582860428) (lf 15704342586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 1130531060959739942) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 1026906483659030556) (lf 7453367408067613327408) (lf 14295474325)) (node (lf 105015777091751) (lf 15704342614) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 1103503968992739416) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 7453277320681902964756) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397525) (lf 128654404042796) (lf 8560262136579375169606) (lf 88521223397525)) (node (lf 869299194305118368) (lf 134701181403148) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13355938164705535475786) (lf 6125039683181291503624) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3482023) (lf 8191210135125922136086) (lf 3482023) (lf 3482023))) (node (node (lf 94569074278532) (lf 864791189785149494) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532526851584983048) (lf 138001058578458) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121147495) (lf 7969876220142187741192) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959412) (lf 7453250305681208459296) (lf 136348770959412) (lf 136348770959412)))))) (node (node (node (node (node (lf 548869) (lf 981884783653765174) (lf 882806692772347936) (lf 548869)) (node (lf 125355869642884) (lf 8633941017687197483062) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 1130514567479771162) (lf 58829979607107) (lf 58829979607107)) (node (lf 974903) (lf 7969885227341442498568) (lf 974903) (lf 974903))) (node (node (lf 24740957921293) (lf 16644104312) (lf 7453277330577507614758) (lf 24740957921293)) (node (lf 3288719403) (lf 1117021358502264890) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 1130507971483648042) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 828759097855049740) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 9150566931048665137180) (lf 7969885249331675054128) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 128657491050586) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 1130534363252768862) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 909828289731313684) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186381) (lf 9150638997438796218412) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 134702523580428) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 7231844327605877866504) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 8560172038198548529174) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597575) (lf 128649974464519) (lf 909818395200405542) (lf 1597575)) (node (lf 3288653833) (lf 1026920777310191670) (lf 3288653833) (lf 3288653833)) (node (lf 14832672909) (lf 1103500666699710496) (lf 14832672909) (lf 14832672909)) (node (lf 136905775325369) (lf 6124985642184786214924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647199) (lf 8412490002516081475612) (lf 7305793449980110340134) (lf 647199)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1130522265537675312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 8191264172823892541452) (lf 3277083) (lf 3277083))) (node (node (lf 14564139159) (lf 1116987273641361452) (lf 1044939579503476798) (lf 14564139159)) (node (lf 34638576050203) (lf 138003608412254) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 7969624018563054534664) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 8560289130689348747284) (lf 3162443) (lf 3162443))) (node (node (lf 6375612447) (lf 1035933474257109044) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 1130485979774369812) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449927727) (lf 6272640657369000624136) (lf 7449927727) (lf 7449927727)) (node (lf 3473789) (lf 855774099489144858) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 136348770959432) (lf 104465954013246) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 981890277923356730) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 138001863966788) (lf 14295916691) (lf 14295916691)) (node (lf 7986864191) (lf 6125012663782550487052) (lf 7986864191) (lf 7986864191))) (node (node (lf 1543675923) (lf 8486322014807327686684) (lf 8781650069469870669862) (lf 1543675923)) (node (lf 105564995961004) (lf 1117012562409111624) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853205) (lf 1130511271360757822) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7969687075554907602964) (lf 3244331) (lf 3244331))) (node (node (lf 972878685320413320) (lf 1053936877918699564) (lf 1044953873154637912) (lf 972878685320413320)) (node (lf 4362592287) (lf 1130500272620437512) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266394278) (lf 8781316786604770230280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 792723704437407766) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 128649974693940) (lf 14966841503) (lf 14966841503)) (node (lf 43435608825923) (lf 1130534358286712852) (lf 43435608825923) (lf 43435608825923)) (node (lf 679987) (lf 7969759126551875895304) (lf 679987) (lf 679987)) (node (lf 954848891969896476) (lf 909828290133966874) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1630343) (lf 14630871130) (lf 1044943976207810630) (lf 1630343)) (node (lf 97318390292645) (lf 704570) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 1130507971215212582) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 101166076755980) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 954848888547246108) (lf 855785096081817648) (lf 1220629)) (node (lf 34638307680279) (lf 125358553464916) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859683) (lf 1130514570432561222) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 981870491076804746) (lf 8486457131592242069548) (lf 8560289153779092930622) (lf 981870491076804746)) (node (lf 106115691421881) (lf 1103509461182251016) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638257893) (lf 5903651732698609958920) (lf 15638257893) (lf 15638257893)) (node (lf 3457383) (lf 7453277321781414592534) (lf 3457383) (lf 3457383))) (node (node (lf 11476967587) (lf 100060390441014) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1130522263792844822) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 1044936277747367944) (lf 1728691) (lf 1728691)) (node (lf 1053936880133685292) (lf 891802896910827552) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 286739) (lf 1035927979182309430) (lf 7453340377673756033056) (lf 286739)) (node (lf 3691372583) (lf 981884780365283382) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 1130534358689366042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 8191264170624869285896) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652997286160605194) (lf 1035953267949748324) (lf 891813892429758502) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 1035933474257174592) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 1130514568553513002) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 7453277316283856453644) (lf 3178773) (lf 3178773))) (node (node (lf 12282159251) (lf 136349911810076) (lf 8191264192615101841456) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 9150639022727563657306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134604255219359170628) (lf 5534653800828964536328) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3547567) (lf 8560145015501272629268) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 100061329932340) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570617411) (lf 1103489670241091596) (lf 5570617411) (lf 5570617411)) (node (lf 1126029114627145898) (lf 8191075019440519381000) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3408249) (lf 8560262110191096102934) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335443) (lf 105562176667712) (lf 101166479605802) (lf 1335443)) (node (lf 162730942447624) (lf 8486484158687564480566) (lf 162730942447624) (lf 162730942447624)) (node (lf 7449731147) (lf 1130534359092019232) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 7010429357724455305228) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 85766739230748) (lf 8781532975879558823974) (lf 1433739)) (node (lf 8781505959783715651750) (lf 8634103152771341254720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765561280206010400794) (lf 138001461477438) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 8781623033578455236620) (lf 3178785) (lf 3178785))) (node (node (lf 12416360585) (lf 819749695953223724) (lf 972885284000301124) (lf 12416360585)) (node (lf 1414164371814563866) (lf 1103463281693196296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808136231) (lf 5534689829625983565832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 6125012669280108625942) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 5771952180) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 137999716352020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 118759605174360) (lf 13221601413)) (node (lf 783720904639398026) (lf 1053947873035026490) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 138002266619978) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 7305604284502109274124) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3422773267) (lf 981870486714007580) (lf 999900283755282474) (lf 3422773267)) (node (lf 3557187619) (lf 16643981384) (lf 3557187619) (lf 3557187619)) (node (lf 14832803997) (lf 1130525565012131902) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 7231844334202947633172) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 8043645201829859950636) (lf 1071984267011932264) (lf 50031738724379)) (node (lf 106115691372703) (lf 1103489669972656136) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870067985174806694) (lf 6124994647185017716744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 1044925283570614294) (lf 3277151) (lf 3277151))) (node (node (lf 1297054836638056464) (lf 1035947767908483124) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 47834057990211) (lf 1130494776001740822) (lf 47834057990211) (lf 47834057990211)) (node (lf 2007267) (lf 7231916385199915925512) (lf 2007267) (lf 2007267)) (node (lf 10470121500) (lf 8191210137324945391642) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205138888510980100) (lf 1053962168901124186) (lf 999917875538673752) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 14630469690) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 972867688861466636) (lf 3178761) (lf 3178761))) (node (node (lf 10182836931262867980292) (lf 1116978477548503068) (lf 972878686393663536) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 8486529211176512684116) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181492323) (lf 1130531063107223622) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 8781397857995132813332) (lf 3473719) (lf 3473719))) (node (node (lf 18143888236557) (lf 1116987273641639980) (lf 8560199085085080240196) (lf 18143888236557)) (node (lf 106115691389089) (lf 1103463281961631756) (lf 106115691389089) (lf 106115691389089)) (node (lf 136355080093924) (lf 7010456377123196321800) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 909828289865531414) (lf 3441003) (lf 3441003))) (node (node (lf 12013854883) (lf 12214288438) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1130534358420930582) (lf 48933166964745) (lf 48933166964745)) (node (lf 958549) (lf 7453340364479616499720) (lf 958549) (lf 958549)) (node (lf 9060401204) (lf 1071946882005975072) (lf 9060401204) (lf 9060401204))))) (node (node (node (node (lf 1106053) (lf 9060401210) (lf 8560199065293870940192) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1053942375476953142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 1130496975696117792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 8560262102494514708488) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 1117019160754192486) (lf 1044936279760633894) (lf 11610988677)) (node (lf 7449468967) (lf 8634031095177303195712) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248486510664) (lf 1130534359763107882) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 10134659209) (lf 819749693805723692) (lf 8560262124484747264048) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 128658296356966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425509) (lf 6124949611188743929864) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 7453376399873705295892) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615939732) (lf 1116992771199516724) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 1130514566540247052) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 765702105733611528) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 7231844337501482516506) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 1026926277485690944) (lf 972870989006962730) (lf 872488965)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 138000119136298) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 7969660049559096819724) (lf 893021) (lf 893021))) (node (node (lf 95668115947654) (lf 1053928081825628188) (lf 8560181054193896308774) (lf 95668115947654)) (node (lf 3288702993) (lf 14227767368) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029675162) (lf 134703731900490) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 8559964871516177481748) (lf 3227943) (lf 3227943))) (node (node (lf 14563942537) (lf 8633895976193365557292) (lf 909835988728627270) (lf 14563942537)) (node (lf 12684992669) (lf 1130488177992351752) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118569510) (lf 6493920521460625080328) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539285) (lf 7305604289999667413014) (lf 3539285) (lf 3539285))) (node (node (lf 10805829783) (lf 126450682888244) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 134702523645972) (lf 15369543875) (lf 15369543875)) (node (lf 1958065) (lf 8191102041038283653128) (lf 1958065) (lf 1958065)) (node (lf 3539327) (lf 7453232287984164061210) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 1106006) (lf 891817190830424126) (lf 1105927)) (node (lf 1053937981793255562) (lf 589882) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400632900) (lf 134705745002600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 7010483400919983849484) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 7822284264148849655836) (lf 7969876238833885413418) (lf 12013707411)) (node (lf 3959840787) (lf 1117019159478976584) (lf 3959840787) (lf 3959840787)) (node (lf 6376087639) (lf 1130512371275055172) (lf 6376087639) (lf 6376087639)) (node (lf 3178801) (lf 747687708029403156) (lf 3178801) (lf 3178801))) (node (node (lf 85232590831888008332066826) (lf 8633941012189639344172) (lf 7969885257028256448574) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 909801899371872264) (lf 105565935485086) (lf 105565935485086)) (node (lf 7047274597) (lf 7010438362724686807048) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845))) (node (node (lf 12953329823) (lf 15435874356) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 138001058545686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 8560081958509419560968) (lf 2023651) (lf 2023651)) (node (lf 1053928084040663068) (lf 8191264180520473935898) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 221195) (lf 15301927012) (lf 7010528451209908797478) (lf 221195)) (node (lf 103915728511117) (lf 1117012562409111610) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 1103500667102363686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7010510422517748121612) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 8486457122796149047324) (lf 7969849220534656024624) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 1053962166686400598) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 828759098391920660) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 9150566939844758159404) (lf 8781695121958818873412) (lf 18143888187405)) (node (lf 106115557105825) (lf 1130488178260787212) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084331) (lf 7969687068957837836296) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 7305766419586253045782) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 1116992771199549494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1130494776270176282) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007253) (lf 8781505937789120135176) (lf 2007253) (lf 2007253)) (node (lf 1138740) (lf 7305658338692754096160) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1597573) (lf 475147) (lf 792724804888559654) (lf 1597573)) (node (lf 1035923583015338118) (lf 8486457137089800208438) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713357) (lf 1130507970812559392) (lf 13624713357) (lf 13624713357)) (node (lf 1693419988264583256) (lf 5534689831825006821388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385041) (lf 774704901707366428) (lf 7969849215037097885734) (lf 385041)) (node (lf 12819243183) (lf 1053947873035206720) (lf 12819243183) (lf 12819243183)) (node (lf 52233044189259) (lf 1130511270421233712) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 7305793435686459179020) (lf 3326231) (lf 3326231))) (node (node (lf 12416458903) (lf 981879282806980652) (lf 891817192172601406) (lf 12416458903)) (node (lf 16711688377) (lf 16845668469) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 7010393326728413020168) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 8560199058696801173524) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 475188) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1103509461450686476) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 891802895300214792) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375485) (lf 747687708432056346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 1105992) (lf 891809494249029680) (lf 4630618117)) (node (lf 58827831877675) (lf 8634112154473037873206) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 16845832356) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 5682272791614206427148) (lf 2007261) (lf 2007261))) (node (node (lf 2214731785) (lf 819740899860201500) (lf 8781559997477323096102) (lf 2214731785)) (node (lf 106114751783085) (lf 1117009263874179144) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 134705745166440) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 7010456383720266088468) (lf 3457321) (lf 3457321))) (node (node (lf 972865490509791368) (lf 954857684640153644) (lf 1071965575314260038) (lf 972865490509791368)) (node (lf 35738356244527) (lf 137999716253704) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805324288167) (lf 7453151213295266594824) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178841) (lf 7231844335302459260950) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 1035944469373550644) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 1130514567077117972) (lf 15369543813) (lf 15369543813)) (node (lf 974931) (lf 828755799051681800) (lf 974931) (lf 974931)) (node (lf 819740903148535836) (lf 7231916395095520575514) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 581639) (lf 126450683002891) (lf 1044942876696182852) (lf 581639)) (node (lf 59926403964941) (lf 14227767354) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530437) (lf 1130496976098770982) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 7969714092754625363980) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 8560199070791429079082) (lf 14161207443)) (node (lf 169332575739954) (lf 1053958868151484500) (lf 169332575739954) (lf 169332575739954)) (node (lf 14967062686) (lf 1103509465208782916) (lf 14967062686) (lf 14967062686)) (node (lf 3391797) (lf 6272640663966070390804) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 11543314476) (lf 8560199081786545356862) (lf 120407060603027)) (node (lf 35738356162593) (lf 1103500665089097736) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738633) (lf 7969669054559328321544) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8560036930209727168534) (lf 3539301) (lf 3539301))) (node (node (lf 2886000675) (lf 1117018059967332404) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 1103490770423824406) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403)) (node (lf 981879282806915079) (lf 765702107344224288) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 1269899) (lf 15435874315) (lf 828759099599880230) (lf 1269899)) (node (lf 846773498580123788) (lf 16643981370) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 1103512761730449446) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7969741114352389636108) (lf 3260685) (lf 3260685))) (node (node (lf 14295408773) (lf 1035913683047989276) (lf 7969876242132420296752) (lf 14295408773)) (node (lf 105015777091735) (lf 16643981398) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 1130525566756962392) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8560081965106489327636) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397517) (lf 136350985551916) (lf 8560289158177139441734) (lf 88521223397517)) (node (lf 869299194305052832) (lf 137999716286476) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13355938164705535475754) (lf 6272613635771236352008) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359091) (lf 8560145016600784257046) (lf 3359091) (lf 3359091))) (node (node (lf 125355869642914) (lf 8043645207327418089526) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534344) (lf 1130507970409906202) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121147479) (lf 8191237149027105013768) (lf 8121147479) (lf 8121147479)) (node (lf 100064886734902) (lf 7231916398394055458848) (lf 100064886734902) (lf 100064886734902)))))))
set_option maxRecDepth 524288 in
private def p40520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c06180ab243a48dc640525f86ba0b941a952378186089c5b68cc3246e4982912d22502d6499c607924906aa09d4656921d1902089c5b68cc3246f04d40978c2f02da2f1a90ec0650552079490e821ca44b49241aa8275195a48dc5b69225044e4874640524d8352041a91ec17f24cd48969128c2f249a0d4a91bd225185e04d46615225a4920d5413a8cad247a030c93782a91902017491b82e519860bfc5f7922524bd48de93782a919020174924835504ea32b4061923d04de325c14380790c6a0d4c1ae81cd246e1aba937c1cb24920d5413a863d06b60d5c18c8382a49349bc0569248a4df2e941aa927724d630bc05d829f00ea49e464b926f249202c40e381c3037e341c5f78c0f02de032c02d922d247a4984055828f19020874172925f820e497c34a524986aa49dc14f9248a4df0d5493b829f24de49269248356a4df2e941aa927724d630bc0179255181e05bc93c8c970c7a0a040f28c81051e017401980bb247a01d431a8633038e070c20b8d0717de33ec91680cb094e49ba93dc79d0d4549e61aa927704ce317293bc63d0c6649d613f828301020a949385273850649c60f382568e2b1e6c38a526f82ae02ac351926d8f3a1a12004c1570d461a9c32c86610d0a1cac0558009081149ae0dc829f24d30dc41ab435586aa330a3e1c63d0c7618cc03e807f03321f5c11f87c2a473073405592390d5d499e31a926580fe0592919d23302de01f45d2525386b60a7c1c149878bc2175403180650626261a1aad25324b60d54656836d058d496e0dc836f06ad0d569238c9706aa317412d8ba5009a01f49298c2f24ae2db492d816b0135496e02c80c3247a0a1c03c925b038e341c916926381564986341925f8caa497635781cea4b70d6c17e9259844e320292bc04d00fa18f431d81fd013600bc097819724ab06fc9115253815e491c64b8355053e32b462e825b174a013404d82a9190202d402681fd005e488c9298227025e2db2929c63d0c76065c09a822716d9494634a879b0cdd493e3ce869086ab0d540ff8c5ca49b0dbc661524b8f5e1dfa924c36d1985491e319924181024902912c0c501964892922c083082d1db63d1876ca4870a7c05b523b8c6a48ea920c2a504a507fe0ff801d040d48fe17f836f06a548f60cf86350342068c6078bef0ecb01fc91d435586aa261c3b2523b81b605a291cc79b0d0548de32a8683015648b491ac4e11a0d48ce0b5816d02de48c65e38ba5245f012c04d522d8c6a18cc218842d244f33cc8ec8cfa930f02c4059835a8ecb1d94154829f190232b4113922f16d91d961aa835306b606fc0dc876516da330c1b68cad044e32043f4c51d18b91d966618c2f181e18f431d812f178e065c0b688a48a3b079410e43558a3a17542e68355063a18b21aac51d06aa18a4661466780ca0aa40f2821e8a3b14749138633130e0cec3f48b6d0ace26142778603245a1d9433387b30c9d48b62a8922d0a651fa63f4922fa45e01c2913c55106aa122419d9226a45f17742e6804700921482916c2270b7232b2913c5fb0c9e340e8ce861a8a3b17742e6851f0a3a257c02a922d1a1617742ea83f119e60f7c90e854686ab17742ea85cd1a060d54913851f0a3a18ac685805512c60fe4916d1bd16d9489e1aa86330ada489c4c3522b803e00cc0fe52278aa20d5468189630ace261430184ef244e1ecc33387650a620fbc1f38b6d19ca48a602491bca44f0cec3275225a446303a4b6c64f0cdb1eb4336879f8f3e18e21aac35512d9488e31a921f80fe05a24b6d21d1a0617742ea833b17de487c68585470c6a25b423b8d072443071c272496d8ab625b290fcb290aa246862fd91a0a43b0bf4661435585fe330a1a9c355016a0d4a90dc6330de30ab42d8466b8cd61bc290cc32d0de619b436e82dea3e747cc37941ef83de07c42f45217893217cc18f862e8cd319a43cb52158bf61942909c78f24231e8c36f520f8f22199c3858360a41b18241e68484a4171844904c5f3063a18ba903c6110be60c6c31751eb8be647aa902c1eb0069480e0e384e2a40319b438351ff8c0e19428fec7070dd31ebc37451fb899e19128fcc4cb0c8947de07e81968dc31b841b186670e1547d63d691f38f5e1b728e5c63923961b828f8c5eb0c3d47be26e91ed899219123c1c7830b9147ae2b5862a8e731ebc39c45058a0a17a28f4c7930dc1479e16180b68a0b00bc0188504a35f17742e791aea3cb0cd432251e3854a093a8f0c5f50a39477e303834505e547762f7848b0872115a8edc1e704da093a8ecc0830736105a8ebc1c509bd47561998644a3a71c6c8e8c7770d35473e2f68513239b18e43ac91cb8f261e920f5c1e903d617a28e4c06707b9471e0418633082d471624e91bb237d470e05881da8c6317cc31851c1816a076a8dfcb5b094e2d921efc06707260f7a8dec06100e146ee0dd84e0a37318e41b087a10f461c228dbc5df0ba246d626891b3866e19128d8c5df0ba246be19a91ad89a219123a2c4ab0c721d148d5c7af0f3d46a61538252a34f07b412751a58bd6187428691a38f1e1d5e3d18756a34318748cfc64f233b1e348cdc7af0f5946660718162a32f17ac300861ea32b11142238034a3270b4c19e832aa32307b41518224a31f1104255518d944a462e2478a10a313084c118461b8bd6186a8c3c3cd07f5) (ReplayFast.packedGroup 6 0x2cc403c81df018e041c34d87770d924c9412292f925d919661138355248e4c7c3308b450cba1962330d31f26220d5432a828900ba491c0978be7186e2f345d7807903be031c330932497cf491c5f3807900ea495c5c14be7a63e4c441aa8655051201749238be717a24a14083869b0eee1a24055842f08664c6a5f3c0470276173431d85df025e11ac9878229263e4c441aa86550512017431e863503be495c10381fd033a00ac0178167264a1ddc34d932717da2f9c5d3851b17ba114c5b9817711454c9e08380cb018e2eaa992c05d0d121ae405585a5042d4c3e98f822726220d5432a805d248e18f431d86351796305c59d930f182601e40978bad018e041c34a925703fa1e6c5bd819d005600bc33c803d02ce02240b98bf2a63f4bcc061928918254c461aa82e506a60dbc1ae9247044e0834988931f168a4a2461b5323848a4c86055926d0d894c7e03c828900ba198c15e85a10dae091498ec79b0d854c4605e92f301862dec92b8c1296ff4c445bf465d885e10cc981465980ba0d54146807901561a1c32e86b70d0a196436281df048a15ec981852f042e0b94331835d06a54c6e31a8633191e47646455319a5ea00dc045531783be14bc10b5315818202f459652ed81824bb42bd8b5aa627089c59f531184b630da987c047182519560e182ff247e0d4c1ad835d054a195409192f28cab4a0c94d8654a61b089c5a246738f1619ca983c16d0399195609193070caa1abc0e8822716754c1e02e828d0d0602ac2178433044e4c0e31a863316b647645aa523986aa0a34660930b26064adc98381c325060bfc91f8bf706a630541ae81a1024604645a18bb100b205b491c530799824adc9818635179e4c340d181b1260e305295bc63300e601dc03c8bf718be06fc95b530381864c0c60a530d99822f3c97b805b06aa4c2c14680ab0d061a1c32a865d0d5e1a649868c1506de0d4c1728106a61b4bdc02d810705ca0d4c1ae81d0a61718d4319842f08664c2663a91d918dd4c1e8dd8c78a60b016c05592a102194c0e060813516854bde06280cb25ed4c0631a848125ff139463c52fd8f5e1bca97dc5290a5e33ba97cc0c1017a107459652f7a4aa2fda97ac6350c66476420e8b94a5e7030c0608b3aa5e317c416f92efa4261872976d2470186030460b92eb826a2d12974c1a303522fca973c6df05bd4b962f085d50372496c189835aa5c731d42978ce6a5c31e7433d52df8c6a18cc5fb8c070a5e476460251ab8b9218e48d5877e8cdb19b432852dd8a1a492e2e4924b0ea94b6e026809aa5b31e7436252d7834205bc96ac0ab01164b4e341879b0cf14b4603e804301354b3e31e863b023a4b3608b8196a59718f431d8043008a066a964c42f0866339a332c71f0156199434652c78cba4b1634380aaa5871e2c38c471d8d761d4438e52c180ba017c63752bf8c7a17842ea831307060d4a95ec38d09020f6a95dc63509c94ae6319807700f22fec64192b7a4460a9495ac02f04ad4ace1528256a56348f460c523b8342068c5fd923b17a54abe31a8633085e10cc956cca523b23282955c57b071a129c207528380fe48ea93ed1d919d533066609277248e0d5493e928319094a3634c8106a50b0314065925517f14a0e1aa8cc124fa0aa431e807925064a141c1835306ae0b94184819f038e06fc94652a9980a476460352a781964a7a942d28306aa330493e9277055206e49428b88a513011c8de528580ca096c05b863301061f9c2bd8cb8a5070d54660927d193149fe04180b6a4fb49dc92382a900ca18d431982fd24b60d6c10e80ad033e071c0df803303ba079420b92831876016c94d8c3724fa4a2412d8b7ea4fb0a346128b97180e33dc061816f086a4a42660c2a900ca49fc0f2928505520d5431e8cc1033e071c0e181bf03720e0c1a982e524f94a9695080aaa53f4a7c05552a38f161a6293ec07d24fa4a6c64c928d851a2f5c60e8bfd00b6032c0618107251a4a8634c878b0d0d4a7e33086888db71b6c5a54cc1855201f403280b68db708b4660466381561a2c15e86630db54a7694e8c0b03622f2294ec1a9035a2fa294dc07700f22fe294cc1e5252f01340fe527f855201f4032927f016d4a562ce8922a52701f40c4922ea5031e6c34a527fa4fe18f4154807d24fa09ec1aa819f038e070c0df81b9250201e41498c3b179a2fd46098c55018610d4948807d02d605b404d804b175d4a4602d9262a51f1204086528d97ae32f402d843501554a1e1548065250b0bf410e52818552019410e82fd190949fe31e82a900fa49f413d83550c6a18cc00e802f00664954943819f038e06e404d841702d649fc0e19280a4ff00bc92a8079052649fc942528b8eee1a9a944c29300f218d4319842f0af625d412286c50cb21a1405580c317e6129c614527f98762fd46098c55189e032c061927ea50f18f4154807d24fa09ec1ab835b05fa0e0c0ec809aa50b0aa4941835b05fa0c245eb528383862f32940d28117a1311e6238b3f07d6312a940cc1719062fe46488c8f01860a3403b80cb24ff10d42538008a4fb18cc0f68256a4f314941ed526f86ba0732924c36d05fa0d4a1aac35518b948de0309225808601c290ec987016d1986330869b020d0d56924835504de09d464b8cad00f20a1c912819f038e070c0df81b91a0e2fbc6078c2f245a)) (q (ReplayFast.packedGroup 6 0x2acc5439385868219629bcc63326f14d9694185e10baa04f4103831097571ec437ac7a30de92a7e02c80bf034607340838a97a5461aca45bc7770d911b0e45b8bab0d8604ac5fe46c3916e2eac3619365166d1b0e4e388b717561b0c5f98bfb0c66089c5fe8bf7063204cc08c82fd17922ffc54b835f153d4d960978bfc8d8722dc5d586c326b301840228070981318cc9ac46c3966e1b0c45b8bab02662ff2361cc090d860fbc1fa8c0518064cfe033839307b91b0e3619382a64f1b2c3a88680a5d32fd4900c275058d2a5e604863508ee4d92361c059116e2eac4e382e504562ff45fa8bf700a2079418082fd03fa2f245ff812b04b209d413392e917e62ddc5fc929b017e00dc148806f0cde1e6c34a86c3020e003c12248b7938e0b940738bfd063222dc08f813502722f2459b8c0900b600e454b8bff267e06bc99386950f3619bc9008bfb053a0b1c9c2806f01722ddc13a8bf4a70b0fe49c1c5b91819480611680c1181a01bc1f783f5180a300c2a083de952f0bf49359376916f2a5c5fd863d0c76039c0cb8bfd138e0c6445b866126fe2fd245bc633116e238c46982cd0682480254bc63d0c76039c0cb8bf3138e2ff418c8633152e22dc47188d306be196254bcbf30c76039c4e38bfd0632173431985df0cc24e0c2358a9706be2ffc17f9237027d2a5e54b89a8a707039c3308bf30186271c5fe82e5024e04ec5e48be7166e016c99382270d2a2fd45fb879b009a0bf40f286d717fe07f4145835f2703096415e4a9781da2a5a9bfc07d04ea4b6a9bed26b17f54dee3c8870aa6f307b41518256a6ef2fdc1138bfaa6eb18d426e53738c962fba9b8c29d04394dbe30e936d8c721e3c3d187a0a6c31b8c9aec77d0d7d271e4e3936106924d729b5c4e118154da600d8043033a059a9b3c63d025204bc1be536589ba302a334c6690e694d8e14e851c938f271c9b0c63314f94d5e31e863b016a06d49ab82c6a6bf0db41a949c7938e4d763198a36a64317ec30e52b99832089c9448b3aa4774ae491d8c83255e2d1c12280bf26414d6e03f863502d2059431e863b005e006c06a935703f94d6623b8afca6af09d40ce5355a472318290cc7b10e8f1e8c3a349c785a6271c2f89218938f271c8ff93550f61271e31a863313a2135c4e353558f461bd499453538c021874179822906c14d4695186c6a69f0ac42a8859b0b751e463c98790a69b1a2c055534b97fe4a0c5ec5349a4d649da9a3d28317f91cc63d18730a68b17c416682e0a677105c665533986ba18cc99d9338a68318cc9a053438c66251c1a08956a6834cec527533f97ee2ffc2f085d50c662f2418b82eb267627d299ec36d17f94cee1a486330682281a900c32d0de70d8490086f2a6730d144fa5337859a0b7a99acccb085e334a998c07f0c664cc2999c1bf06b54cc612a8253005e02d4911532f836a48f2996c55323494a0e0de9282a65701fc31a932a977301fc31a803700722e345dc932b81aa060c0b3532985a60d24196531f8f5e1eb490a46918d221e74338494d97f215ec60340a38562253466080a318ca089c61f92891695253605182b10c7a17842ea82ad129a0d6c1ab8383263e0c4c6328227023a2d2a8dfd1bf166d4c7e156894d0146261c31985b10a7a1b6c05b930f803246f2984c6352375253615680a3248e0ac431e8633033e06fc0e181c7037216c494d8383257e150c1a982e5129a32d465e843105660aec5eb8bfd0902032c982494d8c6a253c4a684d719794a3e143828918bd4a1602d8c9119164a140d8928ea5f310c421693089157070c17f835a840f035492a40a38562028c91c82ad24b60cec31e863b0c6648fc32a81bf038616c4455819701f604bc158923925f20ab431985b1261e30cc63e8567040d4c3e15686330caa16c405882fd0a7a08740f28c58a5f308b45a18b3f25db07940fe48ab8b364bb444d889f115617c416685fb0c9e47d416f52ed815a4bb4097922f25f24c3c0b78c15167614f4988c22d18594c3e5fb8b370a7a08b460652f997022cb429e822d174148be056922ea5db18ec2e685df0cc2026c968804f027e11bc24d46618cc24bb45b8816d16ed4bb60bb816f175519865d68bf302e62dea051c33b0c7a18ec051859b055a496c330812f247e19540df819725f24bb2986c0c316f54be62cd833b0c6a4be44bb8949124e053c32cc5f10cb14be62f5822923414bb644d88ab045217c48d0523f863e0c741a946618146089c11485b316d119561ad831906ad028e05181350caa028c91f819f244600c403f8635250619841aa92470c6619742bd841724af30940d18be28cc3028c32a819f0c6a18cc4ba894702a2198491fc13502462f9a330c633128e0cec911802f003607f458f89250cb30b3490c40a38caa028c0cf828900ba491c31a86330cb225d44a3822704524c4c0a88b4516d22cdc0ef9223048a00bc00d8031018a03543638201238e2cc43c5851b16b6196c5a883890082005232cc655033e19643308be7244600bc00d81fd26252f9e9748bc903422f2a330c6550cb2067c31a92830cc206b40d084e5185119861138b368cbb067c60b81a103462fe49418bd08cb319541aa9247247e496c057930d0af6089c0cf86350c662cd45ad81a9082e2cdc01892228cab0d54144805d248e195498882270cb204d40958b35168a) (q (ReplayFast.packedGroup 6 0xb940da81bf033e016428e93e11886304c03c8291017e02aa623c0ad00b201a431a8633189e476420b8c4b070a0e542408c4707a54f869b293e0a7bb4f749f15279816a02c405686350c66332c8ec8417199200cc1c2848124f208929f1d36505ca06d40df819f016a02c405680590c6a18cc10e802f0066059c20b816b184a332c64780bf00f20a4405586830f361abc1a281cca7bb4d94172814902ca4f742bd93e1986e147605a80b10a394f7617293dd24dd1fa617280b501621fa29eec0b50162016410e822303ca149495e8c5d0a86312a9dfc22d18b14ef61f583d4a6e7149410f526fa50607045f481bf17b22e9c5e7926f17a608b49b9526fa50607045f481bf17b2192c937537397da4dcc9d5c0b50c6614f42d84ba7836a07040df9283033e02d402c8633174e4eac5e58bd917d202fc14a93bd27ba4efc05586870f161adc5e6935b17a2077c10b85250b624dca9eed2832756089c5e953ab836a01a49d593dd27bf02fc9798c18a7bb4eac5d3814902ca06d40e0819f016a01641138c1918764edc3bb93d0a7b310d491653c18b6e30ba9d5c1bf04564f0405a81b504564f245d3814902ca07040cf805927564edc3bb93d9036a4f449e3d3c718594f6e31a834113d94f6611581c10c964f5e2dc8d04a7ab30948ec8c22a7a31ad434d819f015a016431a8107018a059c0b581cea7574f449d553d38c9631729d5cc55275631629e8d35b192232542da93cf8c96325a9e6c7770e014f2e60b935b18254f2605f85b918594f1e2da8c2ea777067c05680590c6a041c0e680c527752e9e0df8ba705d64f16113822b2787326c9e0c5b919a12e9e0df9283174e089c9ab526f8b6e2fba5d3d28324de2dcc01b81c117d24ef40df8bd9052a06d45e580bf033e016405a93bf01561a0c3cd86af0cf202b431a8ba702ce05ac0e6808906ba09641634ba7a50606d45e580d5174e05dc045526fa50607045f493bd037e2f6414a81b5179602fc0cf8059016a4efc05586830f361abc9958bcd24de4dfa9dfc07900ea2f449cf8b72a77b18d4319842d08622f8c8ec8be0a77705ac0b3535799360bac5e9526f82d606d4941819f179a2f2c9379356a773067c05a863d0502304c93782c6a76f0a3c0ef80790c661a2435c80ab042e14942cf85b1245a341a9dac29f26654ece06581a900f20c9c175815524764a8c35253b1a672293a936c015015649b432b53af8d16090c938c7510d9530ee3198c3b1906020493853ad85fe4d7a9d4d3a9181d4d6e0f3935aa757192c2da8c5ca7530c9c64b53a7882e32929ccc1ab00ee4e629d2c1ff04064e8e0f3827ea7431a341ec871f8e0a1c7a9cfc07d0c6609ac129539ba61616d4640539986960554381c7030ea21aa2969d2d301554e5e026826f272b079c0fe538f8d0a02aa997c0bf017230549978b80a71703240638bf725062f3a9c3cc83064e326a9b2c08126f14d8e0b5816f26fe2e229adc6330102099c12a5349855616ea9a1c16b03994c86162827ea50f079494352ed80a24bb2973c0590172022403792b98ce619f291dc0cb020d1eb619382428dbf01949b146bf837e187e14f835686470264140416580d217842ea89c70d864a0c191861f25ce4e1c9b283190d7e1b7c3d68317037e4d6c0b289b9845631823d6c9c70d860c8c973938700d24d9418c86bf0dbe18cc10487ad0aca296c548938513711eb658f823126ba1e5236fc5eb045a089c63e8b1f185a0bf43c78cd10f460d7c36f93208d7f1b0c30f9391138e4e5410192830bc217542a88165016202d40df83170ace087a0b2c6c30c3e271c034832325ce4d949c385eb04b24a0c03f80590c7a18ec31a85e10baa0594911935b01aa067413786bf062e0cec32a91a1050a0ab49aa82272572320c0ef923a8d7f0c8c30f89c70d864b9c31e807f0c6a059431d922301aa067413780c500d24d9418c93870bd62c7c3c787a30dbe4c843ca877d0d7e096494182e500b2082417e823101820acc3d68bcb182e307c03c81af0682041c9a882468f5b2c7c3c687af0f5a17ac1af934b190e468490a81a3020e01e421a92a4a64318cc527933713514b9e941807f0c7a17842ea81b5244648f40119349062e4de413f8baf853a02da58fc5eb2641187e19186c300fe187c0da9223247a00bc9c5461f963e1b0c9418bcd064601fc4e382e500b201a431e85e10baa4e1c9b28c130bf602fc0d192e7062e08249bc828104f64cac158813f175e122401c80c70c3e041c3ca86950efa1e6c35f866f0462159403752e78c7a06fc32a82a5053e09ea191c6c3138e01a49cb939927364d9418c832305fa06fc32a8c33053e089c61d4323a66230dc58f92830bc21754319831718864d0c9c78c3b045a0ad49908a4f13521e3c19187a325cd4e7691180d503394e6e3619283272e4cc403f89c70c6a17842ea81b502ca48f461f81d927360c5c621934316fe4e3c61d539ba4d60bf461d822718654e669cb8c3f0d864e1c03f8635036a05944e38633063a07645598a87270a278a9cbc6c3138e4e440fe9395a50617842ea802f03ca495418b5393856a0d929c8c07f0c7a18ec31a801b00a201340b38169036a06729c7c29d058d4e361a08360a71718f4319828305024e2614d8256a70f1b0c4e380690c664e1c9b2831d13c54e1e4e386c300d24d9418e83190c66) (ReplayFast.packedGroup 6 0x30ca11dc23b174e167c91c926105ca4d7c6325261a47208ec5d3859f038e31e497c92f7256e02945fb80bf033e02d402c923b153e1a6c0b7877717021a249cf80ab18be0a4c2db8c80a4732e9c11d859f0396041463092bf24722ec62d986b9845a31f22cfc1c7017e02940cf80ad00b218d4319859f0d722ec435986b50f161ddc32d86990d124984113820f041a2fec6548077019602ac00a842d070a4e9a930c0bf033e01640008003006e0424113820f195202ac240842d25ea32925d8c19f017e074235cc59f05ca071c9af8cbd187e02945fe8077017e067c02c935b26c632140e69261051e1ad40558777085a10c433f93191971167e05282270d722fec5fe836d0b3d1ae60cf8227017e016403b80cb24762a7c34d816b02de1ddc2cf86890d722ec41b68b8926fe30fa995d38317f54ba6162837ea54b0c9c1a5528d816a18cc2b585b084770d7411d82e506a62e9e05281cb020a4dd40e4423b86ba02fc08280a5033e016411d859f17ee01dc91d86950d361e6c3bb86790d122e9c0558c33014a2fdc03b835d017e02d41598c6126fe0b1c5c0825918b300dc9464ba7816a18d42f085dd0baa18cc98592f9190231e42d881c7062e319c9ed835f267210146308c75273647642a5459f814a089c2cf8bfb04564e0a2cfc19f044e02fc02c807724761a6c3bb86890d722ec402c819f24761a6c3bb86950f3619e45d3859f18b149be29285b098b302fc05a805904560b1c12c92a524de0a5c5dc85b5192a4d6c62c52a580ee02d4056863303ba001412b8b83251b05bc044526f80ee067c35c80b50c66085c29285b1264a2ee664b935b18b9167e02c819f24761a6c3bb86c90d721a2403b80bf016a18cc0ef828f0156085c29282c70b6209641228243276e167c19381c719a52e9e05f819f016a01645d3807724761a6c3bb86890d721b24113822b17624e7c163920104b230dc62c81df051e16d412280ab042e167c62e4bb1833e02d43198c3b03be0a3c0558217255e149419fc5b1195908ee1ae81cb014a18f431d819904762e9c03b863d0c76072c052819900b2067c5d3923b044e1a643c586a5019605ac05a833f02ae05542538bb1187632a411b81c7270d2ec605a939f2402315461b81c72766310a5d3c0a5016a089c9748bfa867f18f431d81cb014a066420e80b5189e089c9008ca4847718f431d81cb014a06640b580bf020a067c02c8bf700ee032c91d869b0d321ddc3c586890d4a05540ab823b083a31d211dc077033e17842ea84a718f2071c18b8c6726720cfc20280aa814b067c05a80ad0c6a18cc0df81c1036a2e9c93780a504764cbc6338c79182a4f949ee8c5f2662095c12c802f0066059c20b816b18ea01ec5d8835f18c24f449cf8777170219fc0444bb1a7ca4cbc0e68a9f0d6a4e2c3bb8bb10cfe4cac0448b80847706d40df80b50c7a18cc9b293ef177208ec2168435086248b498d85b12756150c6778c231992339c2db92f5083a10641bf827f1942335c1af825b07ee252a5dcc07900ea01ec5c18bad883a323a11dd365014a49bc0da81bf033e016411d8c87182e02fc5dc80ab0d0e2eb43c5800325192ee69b282990516325c2db8c82975b49bc0da9365182e02fc0df8c87014a067c05a80ad00b218d434186870f361e2c33c86af0d32041c9dd80c506ba0d7c0b38c8302d60b1c5d68259011108ee9dc80a524de06fc0cf80590476000c5dc810705224a9211dd3b927de029493781bf033e02d405880ad00b218d4319823b02ce00bc01880c5082e041c34d87770d121c6c05582910526087c6658cd30a4a150c95e8cc8a77306d403480bf25e602e49dc8c18847706d4034823b27be06fc11d93c102d606d40cf805901561a0c5d6879b27e21abc12d81cf18314f061488287193508ee0b581bf033e016411d93b9175a02ac14882930b6e334a5d6c0a524de06d40cf80590d061a1c3cd878b0d5e1a6408380c7039e2dec9958baca77305240b281b5017e2dec20e93c1184908ee0b59365029205940da819f00b2021405c93f104b208ec05586830f361abc9dc81e5272207f29f8c0b927de029493781bf033e02c402c80890cfa19ec3c5879d0d321a1408580ab09020a441498cc919a6150c1f153efa6ca029493781b5038206fc0cf80b5015a016431a8ccf1852324405f807905224fbc05586830d0e1e6c3c586790d5e1a649dd810706ba0d7c0628003018e32a40b38bc3058e05ac995825901122e729f7d3650382324403c80ad0c6a18cc9f68cf723b2105c6758031072a10cc0b38cdd1a0e05ac01d83eb083a2e742db92e704b632a29f6c0b50c6610ac2178ceb1a0e4fae2a185b0814b02940e082e5174e31e49f4c51d18a94f9e2bd8cf6814b2e9c05a80ad0c6602949ee8c5f04ae079c61953dd974e4be493781bf18ce4cbc0a48165033e02d402c863300f20a4405586870f161c649ee8c750af632042d88525257a31bc29d8c7d045a16dc63053e5806e00e45c0932b17614f8e02c803b07ee01ba9eecba725f249bc05680590c6a18cc8ec841718de0e141ca848107a60fac63552f98c6a18cc97c40a5816a02b431a863326ca4f74052842d086a10c4916931b0b62150c9d58ce719de105c97a84190b6e00c401b8cd71942059c1fb825b02d64b9a9f0c299192d4f062bd93c0a7bb4f7438c878b0d0e)))) (q (q (ReplayFast.packedGroup 6 0x16431a863319ee476420b8ceb070a0e549db52f78c6a18cc97b843527bd4fc617682e723554ef694d86c3277a4fbe60b81bb27ab192c64853bd833e18d431983270c964ef49ea86c50f3a1a1405592f727bf10cc0dd927ca7af476467b53d5856a091a9dec42f01561a143ce86c50e520924009840aa7374d9494d819f27074f0c60f8bff19a6321c66781b726562f6405580cb0d0a1e74394939b24f1097612e91aaa4f3067c99580ab0d0e1e2c38c86350c66332c93c91d905ca33242409304974315ec99d451d814a08ec9b2929b033e02d405880590c7a14745d08cc10b764f449de825904f609fc0f2841d043e08742a082e5259202ac331868706be1e2c5ff9383277d4b269648cf3085633ea9dfcccf038a2f629dec23b26ea02d405893d718a94a6634180aa97434ef49ea825b04b208ec9d5822d277e4a645d053dd883a332a9eac23b27564d949e953bd84764eac9b293bd27a708b464a53bd847618f49b293d504fe107405a86330b62150c0e580a52536067c02c8287277a071c9e993dd06be3014603842b0cc54f76143823b275618f49b293d504fe107431981cb014a4a6c0cf80590c6a0dfc9e9835f064e198c5238a4f080a4f6e1168cf8a7ab08ec9d581cb26ca029431e80a306fe4f4c1168c0d114232529e9c23b27564aa61168cd091430d7c193893a8a3b072c11d9365014a02d431e863b0c66147421a842d08624aa4916931b0b624eac2a18ce719de107420c92f5033209fc66b816f04b60fdc450451d89a6072c052823b26ca4a6c0cf80b5016201649ea8cc10b7607249e8851d06be198c12c93d327af079410f856703fd147628e8c42a7ab134c0e593bd84764eac9de451d995e0c0428e53d1a7820a2c64353bd8476029403493bf0db6147418082fd039108ee11d93bd27a22ec463053d18b6e08ea954c6350c6610b421892a8a79732ac29d8ca0a77b08ec113822b0b6e16cc655532b8c6a18cc216843119962e468ec8cc8847708ec0e18b91174f2e9c14b829918cd2e9e640829519a52e46995823b036e070c5d380b5015a18cc5c88c81185e334c68393bd2793325c12b81e718b94ef60528c0f00ee067c02c922d01561a143ce86c50d460c9c0ef824304b248cc0aa81590006129c67d92d718b310745d24b91a65608ec0e18ba7014a18d43198b9118f2333c6058c5919220c9c9de842f086649f693e8cf6a77b316464881df014a302c03b819f015a016431a863301561a14343879d0f161b1438c82490af633dc8ec841719d60e141ca852f276f4ef466e4c59816a02b4319825703ce31525c8c23b038631645c893b7016a089c61d52df894e32925c8cc59014a2e449bb4c59886a4cac052819f015a016431a863318b205949e4929b17f22534055857b23b2105c34392df180a0e141ca878b18061c649de53c9814a4f1e9ad8bf498b308ec0db8b91279610d4995819f00b201dc0558b910d061e6c33c823b0386192c03b80b5015a18cc6438253273e096462c8b8ca76f192c63353198c96321a5c8c4352656067c02c807701561a1c3c587190d0a1e7439486830f3619e411d81b7038602b431a8633276e476420b8385072a10749e393c917222e540b79318a79301dc6358b81007605bc0454b9180ee016429783d500d60fac96b8b90a78f016460a8c2318424f1629793bca76f01dc21a864b19964e6e253840d8af61032997c57b14e94cae11d81b703862e9c05280b50c6a18cc05f80c101722fcc60f8c29185e30645bd939f083a305c61283270af6129c53a4c3f818216dc5e94ba7838a08ee11d8bcf044e2f4c11585b917d908ee2f085d5020a08ec5d3932f27360cec18b8c3ea5ef18d4319842f08664f52937c25904a530fe052822704564cac115822705d60a540cf80b500b218cc03b8c3f18324f249e581df064e0d2c37f87010f161ddc35b9325042e49bc6174c3f844e0bac0dd93b7016a4bdc1938c3b187e0de45004c3f990a4d6c61f52f78c6a4bdc4f6539b974e4e6c9e253b98af6321a9cdc0b5020a08ec9e1939b174e4b949dc53bb858a491a9dcc0a517e601dc0cf8059044e08ac60e8c1927964ee49af532f8476041405280b5265e4f0c9dd8bff25ca2fca9e1c1bb038e307a9ddc077265e0d745d3823b020a067c05a80592736089c11593c325ca0d4c60c93cb27730b949e4828f278e10d495347818f461e042e4539b999e4b94614532f86ba2e9c11d8105014a17842ea833b062e4cbc9b1939b276f089c11593d719514e6e03b82eb052a067c05a8059037648ec34d87770d92089c60c93cb058e077c193825904854e2e3c593838d3248ea9b1cc0b03762fca997c2eb27b60d0497bc4d713d52e9e11d8105014a02d405686350bc217543198bf7182a4b940dd831718ce31e45d39261094e31d48ec841718de00cc240825718be0c9c95bc34513d549861a293da974f08ec60a81bb18f24be405a810525ca319c2f085d5062e02945fb8077033e02b402c86350c662e9c62f825704a600cc12c841718ea129c4ff82c518c20304145866293ff18d44ff8349148d2e9e11d8c15037631e405a810525ca319c0528bf70c6a0c9c5d38a472473135c5224ba7816a041411d8c1525ca319c14881bb18f24be40ea8ba718c20de46324ba7814a2fdc03b819f015a016406086630b3f096412d8b8125b6) (q (ReplayFast.packedGroup 6 0x4c440a693e1038e4aac9f4451d820a2dcc988823b26ca18d431981cb037248b46438cd324f22f642408ccb0af6129c57b414b829604145b993632622029411d93652536067c02c925f0a3a02ac9f786350c6607249f583548a3b04145b9833f014a08ec9b2929b033e1a143ce86a302ae032c28e8bd8a4bf052c0828b7326c64c44052823b26ca4a6c0cf805902a6497c05592ab27df071c9dfcc870526334a955c23b26ca02940cf80ad00b218d431981c906aa0a4c5e88c910902129c9cd8c8f0d36105c3bb8385072a1c6c1e983eb1911497e31a84dd17bb1a1c3c586990d061e6c3578105067e08ec052819f00b207249248c1d17ba30860e6925f24752f760829363047602d405880ad0c6a18cc5f484a717c6105c610839517b904165b993632622029411d93652536067c02c810503864efc6438cd3052602ac342879d0e5249e49558ccaa4f3029411d936525364d8c0cf805916e64c446698c87052602ac05a80b1015a18d4319841718420e54663414b96e64c44052823b26ca4a6c02c86350c66053c0a593ef039606dc0dc922d17b2321c669848105262bdc2bd9278a7df4f840e3931127c20d540e1823b26ca18d431993e927d70a4c5e88c910902168c57b53e9a7c2070c19f823b24924d8c05293652536067c02c80ab0d0e1e2c34c8bd72736120465e53e182d62dcc19f8c1f02de2e349bf8c42988f029411d93652536091c62e8c550af6311a9ead3d5192d4f0e9b193110476029405a80b1015a18d431993bd082e30841ca8c029767305c0b68bb2a73701640844b7384764d949888b732736325a5b9d31116e64ef4052823b26ca4a6c9b1819f00b24dcc05586850f3a1b1419393e1048609649e153e1a62208ec1e2833f016a02c40ee85dd0baa4f7c10f53c3a6222dcc9de8327014a08ec9b2929b26c6067c02c937301561a243bb8701078a0cfc05a80b10bba17549e193df8b7215129e1c223058e0b941ae834aa77b08ec9b280a5276f05949d5c94d181d103e2bd840ea7430c948d5539b84764d94325937519214dce14893e096e74d8c98880a504764d9494d819f016a02c405680590c6a18cc2018417083210745b98c9719120a6461080aa96e700cc9b19311014a08ec9b2929b033e02d40588059052202ac5b98c210c963392610c6870f161c641c2803300b20fac9b983d496e7029411d936525364d8c0cf8059052202ac343878b0e3202d40588b7303764dcc9db4b73814a08ec9b2929b26c6067c02c829101561a0c3cd866f16e64e846104b7385224d8c052823b26ca4a6c02c8b73038a302c66e93ab17392dce1489363014a08ec9b2929b00b24e6c5ee8b7317924eae01d92d6a737029411d936525364d8c0cf8059052202ac343878b0d321a0c3cd866f016a02c49cd93a798064e8601d83eb00dd4e6e91d938385ca08729b1d311086610c49ba8d06a62316dc19f52f7882e323a916d3c3199e06e461448cda49232f228ed24917ad0cfe11d80a5033e02d402c86330a3a2fec19f8c9b0386071c6608bd3195216c49d58407019614946558ca107e210c4240810923a60f6219fc23b26ca147464180a517f602d431e863b064e0cfc9578cad2756101c6558ca107e210c42158ca9194a06ec20e8c1903322e140b788cc867f08ec9b2851d19060a440528bfb2536067c05a80590c6a18cc05586850f3a1a8c3628729067e32848ec8ca50026101c6568c2d8af6102a203c63327d5004e14883270022004c0ad840704910cfe052823b26ca4a6c28e8c830522067c02c80ab0d0e1e2c38c80ad0c6a18cc6168cab07e20cfc1ea8385071a4e9a19fc0b50c661494293833e985b147411d93ab195a192c9ba8ca88fd3192c654451d814a08ec9b2929b033e02d405680590c6a18cc28e87e90b624eac2928543185a0a2c97b81b7037648b405586870f161c64988822d1a0a2fb495e848119f20f6c1c28416a62308b4677522d84764d94052863d245a30146758c8b19de10b41938ce725ea107420c825b04fe335c1fb893ca45b08ec9b280a50c7a10c421593631922341467b832707e210745ce827f24594bde3f4823b27561474988522d84b624f2616c7e9047602d431985b10a8614949d5851d014a4d9494d819f00b24f0c9168c17183e30b46118c29050e070c1f88431179602ac24093a0a45b14749e187e9047602d431985b10a8614949d580a526ca4a6c0cf8059036e06e45ec93d119a2332466783f1090210c433283d88fd31474052823b26ca4a6c0cf805919824f449c1939b04764d9466093d10a3a029494d819f00b218f431987e925ee02ac916868717e6305c1bf878b064e293c38c857b27bd4bde21792f6a45b06ec28e823b19824d949e8939b0fd2029494d819f00b202ac34487770e02192c9b18c91064e0d2c17293e88fd3029411d93652536067c02c8c2f275206ec683922d01561a243bb87010fd20d2a9cdc23b26ca33049e8851d014a4a6c0cf80ad00b218d4319939b277a303c61793a9036e06ec5f78d07019648b405586850d0e1e743c586a30e32056c2538cfb23b2105c6798385072a12041e983eb19c94ef602c80a504761474660936527a24e6c94d819f277a4fbc2bd92f701561a1c3c5871927bf4bdc05680590c6a18cc325859d276e06ec61291d9082e308c1c2839507aa0fac61053b7815a) (ReplayFast.packedGroup 6 0x53c0a9824102a208ec05982ad16ee333a11dcbe9014a08ec667835b06ae0b941ae8a9f1852496c65e423b8c660c9c5bb8c91004a008412b4151829e054403b805904762e5414282a1055a0a9c61f8c872656326c05c803704b64b4c0444b95814a18d43198b9524bf020c62ac417004e02da5cac5b30b6e129c9ed8ca48477129c31a8633064e08ec0128021004e02cc12b92f68483018c1208b77199e0ab44558cbc96ef0294193833f1921090603180a50c6a18cc253823b04821474156835b06122e542d991d919f208ac63a424180c608ec2538153029e054403b80a500b218d431983c508622ddc5ca8c3f199602e401b8083082e0e14045867d0cf61e2c3ce865b0d0a005412080aa972b17742ea8633055a16cc1ad85b10612152a5bbc063014a04146478c870106299615680b684770294193823b02960cfe04082a7016d08ee19384a7029e054403b80a500b20f142188105191e2eb404180b9006e02dc045828525a504162ee85d50c6602049bc82a70b6216cc2a540a5814a041406080b904762fec5bb841d0b6e4ef211dcb950c6a29bc19f81b9016a08ec08280c114ca2f6462a832719a602e497a8ccb0af62e349b29387172a18d43198ac5084616e466383f719a1315605a823b020a03045328bd9067e06ec0dc8bdda6ca489a5ecc4070b6e32825cac1050172299497a833f037606e4060851d172a30b46258a65067e06ec11d8105018202e45ca8c2d26ca052c0dc851d064e129c2bd8105037602e45ce80c1195218cc52d84230b7233741fb8d0494cb0cfc0dd81b9036e041405c823b26ca18d43198bdd18aa489c5ec832714ea2994916857b25be497a916cd0709022fba5ecc6350c66333c5ec8cd3171a120420e922d15ed31565ee833f037606e408280b9018230fc96f925f094e315465452df98b2192c93cc41d1739497e6258cfa98ab041405c833f037602d42538b9d18aa4dfc0ea9200987f333c5c684a727b92eb66488b83094e2eb25eec33f037606dc0dc8105018208ec9b28635187e2f742db9387195230862408a6497bb0414060833f037602e45cac5b7170a32a420e92de867f041405f80b916f608ec0608c19182607940a6c275252d041611d80a5016a18d43198105029a30148ec840727790536082833f014a08ec9b2929b033e02d402c814d172a06dc0dc81bb1842497c05586850f3a1a8c362872926ea101c319863526ea4764913936317ba032c0ad832724f14d8e5f7936319a54dd65f08c8b19924d8e065832702b54c46003806e97bb2f645f18013081d2e569ba823b26ca2e5498880b5020a30841aa8293067e49246424b95a62208ec19f810524be053405293652536067c02c80ab172a49241aa93bf26c618cc31a91d9014a08ec9b2929b033e016405586850f3a1ca40a68bdd081e32e25eec0b117b94efe0828cb4a6c708ec9b28c84972b1a143ce87290d8a1a8c94d819f0c6a18cc5ca815902ae00449b183271992334c8ec840f19954d8e342879d0e52102498d4b95833e18d43199227245e2e5466492aba3b249e62068cca972b18d43198327172a29d48ec92338c964f9a917cc2f19a648cc193825902b6003c1215227a7aa321a346c68d01550536082833f014a08ec9b2929b033e02d402c86350c6605340dc81bb0a3a30840a5925f01561a143ce86a30d8a1ca49888c2323b230b45df8c4b8c9633da623cbe9094e2f8a616cd07094e2dca611ccf30c9633aa610cc2105220a4c664840719a530869b28c871916101c9b94bdd870a0f725e1d373277d05369ba814c977f004c6164b9582d6308c0b78b9526fe312a0a6c105067e029411d93652536067c02c814b24be2f740e4922706aa0a4c05586830d0e1e6c3c586af0d3205345df8be9184230a25dfc14d04764d94082814b014a2f740e4922706aa0a4c19f925f2536067c31a8633094e2efc8ec8c2525222f8a5dfc105014a08ec9b2929b033e308c9488be0829b029411d936525360cfc082925f033e01640a58bdd0392489c1aa829301561a143ce86c50c6a18cc0b5814f029a2f0c675414d829e05ac052823b26ca4a6c19f810524be067c02c814b17ba07249138355052602ac343878b0d321c64342879d0d8a18d431984a7029a47646128be302da05bc5df8b9726fe48bc12c8c46829b05340cf8be109ae4e6a913c33f047602940e49249020a02d42038cb497bb08ec19f810524be4d940a580a52536067c02c86350c66070c28e8327052202ac91386850f3a1a8c362931102aa003c1248bdd19d6341c8ec93e697bb04145ee525f8c6a18cc2db93d919d64fb49eb522782d608ec9b281050296070c28e8291064e029494d819f00b218d431980ab0d0a1e743629311244e33ac6838bc3985247640b6816f19ee2f0c5ce857b245e096412352278a3a2f76253864b16e718d431992268a3b18d43198cc9199e47642538cca82974c6c2538c90820b029411d93652536067c02c931126c604146078bf927860a4c055410596e64c4411d93650c6a18cc28e814b17ba29d408281c7190e334c93c922d8af6332a082c6350a3a052c3198bdd14ea041498883c5067e02942ee85d503920d542ce93df14e52f769ba851d020a4d8c98880a504764d9494d819f00b207241aa8bdd01560a4c95580cb17a12f76916851d17b948b628e810526c6))) (q (ReplayFast.packedGroup 6 0x49ac60e440d960e167458240cf8296029431a8633019e10342db93350a5a2e42206c0cf014a18d420684e5199d1036067814b00ee029402c86350c6606b42db8ba7191202ac342879d0e5214b4664806723b2332c32480b705361032324c6350c6602049dc886e8a5b322463386350bba175431983c50a5e153c435886d161a29cc05b829b190e0b0411f8972819f029431a80cf09ca18d431985b727b2341c219842f27ae308a067c711019d05d61628252819f16dc9f481ab00ee01642db8ba70156052c31a8633019e0f148ec81750a5a0c9c9198a748a5b019c05280d082eb06ac03b805901561a143ce87290d8a1a8c0a58bb900262dca067cba70296029431a85dd0baa153c61180cf0a5e21ac539832701a3192c11d8c90819f1a143ce86c50d4606ac0a580770c6a18cc6838b2917720c9c0ef8a7502b2056c1218a730c9248bc06480d1019e09642ca852d23562f1c0ba92931749004e0098408a7db1c5c9f5c79d0e51054e0a9815a84770a6c11d440d881a321a9f4cc790c9632029f3cc5f18d62e029f0cb8d18d6321a9efcc89055a02941ab86350c7a46ec32a8382a54302ac9508108a7bb02ac34186870f361e2c337871900de001c1e953db8c6a4f3e8dd8c1e97cf05240d08be7183e4f2e184835aa38f18d48e353c985d64f162bd89f4975f01945d753c38c6a46ec60c539f8c6a46ec60b8c6b16f54c4664b8c6b174933762ee85d50c6633725dfc6a30d8a1ca45df44078556101a963c35f149d49e6113822b279505460d5807702a12efe0d58077177d337615085b10b6a152a0a5c711029530fe145829518c122ae15392de8e2318d405284e482a3032c1759304829705440a587111156316466788cd987e233262cccdd00ee06ac62c4cdd817249e262ccd07052618cc31a91d919d610cc02c80ab0d061e6c33c8c59195210745358b9c98b318cc31a91d919ba341c67584330526016405586830f3619bc343878b0e3231646838ceb0866016463c852f26220f52455c14b0e223244041937918f24b1c4554cdd8c6618d48ec8ceb07d6106466e52c7814a0a6c97b471182a2052c6838cf70e2202fc06080b9185232a45ce926b199e31ac648857b064e4b1a97ac52715054b1e319806d14b5335e63c8d070bba17543198ceb0a9e334e2978a8298d70a6c9cf471182a2052c67b8711199e31ac466cc79119a3302635c14b187f22ac052829f19ae0d5a388c1510296341c217807700b206ac14c80ab0d0a1e7435186c50e521c449b28bbf19212e56124800f02a91c460a8814b1a0e10bc03b81ab00b20a6405586850f3a1b1463c8711192215ec19381df04911c460a58c7902a2341c21780770356016414c80ab0e2222ae1138ca88e230204341879b0cf2052c03b863305364e7c1298b9d04b24dd20a5c151014a2e540a588ab0e2231ac05c8c3f05524bda635c14b02a22e54455871119120a4c9ec81ad00ee016405586830f3619e46358cc1193629ac61f4c6b972a22ac62cc0a5053a4bda388c1ad00ee1c4414e93db0e220a7432593d90522016405586830f3619e46568c5914d7096c9ba48ab972a05444558cd314d602e461f829f27b529ae0a88b951156334c64480830c6a18cc20b8395070a0a148ec93d9035a01dc02c80ab0d0e1e2c38c92c7053e29ac635852f18a94b1e0a88c8900b2147463393c5198d334e04186350c66105c1ca8385050a47649ec81ad00ee016466980ab0172192c62c4cd38c96334a672c5270b7231f2669c6870f161c649ec805919e633941f584d707a531569aa8c6494d731bc1138ca091572e54388c6330c6a020c0528c54829718cc5ca815127b206b403b80a50e22322445593650296321c154835b06ae33049e182e506120d749358bd1182e032c2408a9f260a053c2d18a6a91571c444558cd3054a0a6c6339285844e326a669c8ab172a18d4319808304ae00cc20b4c8986aa334a455c7110c6618d45ca91d902a24f640d6807700b2325c62f8c87052e32249e192c7115532263888c87053e4efa455c699014a0d6c172928517a222ac6424711972a020c0a893d9035a01dc02c863d0c6a18cc97a8285082e00cc00f8385072a4f249b2829d02963224641803b07d603045d680ab010a1a0c13f879b0cf21c4404683b116fe141c10053c9a5ea4f2414d93cea7b7107464f53cf82a2192c640822719594f260a893cea787020c052863301722ddc5d652f582a22e5432592f4a6eb00dc04652f5810618cc9e44b95894e2e5497a8ccb05520a7c9b152f5894e05446774c4f817e030497a8c24972b05442538cfb189e323c14993d9035a01dc02c8b95015602fc0608c25194a49ac3258cca972b054425381ad014a0164343878b0d3233bc665835b06ae0b949ba8b9518e9313e25386330102095c0f38c4ea6eb089c65c836d194933be3258cfa99c3089c63c415182a216dc2d98ca9045a341266bc36d19792e56184923b188d05465ca84a702a218d4319937523b210642d98a5719c2335c1fb8cee99c30fc41f58ce098d7016421892c718d5327e06080b9170931ae02c871907aa0fac6358227193d4efe64193bd844e317a9bac2ab05424d8e652932b844e31d297bc6350c66497a97ad26b19494b7e319808116ef095c012823a91432e5c13f824184b6228211dc081016d054e001806e82a3) (q (ReplayFast.packedGroup 6 0x2f8c5d8c57b17a12ca61758106961b30bc91e8ba4958b325c2978c5e94d7004c4e8cc0f10d7192c60547e9852a317a2d1c07f029705a401180b6820b1c5433740d18026029431a863317fe321c03f92b502d1033e0d781b317d24a0c6054013814a18d4319814b002602fc06080cf01a2327c60c807d083a313c08283550b46320c2bd87e8820b0ab492d921c81a3033c00980bf1651033e06780d1020a32240a5801301722e3420e8ccb0af618d431987e980da2b1236dcc67191218d42ee85d50c66153c664852f1619033e06780d0881f047c18b40d18026030408280bf01a24f0c3f440d1802602e408280bf273e4f845ee801301724f9c05f939f020a4c44052814b081e308c03380d0881f18d42ee85d5078a14bc2a7886b01a1041600980c1014a16dc0828c9b019f0c9c009814b0c6a01b452a4013819e004c20786db06aa33042cf822726151b6e2078013019e0294034863d0c6a166c156835706b616cc97b8a6b05fa0e0c8dd86db13a129ae19d93df13a2089c97c8c7893a332942168ca8881f004c067814b0c7a18d4319840f13a24f642cf8a6b064e29d42d08d0723760dfc6178b9786be291a535c01313a24f643888cce93a3103c00980a514d6019420382ab25ee2744664842b199529ae05292bb172e33845354b97802629ac11392f8964b096c4a04a6b819e004c0528a6b18aa10b45dc49ffa4c227fa535c013019e10c43888ca8881f004c067840f27b2167c3948433085e1c4445549b986be27fa455c6350c6649f2394cc9701024de492c459fa55e32b2207c013014a22ac2cf931b085a103a2cfc431081f1c4464841059156320a009c0cf002604142078cc117cd103e0828013014a01a4156835b0b66103c17e86da881f004c2cf8bb0820b004c067814b00ee029402c86350c66054c082936527a202ac342879d0d461b1439489b9164a103c5e393d102a601dc31a83271032056c0ac800f019205ac121825904b648c43258cea881f2c944dc815300ee016400980cf020a4d949e880ab0d0a1e7439486830f3619e40a58b971912103c665841d14d62e325cbcb251372054c03b80590026033c082936527a202ac342879d0e521b14351814b014a18d4193881902b6056400780c902d6090c12c825b2462192c62c4b25820a26e4052936515ef18d427292269373004c0828633055626e457b85b10a7a4aa257bc2ab00ca27460a580a515ed26e615593650c6616c429e93d2820b004c4dc81050b3e3204388864b18f1167e1138012820b054c00980cf0b3e4f0408249b9844e319a2cfc013172e4ef20a9c1ab03424f6c5c84105829601dc02c863501561a143ce86a30d8a089c63383271032056c0ac800f02d6167c1214013819e052c05286350c662c940098105195a3304630815318aa168c641857b14ea0ca41158c99247e274458782df0bf64bba2d1c2a525bd054e6608c61195a18f431a85dd0baa18cc1e2852f0a9e2c345398153046e15ec11f8ca512e6107413f415399060a9461d41058026033c2d982ad195604145ec89b8820b029415686330b620d6c2d985dd0baa0f142a582fd1931004e06780130e221fa2009c0cf193606ac009936505562f6464181530b660fc46554013819e326c0d5814b00ee029402c8c3f01561a143ce86a30d8a1ca40828c551156004c6414105819e326c0d5814b00ee0f140828c83270e054c0ad83ef0192032c2d1522f864e0bac4f64c558c6a18cc9564be7844e31525dcd2bb19512e5e05288aa8fd3326c3f48cac82a701dc02c80cf278202ac342879d0d461a0c3cd866f046e052c9c38152919b32a42408bd28c934a3c1478c608b472f4c653811b1769033e0a580a50c6a18cc15880cf00ca4d9414e85a30c922f644668c89016e168443748cda7b248ba324c29d078a4bdc2db92c88b47033c14e80a50b4606ac5f3926b26122e422d1c0cf053a4d9403282b102960524052863d0c7618d431985a30c9249ac1ab835b06ba0b941848bd906aa233497b80b700fa21bc0cc857b0f9630940b78b96919b029460b8bd1019602dc54f807d02de2e0a324c5a3019e0a749b280650562052c0528bd90c924aac57b88cc8c93322497b8649016d2bde31a93b8919b4c6464b45a3819e0a740a580a50c6a2ee41ad82e50b6e0d5457b85a309ca233257bcbb9019e029414e835b06124d940a5807700b22f4497b829317c602ac20793eb0d09168e03b86350c66032c2408af70b464c125dcc0cf053a4d940a58077014a01642db8bc301561a143ce8729265e01dc02c80cf26ca0a742db8bc3015601940a580a50c6a2ee49dcc327103202da997cc8719124bdc2078cca97731a143ce8729019e0a749b2814b00ee029497b8bb9191d19263248ccaa5574d94917c14b014a33ae31a84e5196b18d43198ceb1922341c8ec8327265e33da62cc4e5029601dc6838c9118b233dc207c38d081d30762408108978f33249558c8897730e342044b91835606b4667486da57633da067c0cf053e02941ab836d130e052c31a863310da4bdc2db80b718ea0d54040886f0af6317a436c0cf029616dc1aa829f014a0d5c1b689870c6a18cc4368cb523b232e405b808110de15ec642486d819e0a7c052835706da261c0a586350bba17541e28cdd06aa153c297886d016d2dce2f591a09653029414f835706da) (ReplayFast.packedGroup 6 0x18d432e872999f6192c394465d8c6a1394193865d0af6192c66b465d8baa17742a78cf31a0e129c2dc865c8fd34eac3614711824632e232ec635064e192c5398c810a56342a324c0130c6a18cc5a68b5b16da0c9c2bd8a75257646fa20bc12319790f862db8af682cb010c03180708297052c148828f18cd052e3f48c8681a332e4052c4a71979004e0a580d100260294586414b81a221ac009c0a50c6a18cc0098083082d004e06880a50c6a18cc1f0807f02d200bc959863507c201fc0528169003600bc941814b01a2004c0b2871106aa217c324923d24ee028c0fe8b7e8c93192400981650cba15ec92b471181a202949418635055a0d5c1ad92e506ba0b94272863500fe02940b480c524ce05ac94186490e222a7c0d88c288e232f2c0d38be88c93192459480a501a21c44324c6490106029431a8633082f105c1f049d183b20e0a324c0d10c920294154806514d62742594c0a501a22c3615485a293a30344324886b814a1c46154835b05fa004c5fe464981a217842ea86490e224a0c5da86bf8d7e4ed41b683128e23030405f80d100264df45f9464981a2029431a85e10baa18cc388828506ae0d6c1ae82e510d601fc941926702d24b94189816b005e03141b682570c922f9a435c0d1014a0a141ab801317ee0a2499e8bfa8e231c44068801302ca21ac2d0835490d718d41f0807f014a05a40118a6501a11c460098165029603441f08711054a0ab442f8355277e15ec99547118c6a01fc0528169018a00bc933816b2506034402c863306ae0d6c972825706ba0b945f3807901561a0c343879b0f161abc34c81cd020e2f2a1f0c9d10297034400980a50bc2175414f835706b60db49a3831281a3004c05286350c66052c5ff807f02d200c499d801302964d2c5ff863500fe02940b480c5004600bc0688bb502ca01ec1f08c6726ca321c4a6857b19120aac35c859f0362068c9e78cce8b3f01642cf80aa8d7310ac2038cc88b3f0164343878b0d324e0c08343e181a24a140a5c0d10026029431a814b07c24d944a6859f187618cc31a91d90106004c0528c230c6618d404180a50d72105c00980a500b218d45fd8bc92536303c060843301561a1c3c58719238e0e141ca8c0307d60f4c240936a8d73004c02c928317f64a6c60780c1086602ac341879b0cde471c1ca93a68b3f0194155927e87c303441f0814a882f05a4018841687c3004c05291c70062488c9bb414b8296167c9b28c0b0c6a01fc052816900621ae41f0871119cd1ca62728cf68e2301941ee43e18296167c9b28c0b0c6a01fc052816900620344009816510be1ae4009816526ca01941f0857b07ba322a1f0c06519e608b4685854107c1167e00980a50c6a30ec06886b90b3e4cac62a459f82962e9c06889d10e2208dc435859f085e1ca2435d33104b201ec31a807f014a05a4062926702d62ed4941805901561a0c343879b0f1619e434c886b044e4f940448b8104de30ca435c05917a62ca4630471197b21c4458646b98296034400981650d724d946059283176a2f1c31a80a526e613844354ba186be0732435cc0b0c6a01fc0528169018a4a0c1e292c90026059402c886b00f602ac343878b0d3223345d0857b245a04225d0c059183a3242466cbb117dd21ae02c8c8f17c633dc03c84812541217e6528c830af632b235ccc590c6a0294272814b174e034435c807f25062ed431a80a502d203141e292c900b2217c05586870f161a645d0814b01a22e9c35c92830c6a01fc0528169018a2ed41e292c9044e21aa42fc5d5078a17742a7807b19f62f8c67b92e30902217a435cca526ae2f4c466807b26091ae60098c0f00261c44435414b802602940a586b900ca0aac2038c0514d701fc05b46b981a2052c4e8807f014a18d40b48023006229ac6308c6f07ca14ec35c4a6b81a2052c4e8807f014a18d40b480230062089c0688ca124f20f924e8c01326ed052e052863513a201fc0b4802302960aac05b414b93a231640688bb502960a9c535936298b3004c0528c4f8c6a30ee27280ce976b029405f80c12562327a535c38d085601ec61f863500fe02940b480c52506016405586850d0e1e743c586570d324efc5358ba1979e4c040844a6b8c6a01fc052816901aa031402c81df002a00e41138bb4829718d403f80a502952746068801317f6004c11685b3181925369e093d1190503460098165014a18d431985b7129a2ffc644807f02d200c45d0894d01a20a6c643494d8b6e02944e89365053a168c4a649d18026029431a863313a229ac04191d91847105c602803102d129ae4e885b7174e029431a8a6b0b46139414d8013019e2c345ec88ab8c9622aa5ecc63500fe02940b480c52506004c0b2805900f610bc2bd8c5f17a20bac083869b0eee1a2405580bf0172305c91e8b82961b004c067863500fe02940b480c52506016464b8d0717b201e49ec869b0eee1a2458680aa94d7004c0528c051816019c11d49d1814a18d427285b70026029431a863314d6020c20b803124462742535c5b7078a2e9c0098165014a4b2453585a305364f5403c92330c6a01fc0528169018a4a0c00980cf17de48b464082eb260a2c3605f80b91619168e31a85a29817004c9db4be797a22a7c60b494d802605940528c0f25ee25325eec2eb253d2f6602c8bef165232025e3c1af17de))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc0d580770c7609fc0cc85b3145e0c9c3248243182a09045c0424380ba077c121821704520bac5f6424383be017435d86b70ea21e2c34586c70492090c202825b261a02aa324c5e10baa0c5c6308c1926ae19245c24a2f9906317c1148c94937318f413f8013168a26e45a344178c7a052c1bf8a83082e31e42538a9e8e53052c009872916b628bc594c135197128be6478327194a18f431a837f184a0d7c2728635148e48e467b48a1991e329431e88a08e53052c5948b7b145e1ca431a91bb094e2e4609a8cbc970718f409a837a945f18d48dd814b002605948df811f02e91f76193814b187e06ac03b863d0c6a18cc13f8b25145e096c05e89410fba251c253840518f202ac0ef93ae964b004c31a91bf164a2cb2469c6352376004c5a388d319512dee31a91bb16ef3244253817500264baa594c14b0c7a18d41bf8b2918be318460a832706be291c25392fe965318d427284169373004c59d82411659233e34480aa882f017431e814b06fe30fc0d580770c662a0c46789b9064e2c3454f84a718520d7c0618a4f080a02ac34487770e024a9420b8ac4953f18f41bf85e10baa2a7a586c5e10baa32a457bc4a7153f05d454f89fe9373021431e837f0bc217546418c17175a26e40ba8a9f82460c5a467c63d0c7609fc0cc8a9f064e233c57b84a7185209045ce4af78c6a291c4a0835f04b62dea467c63518322e14654816f094e233a54fc63519062e0c60b8c9102de0d7c25388da9507004c31a8b45168e2cec8df8327172d28be5ce88d3894e1ca609a81758c7a17842ea830f06f627fa0a5c14b0b6e4f1c3f4414b82ea052c0588013169a01c40238c428e23004c5a68135195d05d60a580b5015a004c2f085d50c6616dc0ba8b5b18ea1c4418b8be305d6234c647872904ad234e67d85dd0baa18cc19389f50b3a27cc455c5b90a8d1c460ba80130e222d6a0bac14b016a02b4319817526b6095c413c7290db7004c59f41c981764b5a0bac14b02ea06ec2f085d50db60c5c2db80b1104e48940e4486b80ba4eca0e4c5e10baa0c5c413863d0c7618cc0cc81c9064e21ac2bd933911a6293c9b3866090d732046178ba517de0bac324c16f1171072631a8633192e2c8c62f8b8317a2305c175816f118222e429688c882eb17842ea86db062e16dc0ba83c5029602d405686330392192412b87290cb919269ea832715ee192236dc5b702ea0f140a580b5015a18cc0db81c50cba4b3c435801d0086095c36d486b816201c236dc63527aa0c9c36d8cb50c96233c4358c2e8db718cc2538c2d18522e742bd816f11a5192631a863313ea27b42bd8c2c821b0bac065829500ba18d419381df13da085c26b810d0d7505d60a58cdd02ea332c64486490af6321c9ad8c428c9317546338cdd191233242978013169a17742a7863d0c7618cc36d8a83094e053c6678915195e06ec323c12f032d05d62ea814b19ba17742a780b5015a17843198175029633742ea85dd0a9e18f431d85e1153e0c5c32381bb161a19249ad8c6b033222ac61982eb179922ae4558a2f19ca31ba517c8ab0b724bea455c63513e628bc0a788c68c9317542ee854f0c6619242dc88ab18de317c63e83270af64bd2586c5d50bba153c31e863b0c6a32045f78cf30b720bac685852b13e628bc9d4814f18d6066446346478bc2175454f8317029633740e485b90c8e2b140eb89fe953f17540a58cdd0c7a17840db81c50cba048c187837d014a27fa0bacc7519f64b8c54f831717c60bac4f983270682323c0ba8a04953f071462548ab85d622ac1938bd08c9318cc3248a23864e4f12413c013168a0c9c4134729804a1a7600e80708297052c319808105362dda323c5d50bba153c31a8647190231bc63c8c7d094e149c51746478c6a191c5178a2325f648b467946478c66129c25484a31a0e2c9c97d8a3f13e615e42ba8325864a191c8d5465d80262db428ec64b16c90f86969808c8297052c1f08c4f17fd0f8695d8b908297004c31a814b0b6e1fa41f0865d0d3a2d346658c890af632bc09a84e500262d341e280670c6a18cc28e8071008a010c965866112091a7631a8a9f0e5104363a8869d02192a7e19385e10baa0c5c31a8633153e2c3453a88cd0af60bac6404b0d953e18d42728ac495ef2b1465a89ff0c960de46614ac5894e311c1758c78953f0c9c31a863313da27d4253857b246919761f085b70fd2175400985dd0c66153c32e8b4d1996319c6648c8900c214bc2bd86db1506053c48a92cb00e119762ea85b70bba153c1f087e90bc2052c18b83270cba31d45f18cfb25c60bac4f9465d87c216dc32e87e894e722e41a288ca915718cc1758be117de23346694827802618cc5a18b3527922db2324cc97164618d42ee85d50c66322c2a78ac513e628bc51f852d864a12a425186470af215d48d541658bc2175418b80130c6a2d0c59a8b4d237e48ba0a5c3e10b6e1fa4324811d07c216dc3f4852d25760f14324814b0c6a18cc4138ccb183e1474644857b259e0594482816f1719209e95d83c50fd24a6c53988ab064e4aec31a8633085e15ec4138a75094e2efc614879d0d0a02ac05d8165173929ce19392bb078a18d46178c2d259e0594467886b82de2e92296c649023a17542ee854f0c9218f431d863310d6332c6338cc9191214b4297857b1506053c966891490d7) (q (ReplayFast.packedGroup 6 0x96c9988b4480e3101c03880490026128c5a64071880e019402481d100262d6c121807083a3101c024810d26ca2534251807b2506004c5a392f3166a2cec02d81af06be13940e08b65085a02ac341879b0d5e0742272c01325062cd402d807b0c6a499c0b581cd0d6a1ddc34480ab085a13945b244078092004c2968049002616842038b5a8b43012408692830bc2175418b863d06fe101c4ff8149138e101403d8c3f250605d403f80130c6a2d0c5a392f3166a2cec17581af06be02ac34186870f361e2c35786990a3a2cc406a934302cd14760638106821b043414e80490a3a06d42d1451d821a012428e8ccb195e004c5a6806526ca321c0a4934b053a04ec66685b70b423224667857b18111476086851d0092128e12184a28a3b043414e80650092004c2db8b6d0a3a168603f81c1016d0436024807f0c6a04340da8169005e168432ec63327111686024810d250617842ea83170c6a01fc0da8169003605244e385a1237a191a120c24117ad191e0098b4a8b4304d40098b5b0af32d142bd85b716d914b62038b4c881f32142bd8cc2821b012494185e10baa0c5c0868407a37a090e022807f0c7a18ec31a936884830bac632417580b601745e7410d8292271c0098b5b0b6e2db42bd8b4526b62cfa024c10d26ca012460387e9080e3014215817504864d9494d8bff17e606942038c0500be2fe41488bfb018602ac341879b0d5e0d7c0e84175809204349b280d18b6e1fa2024c0d1195e03440ba804881a30124120840f026a04742f085d5062227fc98480d0881f0124120840f170509061208327081e01240869365002618f431a8b470a5a15e43238a47056a25045a5827b03ca1682323c013238915e6086863d06f6168400e93650af201f4032863d055616840f2827b0136075405b45a18026101c5aa82ab00ca18d410e830126122cd48df8c2116c915e60098b470c7a18d413f91bb164914b60098b6d26120c921eec1b7016d0906086804900264d945a2813519090126086936525360194009863d0c660f740248b4d1996326c6438241191215ec0388045008e010c965827b16fe198445442419936307c06181a100262d349b2894d0c660aac20386b91992017c1c680ab0d0e1e2c38c85b10b66149466883d507d248a466340498c7a0f741bf810d26ca0194009804904822d6a251c06500e1105e0f28202809304341ee863d06fe105c03280710c76010c0248428882f4d940098b45168e2cec4dc8327082e0d7c2038b550b662da42118a4107d22d421eec10d00ca004c2ee85d5053a16dc20783dd1699103e2db810d053a019400985dd0baa103c5ad83dd87ba16e4251440f821a16dc207806507ba0a742dc852c87bb01c400f83dc8a5b01942ee85d50947151434e821e881f4d945e1829d00ca004c5b68b45085e15ec5df879d0eea16a4292821f03ca2cfa121cbfd002604d459b4165810246a2086c10d00262cdc9448bf4821b0434388816482eb004c09a8b4c82cb04340a58ccb00ee307c0d08165266a32bc64d8c1f0186319c02e828901561a143ce86c51912004c5a68061048601c4643801902e9090e1448013169a18f431d81df0af6091412c825b171a191c968417580c218f4319928900e20074021828304a905966338c9b0b6608a4668410d8c6a05948dd8165021a004c121410d821a05940a5801302ea2e445b241758bc217542538175081e27fa192c0130a3904360a5863d06f604340b281350cb90596086814b187e06ac03b863d0bc21754319837f0d1602b405a816518ea329467d8c2500ba0d7c0618cef19ee071418b8be326820bac4f283270b42323c937866282cb1a2c05a80ad0c7a052c1bf810d0c6614b40e2870104a6095c35d826f182609642f085d5062e27fc25184a9187e06ac03b816506be030c9a0840518ba15e42ba872916422f3c9f883248e530174331432593fe128c254832526811c062f085d5062e18f41bf8c3f0c661ca43808c15182e30bc5e582eb14451c064ff84a3095206ac03b835f01864d0420288cd00b602ac34487770e021f742bd85790aea2c8c62f82eb02a2279430293a08fbb06ac6408c9705d64a92394c63310be4e1c9d8452d8c7a052c1bf80130a5a2c345a3468b821a1a2c677886c8d17052c39492bb0a590c962bc8575064a2792296c14b021a14b491b865c8a5b18f41bf863b033219742968c2f0c9630a2296c6350c660d7c3ee868b164e2e740b788db119614b447147dd8c6a341c5d284a702de236a394c63d06fe004c5a3868b17711aee040863d0c6649cc129468b8bc2175457b464980fa02da20bc0130c662db45a28b3b0af60c9c963424396522d6a086c14b0c66043404082a704ae079c012801d02ca01c4009931316850596012801d002601c45a3410d8356052c2f085d50c661ca405a85b10a4a059463a8c8f048606dc0dd831717c6043467b424380262d6c058863d06fe09066129225114105963198729016a16c42f085d5048206dc0dd83170486105c1938165026e47ac0eb89ff094e2b1467f89f7231627aa20bc0b1002648945a2424382962ddc3ee88d284831ca4058814b0c7a17842ea837f082e071418b824104860c9c912801316862d1c59d8b3506be0bac4f242438b6628ba120c63d02960dfc2f085d50e5218cc05a85b1082e071418b89ff0a4a) (ReplayFast.packedGroup 6 0x1d4434084e500060222344c6890d2b048c7e3468983be0a2c34484e501921a2e09181171e0d1a2609181170d0f402c0b68f0689cb01e40d5832709ca055233dc12321210b9e03c86b50d621ddc3ce86c90d462e52055c0ab05ce427487a8fcd21aa0a2403b81df09b2403c06192371d36096c0b782450d961d443408089007a3c3409791208cc34a2482c44d9826a4482173c2e71f82421c8648f6700ee0c9c14a81df0cc10b9e17384d90cf63ef47b08e85017a12947fe835f02de1a160d5825d152e073233dc28b00f2077c33d8f391c8606ac19380bd04b6092436587510d021aa47b781351e8205bc044800302a919ee0ef807905161a0c33d8e511f3602f412d835f048a1b143ce86d905791a0e176867b83be01e414583270cc309242f0c6c70b9b1e2c34c825c89b30a2c83c8fb71eb239f403c81ab064e032c12d82470d961d44354815502de05cc7fc81291dd10b9e0e882e71f7a3d840d5828b04ba1a543cd86af0dae12947fe80c306be07340b5938125a1129609a90cc85cf0b9c79c82ed094a030c7cd44a585d606bc0ef828b05da3e6c1af84d90f1612947e344d980f21acc36381cd048a05ac12c92d0894b017434c851d080b04bc76242ed826a3f1a173c1df00f20a2c0d5832704921b1c362878b0f3a1a6435886fd05ce030c17682eb05764a92176cf6f026a3d02173c1ab04ba3dbc09a8f4106be07340b6812f1d6909760d5805d05d648ea0e8d0791f6e3d6403c8327035607440618ff9026e42e412e80c31ff23d64065832700f20a2c123840f057205ac9cc813501490976065805b0d8e1b2c3c587510d321aa4084815b08ee127425141d19eb2016c0d59079064e0a2c0e8816b25a2103c12c86c70d8a1e2c3ce86990db248ec05281351ff20d7c15e41d19eb2032c02d81ab064e01e40aa86a50d461e2c3ce86990d6248ec052813517423fe2055c5a10156074484390791b663edc7ac828b00f20c9c02c80c10356032c10b82ed05ce10140ad8155093a130c12e84dd21750976065807918e212942038249048e078c12e44a3a37642ea207c07900fa091c12c92db204d101e36386c50f161e7434c868509b20422202c32700f20a2c35387770d92092412381dd04b24a5c8134217835601641938079051648ec34d86990eee1e2c36486ff048e0ad495241d183a2103c14a805d00ee06ac10b832703be092436386c50d961e2c3ce87510d321bf435492a507a2101491d8f66880b12742e643d1835601dc0ad840501963d9a10bc5a3219102ae2d080ab014a074484390791b663edc73e828b00f20c9c060803704b6091c36587510d0202240b781731ff204ac77440ab894616842038077035602ac84390791b663d6473e828b064e016412d824727161b1a055c1ab00ee017414a85e11ba643247b38e8f064e077c06580b9006e092436386c50f161e7432d86b70d0a005410b80ab070a0f44292910507cb019c1f245e1852a06ac03b849d0b460c9c0ef82490d8a1e7437e92a50b9b089c15d835f1aba362c0a8c1512376383a2d1c2271b89136626a80aa82a30a5426c84d702a1168684e90f50af3089c6f74407880e128e7db840f9aea089c7e04407881e01dc0d58407035601dc14a84a321923d9c19381df0196056c272c2430491128e14a84a306ba089c272452d8376138a272c1ab00ee37146ae8327254a032c381815a894710141138dc5064e2792202c295035601dc11382b51b8a357419380cb0809103e2078fb705d63ce2207c07703560744203d08720f23d6473e828b064e032c12d840582b6091c121c8b70d4d07461758f67044e3572086d0ed01a3089c6f040a5a1220bac7b74071809217842ea807125061afa038c04900e20d4c9dd80d10d86012414f807126be18d43198b0700920d6c0e380a481a301c4024935f021a3212038c049053e17842ea80710626070c1ab93bb00e2034402485d50bc20c4c4c38049038605d614f864881a301242ea85e100e20c4c0e192bb01a218f431d804924d606640e8829f0baa1784038831303860d5c31a824302ea101461441758c7a18ec0cc863502ea101625387cb022e19820bacc9102ea2e72121c0490baa178403883130386261c92142418e0a1cba0e8c0710c8d05d60b782c50f861ef2038c049053e0db41ab80ad02ea012414f836d06ae02c4038922500920a7c1b682c70c7a4a24140407180e2012414f836d06ae071c9358013237e07440099201167d07460098b3b0d8618f431d86350c660664596816f120901c6024829f06da0d5c056807102eb4d6c413865c82d346f436d40cf8f361a82038c049053e0db41ab926b00e2071c067810d8af616dc1aa40cf8c7a18ec31a8bf91922129c09781971766240a038c0130af101261218cb90092090c657404980924a0c1218071036a05242f085d50622271c06793650c6a01fc0b48023005e0874155840e819f01240a485e10baa4a0c1218311138e043431e837b13fe101403881d10c6a01fc0da8169018a48f403d85cd02ea090461f91bb026e033c3178bd7020e1a6c3bb86890156101c05e8b88880f32a46538477231a28aa121c10d0092004c038813516b62d340e8c07b036a499c0be816b247a4a0c0098635168e2cd498a8b2d16620a2c02d81af007a0744044867b0f3a1a14055842d23762d920e8c01304b2))) (q (ReplayFast.packedGroup 6 0x5cc18a40ab881e07440a880ab21aa43342d18e851ffa3ef415e857982463d8215ec16f017a0d7c34240ab82a20744144840f03be15e496c86d901563f347cd8e5106be02ec12d82bc8157074405582e503be0a242078579044e1b249e681510b421a64091900b0d96448234cc69d1bdd16860e880ab05ca077c144840f0af21b1c11386c9279a4a8c0a8830d0d321a742d046998e3a1a644f28f788d3302f412d8699025e1a6a38ece5d1d361b2e1af89ea8af309142bc825b1ca105460e88151044e433409a8dc48d0719c41e8d2e1011505460e8840f01560b940a883d1044e3f1c09a8d7487a3077c14485790d924f3411383d1023a37ba1e8c22703be27ac15a82bb023a3494086869902561b4a0a8c1d1081e02ac172830d02a23f3479c86830d7105460ef82890af21b2494593cd044e054426c8dee82a3089c19389eb057604d46ae83d1093a05422bcc249048a0c9c12d8e9a881f074405582e5081e43d47e090c905220c9c0ef82490d8e1b24951928b21da15e480186a11dfa279408c8f668af30b9487a8fc121da047c86483270522077c12486c7254627947b3440fa46e07442d181d1246e02ac207857903be0a2417282271b1635d41af832713d6092496c86fc881f15e4172840f023e0432344c4d10cf7062c322440f83be0a241138d751aba0c9c12486c72546279218ac0c909c90c3618685db06290d2e38e83d483a302ac1728fb7213a41e48438327052206ac0e88e7d0d96096c12386c9279a27ac1af8ff9042f04ac84841d19f6e42740d5907905220c9c84380ab05ca07446d982171ff20d7c1a586fd25b20924007939902d6103a10bcfb7042e1a247ac41d1a13a421c33d81d08b3f01942cf46a783421a9a203c1b1080d1e9e0d69290801301ec004469985221a621f0c07507c11e9614b932489cb0a4427247a380f21eb23cec05f262d1e6e21692bc8f2701d4973451d834614723c5c067016d1e260d1939a8f0701d49ba477d802646fa3bdc05103f91de6660935480df0164037450f8bda143a288c5ed0a21055603b8154811b01d4046409180ea0242122c0790489055e03b815682b701dc0ad43d780be0f5a1eac05f07a9022603a8088881701ec20543d380be0f4a1edc05f07b50f6602f83d882b301dc0ac410980b60422085c05b0215041e02d8106881301ec204408b80ea022a047c075011d0b862f882e085c717c4171445d8bde117222dc5ef08b511662f7845885bf17c416f424980f2092230ec5eb0c3918862f5862088af17bc22b424780f2091a289c5ed0a25142e2f6850a8a1b17b428647778f261e0a39dc7930e751bb63c986ec8eb31e4c3ac47538f461e22367c7a30d9d196e3c5865a8d271e2c34947278f364a62329c79b0ca51c3e3cd87268e1b1c3c38646fb8e1e1bea373c70f0dcd1b5638786d48d831c3c360473d8ea61cf239ac7530e691c963a987248d5b1d4c35647718efa1dc23b3c77d0ecd1c8e3be87228eb71df43ad465f8f5e197a3b5c7af0ed51d863d787608e0b1c143bd47438e0a1d0a3a8c7510ef11d3e3bb874e8e831ddc3a046b58eee1ad22ccc79d0b31195e3ce86568e271e7438946398f5618e23d0c7a90c711e263d086388f0f1e9c31c47858f4a18e22e4c7890b911dfe3c385c88ee71e142e4465f8efe17222ccc7730b31005632f80148cb7196c00a46578cae0052329c653002927ae19381ab05220d2a4f2c0cb00b64932350c1a10d4126e60329370930f17c499b494d8102478a482c08123b5147e2fa851e843b019410e458b8c66162a112c065044908860328220843f019410f422380ca088a12bc08104ad093e040824e84a3020412842538102094a46dc081234d095604082548c5717cc315446b8bee11aa25bc635096d163e319858e897318d425c44bb8c6a12ea25ac6350969044e0318112813701f404d45238bea148a290c5f50a4111c62fb847088db17dc23644698bee11a2237c5f708dd1636319858c8b2318cc2c845898c661622316c5f30c5918be2f9862e91a701fc8cc416380fe058a0b0c07f02c1059e03f8166897b18d425e43e380ce0f8a038c40300e11976040865c919b004c98148b78c1e47aa450c39b239121b6032919090bf004c5b6482780262d923f4c01316c11f760098b5a8f97004c5aa47c380262d423dec013168d1dd60098b448e5f004c5a1472980262cea38cc01316691c460098b308e07004c596470180262cda37fc013169906560098b68815702ac0ca909d21ea15e409191208d3b0a2c6c5869d1a491b5e12c81fc8da734fc0b98d248d9701e473e8ee904b603240b98247048605520cac0ab032a3f0484390c900ee06ac193829503be092436587510d5243b408f90030d42046477e46a180ee03240b68154832b065435086c58b4641e2361c50100691afe37186b78efa1b4a350c19501561a8435f86b70d73089c6ba46b78d721adc08c810c8d7f0a2c6d98fb71ff203040d5832706be1a9c774811921211ae614581df019213940b682271b151ade1138d3e8d4f05b417381cc8d43065405586a1023e0342351c33304f51a860558689823e42420cac0ab032a048c8764195815619ec34486a08327065432181928d43048c8664689823a1a2234ec0bd04b605bc34c469b8d3605bc0b68e348d3739740b98ed28d3301e419382490d96) (q (ReplayFast.packedGroup 6 0x4dfc81349ff838e0d423d5c063038602da35cc3270522033c98e8699001e09220eecaf726fd05360ee814d204d1a6619381ab02a9194e13b864483a33edc047923703a23fe48488e7d017605bc0d090790ca642741b6829f058e0964097813b02463ba485c8f59019200f454b80892176071c54146538ca604bc774465382e603241488327035605440aa81dd0d52409c93880470dae091a2d1c29f038e02da26ad37f24020da48d643c7838e2992055c38707a5023e055808f21d90bfe0e1806314c90af60e7808b25c21ac2047c0ab011e43320f1c4f50b1d0346349867c811f02ac7e381e303be0a24068825b048a49c434080bd057a05bc04740d181563a5c0f180ab246e0342086c1171edd02ae055810d05fe421c7e090c91d1e0a3c0ef85a3200605bc05d904109aa374c01b840504b20f1c77e822b03fe444428d813321fa44341fa869900dd0f1e14781df02de00dc05d81a100ee017419d80c904860ca407786530e4e0e1434c83c700dd1a6605d868289ab04bc7478fc1200605bc05d8efd007a421c14781a103be0324121832900ee017419d80ef2502033c393815709aa04240918f6689ab127426a9221221d168e7e08e8f026a374c2d1812b1df9168e0b980c9006e02e408f81391ece44340d485a30cfa022a2d1c6730d264a8c3d5806e880b00dc05c89fe85ff04340f182ff0d321ae41448fbd1ca2077c20280c302ee00f42d14699844e1a62362c2cd06551a6634c86c51b892cb64c391f306551b1694490348d330a240ef80c30d8a1a645964b3b848a49c4340808e966f133423546c58186349434cc25b02de1a1412245a384b627fa17fc1e305fe3e6c09a86b885ff078c15e8ffd026a168a0f1cfb703c641e2086c0ab067601f491b87dd021a421c7e090c91ba601740ef828f00ee1a6480181a1017e1b1417f8f6700c6070c08c8efd019205b4121832901de1c9c3298385016e0ab48898433166d0f3e019820285ff032c05f81a100ee0bfc037866f25021c9c3298109070a0f3c59bd1c922090bfe03b81a1019602fc19d82ff221a04cc77e816d04860ca407787270ca60e141e3d1c9078e4412077c68f0d5e03bc0e68a2f85be4844384836085ff0fd417f46c580760bfa34ccca303720dbc34c90408d4f04248e8801485ff108c87e410da46e1b1491b87dd01560a1c517805d03be089c1148da116b235d470882bd021a030c17f84250d4e2cdc12246a7809a1a9a59bcd75009a2d643ee838b013605ac342438b84f2191217fc2871aea34fc0b680c31b4201341c58d5d05fe1a141228259013610940cb8335064215b40ff438b850e05b40d080c904860ca40618b5700f21a1412282b5039a108c3598dfb0d264a8c020810913ca196c306838a966b0b941904b318be6191254bc477039e2a5c0844b2982124a043474a2f83c63eda3d6d2891f5110f6944904c87170e2c21e46d988a603c2353c2590d4d1a160d087ac857b078c0ef82870156089c34282bd1cba362c805825b017a09149388681025e1b6215ec22703be0af41438a2f1d2e3c1c12d80bd02e600f44ff4a2f850e2ca412292710d0228bc05e8d25165b4a247364a2f826a28ba594c25b026a3492342c227021a48dc6c5410d8d0a48dc0864685826a1a12593c02503f91a6634e869903b51a161138b590fba1a12121c15504860922586c4cd0c892bde0c6869d0c8910f6077843d01e12b165de8644887b261c21e865f0db9291e65b86448db3397434d86d91da528be69286d30db234fa3d7c03d02e6022236cc03d01111a760268279047b062c04d41e381561a747fc87af1b6642440618c71050e0cec0f18e7d148e096c0b78037023202247ac8679145e1b620f1c7af1b6608b485e9027018631d46398287009a078c12c82b5047a3ba4353c09b031e0644322423d80b2068403c816d019200e435381cd047a1acc35786530ce61a4c1c2806f01e20e9c22790a90d97146c1e141e3a1220cec0f18ee902323d6436586d9826642e2365cc71145e19bc36c86cb00dd078e8138ac5212201640d08c7100f2032457b90b9024e18a47ac8b0d164e4a04067931d0e4e27943c486a102ae091430683cb09aa110419481e3090a1cf43bf4b2780720324592c68f164703c4590c44f09352c3601c81a100de19bc33a92810d6a1ea40e6835d06412bde02681a124ba4c7412281dd0db200e4064806f0ce2493c10180f10a36114c8544ac582d62b12517d281145e2792562c04d18ea31cc04d8279153f10943224005811200141224a838196068433e867f25461ad408381cd05ca0d741a84a47818639f412d816f03423ba401e879381121e4c33f46cb80761b2a517c0cb25024c743c48247048a1834239832903c60bcc33585c894470e4c1e149ff81124c9c12247afa512409a3d6c6c90f271ad40e7469d8d3a39f412d80bd03a236cc01b9091023e04ac09c8f591dd242e40d480cb02e602243c9867d0d264a8c3d5c0f1091604223d4c2e505fe27947ac471d8c721c341b146d987ea1b2e21190a887330e641cb85e88d3b02ac63a8c7321221a1634486848d330634322468586de16860dc81da881f1ba436e41d1826a4242055c1d1081e02ac87a8fc121923a3c148832703be092493886810b42400c0b780bb09ca000c04545a1a1ea077c0a88efd057b04a4095810c82a3) (ReplayFast.packedGroup 6 0x3a5a0a5c08f014a000c04f814d01ce085c0a581d11bc2027c073821709aa05ac08b857883a3074413b812f16b22a7a10bc3dd0bc237820a6c0a503be000c04f814d05ce085c91b83150192139474d80bb201d0c5676980bb1c69085e0528003013e053410b80a503be000c04f814d026a0b9e6f783151a7d05360ef8405029a0c9c12486c72546097417383d102461a1a202c16b080a17842bc811d1bc115e60ef85790b99178608f81350b9b077c6f78d5d064e09749a882488af33a5c9688259048a1b1c89085cd1edd0f4669f816d1b150b9e7a0816d1d690536786816d201d000e00180a5029a023c11585b921bd05360018fbd011e37140a690cd053e0db4091812f246e0b1c7b08ef31d0a04d412c81a9007a05cc3c98ffc829b000c6e280a521aa43347de812f246e3bcc742803d02e60f4434b825d0af1000e052808f029a000c14781df05ce08ac2f085b9228517861b6829f058e096412292710d021e0c176c5b91d510b9e14f801305ce0da41b68cb7209a46b49bf42e78456062690084d880070534001808f014a05d611585b91fb105461b9864480070534052822b011e063404780a5029a08ac0c4828f03be0c9c12486c70d9249c4951928b0d0209740a8817505ce0bb434c80030232022c74b42ed82321a2c74b42e79c863d0401b82e682eb1a6c34c80030192022c71a4151814a0a3c0ef832704921b1c951825d011e0534115818902a204540958f6e82a3054408f81751d2d054672181511d6906260c4818d8b72457a0c4c013051e077c19382490d8e1b24951928b04ba0bb40c4818d0d32032420384d926fe06440c78119148d13662dc906c880f16e478f418d82d64dfc8268fe902da046476d41898026101c0b5818d03161a6406481891589101e9bf811f20990bb62dc8f8c85cf05bc045417582a23c1a0a6c0a5011e05340ba8d7509b2178414f828f03be01e402e8407058e096412286c725b24a8c9c782ed0c923f5c0e382e71f363b14342c35105ca1472324c4350b6e3f6a2f0c1a3087b0bb47cd440786da3f1a0bac175080e35749d68de0880f378414f828f03be0db421e8d250cc2362c0b78406887b0db414f828f03be19846c5843d080f1a14203443d8cc22d643ee81d104ee2a7a203c649058d05d60ba8407051e077c2f0843c8d2b13d48f0468b82de402a2f0c085053e0db409782c70d36096459d4407826a0dc414f828f03be04a41638259048a49c434087af1e0d05d62f0840702ea4eb474b4175838601840ba4407851e077c02e868b246e390c74b829f00f20db41638259048a1b1c95189e505ca04bc34d840713fe3a9a203c6c92516032c20381568d1706840d48f408cc306e41b8829f051e077c1a882e50cc227922f0c1b9053e04d42f08e968cc31a5c16392d90c93096412245e180c219220a6c14d0f5a35d226cc6951e710b9e0978fc6829b02940ef814d05ce135426c8def09ca1ae4001824689b319840ef815110d6178226ac085051e077c0b7869b1b16403c19382490d8e4a8c12e81171e810b9e0ef840505ce37bc0a8886b09a9128e15082c685cf13640ef815110d60b9a202c085051e077c0b983dd1bde1b4c19382490d8e4a8c12e81151ab90f7626c828f03be0c9c12486c725460974173c11d02523ad20a6c0a5051e05341ee8405094637bc6c5832705ce073a251c0a503be48dc25145e18d163ad40978f6e87bb053405281df07ba37bc272886b019213566ae81151a7d0f760a680a503be0f74251ce9b09ca21ac0648e43022e38d21eec14d014a04d42518189042f44840ef84e501923c1a0a6c08f014a0a3c0ef807900ba05341ee8405042e37bc692832700fa092436392d925464e3c12e8d5d00c602dc0e28e0f086a16dc7094217851e077c91b821687bb05340b580a5051e077c2518def1a4a0c9c03e82490d8e4a8c12e8d5d00c60f72251c0a5051e077c2518e9b064e092436392a304ba047472144a3851e077c9688259048a1b1c951811d026a448412e8f6e829b05ac052828f03be023c0a684a31bde362c193816d049234fc36392a304ba357408c8de089470a3c0ef84a3042f085c74d44a382d60b0496844058356068480742178d360c9c08b82490bc2390a0e8c16b25a2026c6c5804b02da34fa0a6c08f016a076c15f83791d2e4b446f040a5811e41e426a9079011e3edc0e88db3029a39f405284a31ff21bf40d08217053e02e401b805900ee16dc85f82c704b21014044800f0cf2033c3938157086a127485d81c723ae2a0c7ac46fd86da4242251c08f03a2053473e84a30149135614985b7217d128e7db8db3042e02e40dc8371053e00dc1638259011219f495183510f52424210bc16f02e63fe410b8ee8814b07446d9814d1cfa02e401b90791f6e427405286b9048f19e404540a59f6e427483c8327052207446d9814d1cfa02e4047816b02de05cc7fc8ee9014a128c163825909aa091a251cfb71cfa023c0b78ff906f24242052d09d00b202d425180a503b5128e84e81ab064e0a4403b86fd279a49ec96c88cf0492128c007849d02b5135693886810f0502961ae837913d6045405244a3854242fc21a84a2829b31d4639808f029a0a7c26a9026829b3edc83c909d14ca42440478af71dd2053427280cb152d2bde064814d09c92996047816b14c92a5e08c8f5894cb)))) (q (q (ReplayFast.packedGroup 6 0x301e5ba8643015e02b4603835b06fd2fe62648bf8980f096403e801900560dbc603832703fa311a603c259003200ac6034b759842312c00c802b16ea0de46218c2f05da0dd43224c4386de0de4057802b043a096403e801903fa202c6278c4298bb472c4c34c4384b2006401581fd0102310a5d4c5f50c892dd66108c2918962dd23e0cc4317521f0262cc78f18ab48444c34c0783fa30ba5bacb7506ce0dcc62a8259003200ac0fe8c2f029e2ea4603832717ed315612c8019005607f4057821d00fa02043e08c2f1886313e1938c479cd2096c81d4c0784b2006401581fd06e60d9c057821d181204bc6168c47100d2fc6275850c975301f40408e6302de3f7a5bac08300320204015807f0c8a17442e78c0705da12ec2c78bf116ea2ea44374bf1803200ac17680810fae2ea611f8c3496eb01f403f814f16ea2ea40bb8bf0989702bc056808306b601225fccbf90fad311e0408c2f18860c9c8118d9d044e40ea621d0311e8a0bac80e4c3f88761162616c08300fe131c6164c2989a230a261dc45918670b8439bc6e70e6d30be03e808100fe39147d0825b1f4530b622184ba98530cd403e807f03b20662612c019005607f2611cf9f05d63cb260fcc1f05d63ac479581771c7d308605680290225307e03e807f1f223ae40bb8e46983b0bb41404c198502305e00c802b04051a06340857e982b302c30e4c1380fa02049904bf9829e21ba5fbc07d00fe2fdc5fc42f58c020bd25fbcbf71d9a05cc72b4c0f8dea1baa5fccbf91f292fee3738bfa85eb0bd48f88c0b8cd61e62604c0290032040a603c029003217dc0814c05806e01bc95c8782980707641be4bff8f42115a5fec64307052fee3cc861c97f33afc0bb8e4a97ef05b40b78e2e97eb05cc72f4bf3854607b410f4befa7c649440834bed853a2fa23cfc595047e1e7c97e832a83e707cc0fa85e897d3079410f4be786f20b1a5f1c42f071a14bc1ed4be18a5e0f625ecc0cb17392f5e05e80c31a252f4e0df816097a3180c3274bcf8536099c0f3824e979b4c7c3c64bcba34618725e4c4eb0a21090e12183d285f3486425642f185e2170417c4bc785120a347774bc3894e10225dfc57b081505560d480cb02a92ef614f835097730a7c16346d980821b625dac081054a02da5d9c58b23b12ec620c8e34975b0aa410e469187ea114c348806e974b031c0658e208d231a440784b9d80b64a825cbc0550a36080a5cac4fd0c2617a25c8c1bd01b6044a5c6d1e90e152e261a49197233a19425c2c4d1013206725c1c29f06b52e06274850c96ff13a496e4b7b8c2215b43164b7781aa05825b6c44308d12da6153890496cb0e6c1f24b6188d2177c3224b5b8eb21dba5acc5f323652d5e2ee864496ab18ac2eb851e96a315b43244b4d8e6e2d2e16586e705bd1e8639a87a0968f131c221846a8b9b164c2e64b45888611ba5a1c341065d2cfe3198644958b13242fd84f5082a12d456285889677110c57bc3bb08dd2b162cd84d30c992a5e165834505e929963c786fc948f0eec29049ff8dee47a49a249eb89ea16223d7c4c9082a12d23d6c4f900691ea639a87938f2e47c237ec5fb23e11b4e15283568d930e9428546c7820211ba361c4f909ee00d235cc44309691a6e16080b68d334dec1b1468b81fa11aa343c48d23e11a063b887868cc304cc0cb464989ea147a198c2cd066117860f382508b9b01ec03c84e48af34db48f844e589d6160226cc2a52665135600d81fc894b068406584a7001110f626484ba880f01441014405880e06a42024407880e3ccc0d88fce880f06bc0d581b31e7510160d681ab1ef90f760dd80b687a300f402d80bb062a14741cfd2810cf10dde7b583f11ec90c560bb808885db17d410142e789f6162212ec0bd007e0f82124c03b07d60f54121c10500dd085e102910707ea43ea102c3eb07de43fa0eeceab0a5e3a8a0e8c1bd01b605820c6c5e903d600d427b8204831306bc175810682eb03540da817d02c1001697092d9000905365ac8644814b140c3614091893a137a047c39f073a17a2001c08f000602440528dc5017e02e47fe8e85191e32340ee9034814b024400180a51ffa02ec91b8e84814b1294048c0a5011e02440ba8003012202e4052808f029a08ac176414d8006024405f80a5011e0534115818d252609d426c414d8006024405f80a5011e05341158189031b16e480b4189853e0dc40c4414d8006024405f80a503be027404f808f029a403c76983270192090c0b5937f1fd1053604880a503be000c04e809f011e08ac0a691211e0e413419380c926fe05ac121414d880e03240c681df064e092436392a304ba13940b5937f023e3d32086c3770c89024600180911aea48dc72880bb0879024600180a5011e043404881d1042e349405d8d8b1bc204640a64217825e04a41e841d18122085c02591bc81230b9c0488d25017607446c5409181220c541e8ce970176402a18ac091023a19847b74091853e077c050809f06da048c09a82c70d360c5412c82450d8e1b3493892a30e0a024405d8e4313ca16dc10985a91d5502463408e5d007a0242173d237042f378414f836d240236820e8cde1023e05363308d5c829706e405b410d829605340528003013e04346f081190b990436097912110d604320a5c14d01ce0294001809f042e13540a58d25025e) (q (ReplayFast.packedGroup 6 0x380a764c4eb0b261432762c4f30a3d22362ac855f11191e5e0118017099a134408147258e4a1e5a75fc51b080d3af681482270b72410a75cc3ef1d713aee058806709c645ea75cccd723053ad666b8f269d674844171454d8162019c2718f1a8a9315342eb85489777009c00b85f70bea0f0c5dd47e58b7216cc03287e51dca089c77c47e58b72106421184210c8a1f9475a8e351e4201d42198eb29d6b01ec2158eb39d6a02c402b8023066e0ccc0b081db044e3b247158f011d7600dc14b81c88fcb02c4032806300ae008c7708eb31dd2389c0608bc7085600dc3f28259066e0ccc1f0816103b606a40d18f908fcb01947778ee901660094127858d1dbe096c2bd87e49d6b3ad41138f009d6b3ad41138efc9d6b14bc14b8433016600941c68c830ae215ec12882271de13ac675883f707d644f2758d12b07e244ca755c22721d11b2e01380170d9532b66548cac9d53063c04d4c9f80ce0194847822b193e16e489e4ea78046005c0c281029d47119424d4e9b8a36326272dc075006e022c33e867925461c9c107810681a305dc0684e4f9c9e3e640b98e5a9c9f05dc0b68e4e9d1f132471f4e6d899a2bda734c5fb0c99398e20a85889cbf09dc1634e5d8886137a72bc801093539469f684089c970d0490a4e4588be126a721c38d08112f660d48bd89c7f02c4011921e9a1713844134d07999a1e3a67fccfb1a6634340b78d3099f733ec68981731acd33ee0bb816d1a21034604580d101e133de03080631aaa06a40d18d6d1b0606048e14ca5852e0a246f485b51b95202643e880919490ec601d806f07621c4c3384cf38b2e144a677c439241933ae19982c50705339e308831b0c59339621c8456945f0b2c5174cdd88f23d0a124c3870491329e0338065204920f641f848b10ad200666b880090672fe416f482f80ce018470c852f1c0d201619a8cd0900320cc400806521822014417822b044e460c2dc9114900320cc402882f107a019c032806319ba3d747c483ef063a200445b8ca699c31c4c1d748099012084c43e4cdd900a11e4419882f00ca019c85a822b044e45fc2dc9108905f019c03180611c2a358423c8e08900b20f405980b119ba20bc18f831d06b2210c402482f906620f466e882f0636201410988b710b920be031883d016602c44178ce1063a0d6440283451ef93386417883d19ba0c7440287ef044e0bac1748a2e99bb02cc0588065063e0c744178359100a0d14850483d80c2335c6f2883319ae018c033914522763dc41f784791079335e05884e299a318d48f6484380c601846b082eb1be520ce41986290162019427190951066210c05884e30c52019c2d9913b0a5e4532421c8330c5202c424c84e3004e005c2b5856d1086213c44683c3075644c2419ccd1063e0c7440488330fe6333e1a28cce99a302c42718cd10c5a183c41f8cd390fa0f3442b4cd180ce44ea667c2cb23fe1ec4666d21105bd332e1b08cc98e1a1eda663c33701320a0a5c2c3371709330e6be82291b0132e6115822d1fe132de77f8d3704563b8265ac737268932b603290209953089c81c4ca78426210a652c06700ca15741e690b69947019c0328ca189e6152a64fc06700c2377c64dc22721d5326600b8025040530763208c1c83ef178c2f381f6992f132c0ce4c91870e0f9c1e9459189f61642647c54117d1323680282271ff5322e15493ca991303240b98156990f0a3405e92c4990b07bc10e4c83881616a43a8872c9903129c0ad4c7d80b606c49a64c79874617a215bc05f0a5e01ec2bd81df056e1f5e12286cd0e0a16a215bc2b70fae16a263ac3c100a21482639c6990c4131c60c28b7698df1dac36e4c6b8f1e1d5c2854c6797f20b82630c5c505c1317e1d58c5d89d6142a627c5bf0b8230ea5dac1b917692da627a81e316d21622625c4150851311e27a824b0b1530a619b809904fd220e89a8de907d644fa43dc5f118b9219e6d5908d07d6423a405d075212215ec84c44bd97ee097e410825f097a222a3f0c4c9097112f625e885a8f9f020c03f84cb09711f06307862c897b202c3e080af015a12f426f835b0f9e0d2489247cf89ae219a343c02b043912f63e08c2d097a18b4264808300fa00b400c856d078610a225ec0ad010601fc2ec84e30979097e4058c210f821f846148687185a1f3c43385eb015e01f4040802b00fe130c0a782d31f763924798825f0c721bec19682eb043a3eba343c7e118521f3c43d884d0b2a13142f587530f1e1804343885a90f71f8461487cf0bd6020c040884d110613140f1887b0b2e18e437389870fed310e3bf8c2f8e6a115a611c59b0c9d29963a98a64983f16ac2dd4c138ea61e3c3104c099d963af40b78e2c8f831f045fb87e0980f01f4040827e97f31d6c3714bf78666304a5bac2cb05c11f063e08820911f01f403f84cf01fa066a3ebc75126991f066108c290fae00ac12c801903fa02bc015821d04b20064040901d0f82223c81647c180fe02047d080af005608741b68be70f81223e11391bd1b2d20362f5834923411f5e5ba8c21063e222c61480af0056087412c80830032020411f8c0706da2f9c3eb81e30b1a08042da85ab101a0c9c82d855b0ac2223a406c2590056006410080af043a01fc5fb880d0ac23eaa5fbcc231f4d1f5e40887d717f22fdc2668c0897ef01f403f8c1f17ed) (ReplayFast.packedGroup 6 0x381c058838f093613341dd846f0886137c43184d71c110e3e3148627063a328c40442ef88ee08162478801110d002e0338061040a0bbc005838f177621cc0308895026634ea44ac89500c20fa40998d44912b018c0308139026634bc699848111292eee1c7800b040a019c032806300c2015c3238b491a72377c6d58d551bba10c475a81b109020e1c2d985b9194a220c6e5852f07b61c7c5dd8d1d084a10743228de11d520adc1388dbe977701d414480bd0d1921ce0998d3c905f0a24417486989a602c40318061004e008c31a8719238e488c240877d10a520be1478dbc871f0bbc0338065071e20bc84781331dcd20be41783f7071e0bbc64f806702663c742dc82271df520be033800b071e44ac17781331e211f9627991e08f2f0a240e4438f87d6002c0338065071e1c465e38eb0871f0bbc00583eb07e204cc0098bbb0fca3c52005c00b05de04cc1c746cb80c601840d381b11a950e463868360871f0184388839119a60e941028063071e120469783f10fca3ada1c7c0610e2208141c88cd3074a0e3c1f887e50d951c9605981510ca60b1a365c38f086201940318eed1d6e106421181b11e3e38ec1c686cb17c63ca42db82271dfd1b2e05c807b00ca3bb40598057004a1c5c96193eb25c24b142058783051e15c412c82511de90e3e030843100ca018c02b8d2f1a6a0e3c20c8423036234fc686838d0d963514295879b0e2e4fac204849d094e38fc69846cb80c2019469a80570b6616e46a38d3717c64b0c643439185de0814269800b00ce04cc20c8f170722108422f84b509320eec1d284890d9621a4439855f0c421c941fd46cb80ce129c71f8ec2872304cc24d806100ce34f40328ee70c5208ac78e400b801601840338c9f1bbd002e1c8842100c208140058d3900c210646f08cd30f2e379c3658d9a8f2f0e3403080631aaa01946d584310c8e015c295879b0e2e4fac20484a71ada3a9c322400b840a10c4211806500c60fc43cb8f73212e3a640d884810172002c11390f08017019484b80631ee610648a180570b6e453c14b800b17c51e5e1c886cb0b7232b21c8c06105de019c03284651a723c1477183f11e1616e41c842ef85de1e5c417842100ce0184428c8511bbe0fd4895485187de0f9c6ee482f8f2e0bbc03380611bc644e421083eb225d1e5e177806300c2108426684d10f2e2144417813f063e470a428c06700c2350478c83eb1e251e5e3cb82ee905f20f4428884885df3ae4102882f05dd2d7630e8861a4260b82417c06700ca20bc4308b5d105e004c1f58ed30fca36341138065004a3afc8554d8d80ce01940128ebf042d2d76417806516ba0fc488b822721852d76417806700ca2186883885d844e42ca417c85707de019c032806308ee3d941138f568f77424c11390ee85df0814033806105de377c7798de285df3b3475c820505de3bcc033806300c23bf2177c06700ca018c0308dd51c0e357c6da84310362120417782291c2d0bbe3dd806116ba01946da80631abe019c70380570aa216cc0958e19105e363442e80c3116e0bbc4304f0180ce01843e586449df30fb41f98df89d9b0814033806300c234f47748d2e9d73019c0308eb91d9a34f46a083ed0b723512766ceb91d9a0fc41f785b91e453b360338f1907f216e478e4eb9840a3ae477c806700ca018c0128ecd0b7216dc2a48f0107e20fbc8618f8f230a1204297885c9e03019c78083f920c53c0603390669df3019c03180610b7216dc77c8e071dfb356c23b88569df30194033854900c601847798d5f1b6a20bc240885c9de711d442b4eef9dde45ac1fc916c9ddf0fd41fb917c9d73019c7778cd31d7216e47788ce907ea3352778c3eb07e20fbc8b94eef987e1912774c48110ad3b7e2cb82e31db72fe42894ed399a6336a766c2730ef53b2e2dc821690a3123c2458850994f089c6534bcd979a2c7a700ce0b07ce380275dc61306413aa600b8ea89d73019c0308b5f16a60f9c5a74ea397f62dd272ec7230801334e01380170bee17d41e14c3f80ca018401391c7109701c43ee454d898230fa102c84b19a6153442582051d4639740308eb90ace32646cd4eb9840a04cc2a64ea39cba20040308ea302663ad66f383e91bb9397640080671cba04cc7518eb09cbb009c00b8e5d08ca159c1e14e5d87d601940998bc7a11a16e47554205909615345e383f107de08147658eb8978f02c40308bc709c63852102c3f107d601948b990ab0b72089c102484b9002221c033806500c23ad472e884b0922395c70390b322d60fdc8be85b9044e441a72ecebb0a9a397475a806700ca04cc758908f0b72326a75dc54d1cba019c03081331bbd397675a80b100ce2f1c8bd84cd1cba11a275ac801110e3ad4425849109363aea765c065004a3afe75f8ebc9d6b200444383a5077621dc2af8bc707f61c8439192110f2a186c3f985c105c12f1e4008887091e215a2a6c54d178e0fc475a8bc707d62eec03087110fc90e461138ef6871f01d403d8d0d083e34fa177c52f052e4b1496183db00220e441c7930505de0ba430d865f0f19335e334861a978f018466b8d42912b018c0308d2f0346019469a80671a7a015c2dc85b31a6e351c5e380c3086614bc00583db001a00445ce400b8e364b0c8e892c500160422446c52b111a225270ec6e326ba08ca701ce1d07d2))) (q (ReplayFast.packedGroup 6 0xdc4177847910ad1ee638587118f222c7a33dc41d1a410dc600580e700c601841b8813e86eb0d9c40b437180c22d7c0328db50fd2082c005837106de0dd46f8864505d60c640ec84cd10061efc07687ec86e3018417780b10016076c59a83711a4e01d401e8b5f00ca36d43f480c70166015c012867b1c2a46ec24e864503020cdc6bb824f035232246e386a52516077c95180150792042233dcee905dd0dc60308b5f0fd219ea123c7e90c89082e1058371048e1a7c38f82ef00c237741c38eb500c635540328dab0162019c2d98883086614bc1ed848109c63792123c2ef00c2019c1b8820b1d6a1f442d98883086616e46e580651b5632940318d550016031c0c48ddb1bba01045a486470162015c3dc8d1d00ea1c4405e841b0c8a0dac67b81db0e4e05ac12347b9884a19140c5836b23851c46177806104163784215807b00160dc46ee8041070e3ad40318d55018e01946d58b490c8e015c04287110852190c65285b90f72372c6b680bd03524e3a1b8c00b00c2018c1058d55018e01946d58b490c8e0bbc02b84231a3a00f420c84211bc210ac1c682151b061c4434b8371035235b444a86448e2301940308dab0166015c01293eb25c22ca42058dbf0ae2366c128825904ce023405e8dca86e3082c0308057001601946d580631aaa2d242118d1d05de10646f0842b071a08546c180c7021211e42408de31bca20048dd849b088610f444a8cd0842b00f403a80c7034620f405d867d0cf24a8c32d8727042a041a105c2ef00ce0fc410580b906e23ac42118e9886e3082c06080b905de0fac2dc90e908463a1a105c2ef07d6019c0328711041616e474d8cac8417334c17783f1041610648a1420b85de0fc40058065212e089c878905300c63dcc063803900c2191c02b807b08560e3410586970312449c1b8900d0a3a068c5c9820f25890dc605980b106e2076c59a91b3058d082e0318f7300ca425c05980570cae2ca4106820b21a24a7c13381a3035e0b1c8068371224d1a168a691410af6433a1bcc1b109020422177c379193e0bba1bcc68505de019c1bc8a831a46217488383f92216019c74d903e90bb348c541868510ba0bba250c4a102ad21760338065190e21741fc8d31844e42da643c3791d36321a691c1390d09329e0d8810695071a1454182ee99470eac245916a90bb019c032885c95070de403380650272085c42e806700ca0fd411390a686f30de42dc8a82993309cc5934bdf8bc6162a1bcc379166a019c03087cb016219140ed833701662f9a59ac0b109a2076a541c06719a633b41fb8cd48d0b0bbc03386851506400403380651fee08ac2dc901495070bbc342806700ca089c7fb479386822f3239ec5ff090a1cf43c94817816602c41a847d18016039c031806102791f1e0588023030e0582342c0b30162019c0318685034606947b68f770f8e0d9c1ab47c78d0a068c031806703423cdc031806717be01843e587b99d1e1912342c2ef001602fc01c80b100ce008c3428817166a1f4478084cd09a2132421081631c9e1ee43e38a8307ee0e9c64c867d107a3a942dc82271d19326601c806700c6015c1138b931f1616e47b24b93a546031c28e820d0cb52a0e05980b100ce018c74f8f811fa220f40638a830cfa454495181888fa3039c03380630bea18fc6698bdf19aa2e4c0ce80c702ee03441d587d0966b019c21184251e0217dc2f98cd507ea126c674481785de019c03087cb001601946368817153e39ea40bc0bf00720af2342c2ef001602fc01c80b30162019c032806300ae328c40b8d230b722cd47ab8e7b210a05dc41e81cd0cfa0d741af92a30d0a426a59ac5b900ce018c64f8227190e3a347b28ca719320964199856d166a0f42691cca3102e0bbc00580bf00ce01946918e7b02ee073a697c73723b9348e1778067193e089c1158ca7221609cc8334ca78c86190403380610f962c9c5e3903e99470bbc321864100ce01843e580b3193e21cc64381511cbd321e6538067207d205e177800b017e00e435892e100ce01843e586410c86205c18a8259193e2f1c5938ca7207d2c9e00b8b26978f02cc0a882c6902f019c0328e7b044e08ac74685b91d490bbe030806700c6356c0058ddf05de205c6c481a3018e042434b806100ce36245e38c87007a010469184231bf1321e970806100ce018c6ad80c700ca36c402b883d1a46108c6fc841d190e38146e183891651321e0338061190e367a41ec1771079321e00b8be384de026a5e3d2e100c2019c0318d5b1b12031c0328db101ce02cc02b802502d62e144298d23084610746fc8e0500820e24594824f1b852ca603c81df0cad214e01e883d8176022a40bc06700c2205c09c8e06902f20f4030806700c6122407380b100462f8c5948d23102e35cc0b1817f027d205e0738be3178e1f24429814f102d2f1e030806700c62ca4691848901ce04fc030806716a61f2c3444b2980c2019c0318d5b018e38fc6b981a916522f1a5f1c489168e21225e3c03d02e603c25ddc6930d492256058802310ef06040b042bd82ee0af2439c017004a0e2c0fe4863807a202605d80d08c4f47841ffc5e308dd0e3e1dd87e485df002c03080671bbe039c1c7887705de158c70542ef80ce01840318d5b05de381c6ef85510c520ffc44387230bfe1e5430d438f80ce01840318d5b05de) (q (ReplayFast.packedGroup 6 0x4e4106c0c7016201940308057084634946898d1700f610ac1c681a3041a346c06182890e4a054424093eb1a520244204420d80c201942118d1700ce16e469585b70a56152443e414d883203ba054c67d25c24a8c0a8810901520f2410a40ef81a20dc410581390016031c177806500c2015c077814d04a2083414a81a3083a083c6d78dcf1a420a24061817710a64b840a8420f883a068c063806100ae0e1c02083e9062a134c400820f01520284219815125c220f469585b31a59083e20e81a3018e01940308057041e345c68d8b2b0512030c13b929f06ce0b9440b420f83460194030805702ee02ec10a820f1b7236a414684de862b01041c3806500c2015c18a8481079634a410a8db6862b068c063806500c2042434b92e1107a345c68d8d29051210c43924295841a018459c827706ce02cc058835684ef009c8e382e8841b031c030805704ee0e1c1f482950152029c0508433041a129432a83151b2216cc6c9465580c2375c2d98dd889bf16cc6dd44a580c237d42d98df6862b02c4030802306be07340b5817702da058420e8d1084ef031c032806100ae36bc6c38dcf1bd60a240d180c306be08340e681770cf50946177837101a20534077820b0272002c063806500c2015c128827708560e3414a8daf1b0e373c6f582890346030c5ee4295818e0194030805700820a546be8d811b0a0a240d7818905d64a7c34b8bd7165235fc9cb8d7a852b0104063806500c2015c0d183151b9a36a40c482eb052a1a5c94f8b29017636f468d93971b310c560d183e9018e039c058806500c2015c06183151b7236b4314835f05161c941068481039a36dc0bb849b09be345c2128b44862b030c0d180c70162015c144929f0e4a1204271884284ef019403080571b1636cc6fd8dd31bde068c1f480c305120bac708929f086616cc709425185de0dc4068814d01de082c09c800b018e02cc032806100ae00941288d8b1b6637ec6e981a3070e0104061828902a24b845948dc51b42093c12c826f062a3492128c20b04ee0bbc1b880d1029a03bc09c800b018e02cc058806100ae10ac1c686550c82190c1b387890f8e1294020835105ca21cc12886970a3a27946b3425180ca018402b93eb0cae102c2b882510f92077c6ca47c980c2365a128c0b3004a09c412844a58856031c058806500c236bc6c38dcf1ae2068c061828902da0024252849d09be37fa3c4c64308511c960d180c317391b5e0fe85208cab0bbc105827706e2034409c800b00c2195421484d10992133471f8cfb0dae200424087c88daf126c1b84655884a19141bac5f70be6126a13bc0b301621954024414d80c2009c03d814d238e1f720a6c37504ee01ec0308425083a05321bac27700f601d40308b2b0e063494174c41b0c8909de03b807500f202cc05880610046009413b8d111a32093c19b816084ef01dc03d80610f8e10746ba41518d2e05449c7420f818e1c9c592420d8d661abc951872702a30f2c08440ef81a20dc410582ef001604e4033806500c216e410685b70a92380c077864319a238fc268842519f61f4c293852f1b7103be03085b9041a16dc03280670a9204e40778c3f01ce19140a8849910021fb424087d1178e2e1407687c882a330fc030820d02a22f1c05880610046096419b8277064205841728cfb07a21f642b28d2a841b2d9c1f48b4e81df01846c383e90b723642068c0d105de0fc41f58371041604e403280ef1ff63fd474d8fdc81df034417783f107d60dc4105813901de08342dc9010841b0fc4009813919a610842dc8fed0c8a09cc5e340ef81a20dc410582ef01de04e411383f1200a3a6c7f040ef81a20bbc1f58371041604e41138ffe81a30bbc1f883eb001600e40638057017e068c0688421084a106c36b822706ea3a2c87e81770856396a068c0bf05de0fc41f5800b0072004c10580b3004a0344113820d0846107407785b90b6e337c8b791770c8a10ac1c6852f052e320c13b85710af6094486c40ef883a108c0d1800b018e0bbc02b9101193a43f42d9864500f610ac88187c7052e3efc94f872702da0bac17480ee841b015c11383f107d6083c1ba8e8b041a40f21bac1a3017e031c2dc85b71d4245dc0bb84331cb5083e11383f10072004c669820f0d2e4b8441e83750b7219145e382731ce10dd67488e9b1cc9083e6698057044e0fc400980c70a3a1e240c482e507920f2c10a8645041e0dd4744420f8b72054440b8e9c81a30bbc1f883eb00160dc410581a3017e00e4032820f0dae034415e8e8081a310640d180bf0072031c03286290b6616e43fc87251ce62c84068472580ca1fcc05f80390fde1c923fcc433085642fa3f9c07500f639f23f7c0b300ca009c00b8025051a0a1c741907d01a2113c12b89eb07851c9605f803900ca015c9c792e1107a3a6c73046d780ca015c8568e790b6616e403a883d215e420c33c8433051a1c9a107c1a3017e00e400980c700ca015c211841d215a31a485486290b661c94322807b085642bc84187c7051a3ecc9c7816d0fdd08360bb8075017e00e402b8017004a083434b92e10dae0222106c1a3017e00e4063851d0f12083c10683c9079649b23f7d24f16451fb642483cd109d1f463f783cd0ff11efe0bb816d1ca50dc61778371110e3ba4400437185de0dc41f783f10c421fcc62c881c86e3) (ReplayFast.packedGroup 6 0x30bc3ae4d65898a35926b9d1cd18b935c60ec819c9acf13045834d658982240a6b1c7590e15357e02a83c29ab31674301864c9aab135c57c4d5383b2065a6a7c4c11395254e2ca89529a970e8c9224d47986611726a0c01d13712e262458439171134fe27485fd265934f6165860b0cbd34ee2fe89949a6f159455b47ad8a46147c1df87ac9a6710e45c48b749a5b0c745bd4d27891a12445604d2589e6159c691c41923c134862b289a097ff17bc5ff4d198c22340a64fcc9f232d344e24688fa93c316744f04d118abe1f1a685c56b1a070c743164c7985960b7a1d0c3a118f10e8e019801f074532e6277859d0af92d2e5a5863887470e8c1ca86d695bf32e456f4b93989e2e4a67dc59d134d33de8d1862099a713cc2b3851e9973123c55e4b258ad62c9241fc5f10af11e863d0845c8013002441f4cad89d6164c652d1cd0a19327e1658d06993b133420c8469088a110c9224c99964247c2646c4d709551b1e26683bd0d8d322e1998b3093bf17ac2f689de95fb123c57e484580122112644c2a5037e0d5a643c49114ad320e0ec837e9903039c1704c6b83960d8a634c48d15f113962c984e498bf181c1a2864e9897074c05b4c3f81ce05240cd4bf5a3e61b125f0d24b0a1d2f7639a875c97b74d145ebd213163d07d60fa81e70a3d1c4638887b297a7123457e4bc996ea2f1e8fa864e972747c43f9c78f24221cc43f94b898e6e116259acd070c412ca62b484f316492c9e07682e28fcb15a43f24b258c1e1512591c6dd05bd2c86759878e9573135c57d4a838abe2f324dac59309d615848d248ed803e080a46dc5cb0c890cc619891f3130d22561e68530911b15b428f458389de16742c148878756477243ec4190a4102ce059803490e71b9c1704861859603b4430919690d31dc43da864e90bb1a648cb4857877e214e0fd8520909f1d4c3c78b1e90931064291484387561e0a41ec0ed08ba1cdc171481da37a04fa40bd1bd027920260f682a304ad200e06a8102900306d40ed47f98b3a29ea3f9c4590b8e0b823f7c32119751fb62178c82856f0a1c15b47d98c0e2e22005c5530015008e05d80228fa732e464642778bfe09da3e8cef11ddd1f260d68c808f8f164c62f47bf8992312a3d1c43317c11e7614887a28f370a4c3ce479780be1e6a077c1c101dd1e2601e883c8f07164c5e447198386322a365c34523fd19ee0dd81da8a3b016c28e465581721e0a058c63502ce00c43199265248a06fc02440618162018403387cb0c6a21a468544df854a2412252c2a311b50f5e03b807906610e6607382e286ef079410e43718bb218aa1b3c5570b2e2e0218ac29d0445090e017801b040500069ee8001001a090a177c1e504410af62f38312852b0e1c1eb428980a2040a13bc48d0872121a138c7bf17ea3e72128c61309e6151210ac9b5157203b4476420183ce0802107c443096d08360e08b76841717a41cc820589fe00d20e4c5fb1a0619320a8d025044e40fa077c4b109c1015e28084130b11005e0f28224801717f42748c6b0c390026032806305de005c004800b07de0fc47ad8f8f0b72089c7b4400b80c601846af885708ea0812004c06300c2005c10582ef0012002c02b81391a95015e1f581c900c604e42108f3e801700240318061002e1c64177800b01de00e41f583f102a20834322806300ca015c2648e3f0842106c7aa8f871c823cd47c185b900ea10ac3cb8f62841b10940e4c3eb02a2083a077c00b002e018c03080ef1a1e00f403a80651a9e002417780b300ae009441e86790e1e083421084c90836356471f8d5d070e0fa46a4842b0816358c0e485710b72095c417420d80c2018c599820c829b13440ce40ef802e0024030806316661c6454f4009802e082c177800b016201940318061027208541d283eb00820fa46a78d4b1ac616e42d98d531aca030c144843301de1f1c20e8d491aba03240b681a10012129c24e84e11ac103be030806300ca353c2dc8d530512352c06180ef0c86015c687842902ee07240a68d490d9638fc2588d60842b082c09c806300c2005c177800b0166019402b8025042a353c6a580ef1ab2108c20c8d0f1aba00f4215838d107a19e43878409081612742b88e3f1a92072414782571aa108561f8821500c60fc4033806504a23d7c1138f4f19320dda128c5b91d3601940318f43044e3d1a10ac06300ca3d547c385b9044e3d8a107c06300c2083638c864482a3018c6698bda829b018403180651a9e015c2dc8d5305124e3c97080891a9a096459340ef8166018c030802500f201d46a88d0f04e2093a068c4cd08dd02a6260843b08ad009e326919d23e1008e01e82bc802f0dc4005820b05de0344077814d027205440138017078612641068017004e0f0c22780c700ca018401e8023101235f2011c0850162018402b80a91b1610ac10782151b022f5c01181b109c6363a10ac06700ca01842dc85b71b221524446420f85120a5c6c085b71b250546107813900ce01940308057077605442dc85b70a9208540548d910a5621f210ac065007a018410a4151807a01940308151042b35f40d180bb05790546042806100ae02a46c08d8b17ae0a2421580230362395a011c057015200f40428075018e0184011929f02a20bac9708d85011605ac5e98cfa815300f403a80c7034602ec054883c841f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e5c91b807d00921914157818f0d3a02dc24d8f630f7525a6555879f9e66269224fc55109a216cc2dc841d152e349c02681fd03ca00bc9cb9237130a487c19d840d12d21e7c75492210676127a4c2d221067606fc206879f1d52127c4b4c0031f8e27842ce8a8517ea08fc4c2479f938225a224fc49f12fe27042f78ccb17a22a144ed8659059a129c3cf8b0e893f127c54289e317ea29962bd8b1a893f446c86382271c35103658f8b730f1e484420680030b3a275c4c387f8881b2dcc5e685eb1ed6299424f840c9ed72c7c3cc870d0f1e48445b985751d4e24964a2898712492a5e2dc85b3009a07f40f28025272e48dc03e82af009202dc322818f0d3a126c7b546d78c0e2a5a11ec4d10bea108c29085dd012a026427c86d7246e01f4322818f047a126c7d48f8f00693ef604c84230bea13d429091e109a23ef27e4c34106c53ef60268633246e01f40fe9397004a162c2d685b50c8a02dc0c7869d1f793f1e5b98bd11f831ec43db92110e1a3f044c38a7e9f833a9c4934fbf9d4e2e344c34fbd83ca126c7b18d270f753eee27a89eb0b1e079c7c846d78132108c36b4fb39c2a445411390c08f27445415a87929f5740648b0835f22293e9e1908fa69c0f0fa47034fa980c604fa7d3d123228a192c8a4440f98f2103c54b4cfba03644641af8b7295e714bc12449a98f1e26a4908898719f5278e4f089e28f771eec6f14a638ab625824e0ca9914c62bcc4e08fa3847e2fd27d0c5d91cc93e7e3098f790bd128267ac8a089f3b0d044f34f9b807201ba543c57b0fd9072654381c8990f321c7ca4f9995320d045314f95937a261c52f4d818aca3e524b1c94b12c2258c49e86030ab60d046c04f958aba26127c8c58f0b5a093a7c3c4f50b1e4e5428f47938f26009a7bcc2d91f0d3bee7bc86448f273bec3c98945928a16744a34efb9df6255a7c7c14706423e36087813e9f1746148b1864b23053e1e16d80349f0743e46fa8227214521ae86790951ee23f2443591249f030aac10f4f79a4360122766c5fb1d993dd67e590d3213244a44358f749ee7138c528c0b50b61009e2fd8026941329441a48a089edf2aa42ce8aa69edb04845da830c9ed73d8c0a341c983922f34503834919f5281e503859d140933ee527859d149926a667d89a8950f2c7c5e6878d06820d148cd89f51ab227ca3fcc7f914f92a16543859d15093da6877822d1bc5379e6f390f1044e425a7b3c44109ae48327b2c19d0336074c90f471189a61c427b1c321022204fa5e8cbd116313d862f3830e9ebf0d0495b4f5d95563d6e549849115192b661a0832a94872b6426b8ae28003017c00049fb94860d244fd4f59868a0d044fb4f578dda1eca06bc0d701b217a2795cf2b20fe08ac6e54f5589a210a27a6c317061e044408f8119243e064a7a2c4cb09692fd64c3834117e93d0e16682cb13dd3d062fa8f3e9dff3bfc62f4f3f866e3cee31991ac9e73084c8ef4f3786822f4279aca8d15422a9c54d84d7079a44ea799ca4917af2f5c4c34f3184262c62796c44b096d28be19e8a2e9e5708a41168daa9cd34d848c447118e2239a24aec965092212344ae4f29875635ca76dcedb05bd2c063018b009e4f40dc835857b20e53c8e275857c9953366c654902087230ad41c84ef39de60992790ccc90c9d3c7e57c848f1591396e2608a2c89fb396c286420589fa081278ec3b508dd3c6641987829e2f0b2c30387769e2b1b3c3844f138e1e19e2272c76d08061392788c60f0ad618b23bfc60d05961dfa3a7c8cf0e9e136a17cc6050882135c17c86509e1b02540a64c03863e300a783c2b504c1342e3078d0a99970ad46654f0189a22cc277fd1f518f13bf607e849908d521a64348ef49df716744aa4ef589d615fa779c6d50ebd2fc663c8bf917e13bbe4198bf09dd3084c29943a187424912773c08f07c932b62f68cac97bb2f742894ed3a3c201540fe4ecda33e47c275fd24f0e2d198609c866099af17fc66b91dc9d730aac10e4abb8ab6159455d4eb78c0217f450f4eb589a2007c04a83bf1d153ac6165860105e53aa62608b089d4f0ad41b04ea593b626cc24889bc9d4328742488a109d3f13045504e99a46e04f2693ce9f1a4e3a6274fcad915da123c55b4e9ba392152274ccacf09162bfa36bc033003e13dc36b4e8f8372065a609c5eb18253a3603f807d03353a2e92284289d1311045124e8789320c7c3184e8380b64a9a6b8c0fd1ae1320621b85c7190120fe2ff848f107d39ee665864e9cf3135c7344e65a392152a640cc8108dd39860f581fc991b11046464e5f963e46943c785c51999396e2e088328097012c04d4e5796421882729c0fd08e139065fc8b809227244c2cb88a89c7f184424c92089c3328c41a28aa289ff184c27f85e89c27135c57f4e119612130c4874dd38bc617646e94e039162130c4e54dfb899a376607e846e9ba7086c2a74d93891218826aacd55160514468f4875905c2364c2884dc5a346186a6dfc0e716e936f62f58a649b7313cc2b391e09b6f22842a44db5891e270a6d4c5930b2a229a4a9c59312a5364e1d280e708dd082e309820a9b1b131c2218d8b80aa01442374d898be22d2a6c3c34523713616573836712c9360e57184c311e93606907861c9aff0d145174d7d8b262f2c62e4d758b2e1d4a617cc2f18b91f1e1d587c7185f) (ReplayFast.packedGroup 6 0x3d64873911f1bb60ae41d8420b929225645fa892683ef13d443e41e9a23a44c43259134831b020c5ab402583ee06345b085f50f2636e466984f3076e0efc26a81e903fa009401581e51a4a48a474d859b1d9a0cec024820b0936399475d8f6884173e8410547938f9e1e4c5b086fd0f1e48443cf89250ff226a2492c6fd0f321c347668ea71edd1fe61a08a7b0ab2295a3e7cb6103ee1e7c0c6817f09361f3c4a88943068224923e7d1171d5a096c8388ccb21c51e4e6c08a628433072c0c941f78aa21e7c2b3894503ee134c0138bcd06821fe20fbc94516c21544310878f0dea1e7c2b38009031a13440bf85f512c618d43e78f2d0f2610a47a284b9076e0efc28d85b30c8a126c0a4815d030200d469080b719f608640fb823716861fe23c9c94516c2154431087990e1a1e7c2b3818d02fe10642d989751576332c24d8ea7130a1e4c325911904b63aba690c3531f4d2aee31087990e1a148427c849b04aa41bc839864b06c22786737825b206d25d6310878f2422250c4c3892092e70d141a0892892c725142a886210f321c342b3879f031a13440bf896308520e942d98973093625d40e5939292eb33ec4f0833b0c963eaa4b9c6210f1a466c3c78731157625044b989751e6d2aee054896492d30d0419649638f3e352a4a2cb6112890ec61f58387076125162a88968924b18843c792111d9a27844a28925130e4a523cfc4f50f3e348c70c479f8f3e21262d989ea8f3f2d842a8817f109216cc31087990e1a13d42c584190a424e54028819303961e7c7e493931285212642485b31233105427a858b0832148426a8905016a487a424c6330af313445d444558f321c343c792112726246463c892884cb02bc163418d9eea2d840c682c7053a0a1477d85b90946348412982b10dfa1e3c3cc86cf24221c341b28361068e0d0422a89630af218dc132802305c6267a22ac4d102fe10a41ef849b230245f4871918521860e342bd852f0fd906362dc8b610746471c77d80830012128c69082b102fe17d437e87990e1a0d940e5884909aa07a47b58abb083247842f185d706c206341a08051032603bc24d89631f0e15e422a87f91e4915e62fd85eb0af2165453e4f87a2e2192c8ba49639b02258a7b5c5b916c2128c5dc8c831ed534866908f759b72334c2b383b7077e07f40f285b71d35082e10583210936451a690cb6109462ee464186fd0f1e48442dc8f6b135326a44c38d209ed7138c24d8f8a9e5b057c79642538536094a7b1c645273a0662799c4e309713bee5b084f5058e3b4e14d82a10b153a2627a8cd30b562f3c2c54e1b8536093a70cc4f50a3e3e1c02a91e0983f159c60f4dd9957612446a9c55b1595320e05a82c698d7491c051825b0ee92d8619a817f0bea2d84268864518d60b1493b8c8298d707646354ccb83ce0952635c3350332067411e877a83d317940f48ed297a306fc90f44d5805e13525b0c33502fe17d426886450bba14840ec820780c206640ce807f047a0354103805300922d5e1ca80349603295c2488a5e95ef084c574486b818e0422206c2c505050dbe7448a2c82ff05fc2fa8335081a133c32292370c8e21ac1b791f70bbe133c0c18af690d717d419a84cf0c8a1074024440d82fe1034268886a95670a9412b486b866a48dc2fa869d8db6191224fc57b048910360bf8335246e17d420681910c8a191c0998d270fd110360bf84d1009a0cd42fa8645081a02640fe440d866a354c11ec033005e49540e4d1c70091062e004919482ff08f4211818b039205fc2f38dfa8393133c2fa8b570a4105fe04c9397009a062c11e84cf084636e42fa81fd005e00cc27c81e503922acc0bf858b081905fe267923702fe060c90f846f08e206fc0de85d9093e04f2206c5f5084608f402681fd156636e4267818b006613e48f0923710d60cec9108b010aa236e42fa869d081a384c41386449603154458f87990e1a0cec91084cf07ca2d8407e8661032e31ac79a486b960201340fe8ab303ca4e5c267816b09ba2d8407e8661056e065c090886a960301340fe8ab3099e00cc0e4855103ca4e5c5804b61899e2d82580cb1f0f321c34267816b09ba0f9458080fd0cc2065c0e581211eea21ac32583631e692c062678e529567133c54bc4431bb1072677d91c70c89062e11e84cf084636e40c3818f03160cdc23784710bb2178c2f38443088a111c29091e1272e0724441c5b30b151a165e887b70e1a2a5c55542b79c262c220e4c55107ca16cc0e482b70676278c34e840d1c263f04328440d93a625dc53b8fa3161d0ade02681fd03ca4e5c26e9237093e04f41878113016a067c9009245056e38647ac8e130d0a2aca15bd0e72252422c8659125223e448421a82b6839301340fe81e5272e12240e4833b0d3a107420641c9891201340fe81e5272e0f9491b849f061e491426e81c91e6a220c206449f893e0c8254bcea712fd1b8637082de950b166c2c5497592ea16744b949e38c0a2c02441c64b0682220c52b449f824e0c5a157c2a9043d08f6693849f0132108c2fa823d009a07f427c91e1083a0aba4f0cb1f07221e62157c4cb0c6a19141578187240612e24e0c0b509c526a6526855914812616872864b21c1127e11e804d1f7a02642118db90bea07f427c91e10aa2127c4b4469d95562c7c4d48b72855f16e42d981e5004a)) (q (ReplayFast.packedGroup 6 0x226459488929c3b38741704bf18ac22c865908b1e85bb00cc01882dc87ff13341dd83fe90e7164c5f845c198ba35f43af85c110e540f646884c514bd40ee0188449206f10f47d384b49b8b371462e50358abe3442818c63710a7158427e41e38102020c0f143c18782214a816c4f903f2291a790c3411e423f22756cead1f9140562fa9014a04f09ac9685025855a162a811c1210621333666685c50a1d12c625891ba987316e461c501d8be617dc693501b99c219c280cc601202f2fec63c43cf80aa0f3c1e1501584ea07fa808c5c505bd1cfe38a873e820b041477d450ba496142a807d2e10f11403655b80ed11d5402e4cc88af029e26c24ddc5f30bee2afc4dd80ed11dd35ce2c98d72a00b12445734a238bea17dc5115003a7d6102228ec0410a39400627d858a9dd3182c7744fff9f160c542dd4ffd8bee0cdc8fd4b2d859a2cb2106c43d041a12d2183c5e90a9e07bc154830704393fee15482fd19093fe626683bb08d1302e1a486010ab638546058b1e9c2b084c70a4ff79b4a40ac11390449ab7016402d805f1ab5397e2fd85971cbd3fd62fb8635098e19127f4c64304fd344668884911b893e4e029846886570d24169832a88ab13ec22a4e499fd23e4c7244ff18b560b9a7f4c1771c913f7e88f852b21153d862ec8f609fb729341a48a049fb30a9c12b4fd78c16084c6c046f3a3260cf43794fd1a0a640e411490209f2f13342384e599cb242c429390be9cb314ac29491789c9b39340b9816d1cb1393672681771f2d395672a8e329dab472400f91bc9d8f38dc763816f1da93b0e760816f1d9d3956768816f1d85392672a816d1c913e4e0b98f928d0f1a1c05b4e81844e3a027e7c223043e0c0c0f74fcd9b4a0fbc8334109819604227e5c0cb02ad3f1e19a819883e707cc1274d07891e17fc2b28d070c353f0629c85e89f7b02c43804fab806e01ba7d4c40309690cb6169832c9f4f07040b04fa19186084c48542a389e615a428f41ed83da0a8c10e4f8f882a10f27c5c2ab044513f672f85bd09f92e4e07684c517253e1e10d81fc8c9b17f42ce864c9eeb18cc5984f6f89f6151a7b5c1d7069e0e023dac7670f693da637389869eb30c640ec83809e9b130c3a94f3786664ba26b2c48d1aca1bf2207c607081d3cd62538fae9e5b14bc294913c94d706d45354f25836a0582791c1b924d125d601c80c902da02fc0ab897500dd3bf62188c9081e71a5c92780f297670e6c8ec8bb309f60f9277dc42b071a0f4a77ac0c90342055a348c0390d213aee1b586448a3b0e1c1f38453075d0e7e3c4839f0a393abe27a858a9d5b3ab4384420f898e083a29bc2130a6d1a2e267868a9d5b1bd470b4ea1899212da729c0ed16e9385e166832c9c2b0b4c1794e07898a11726fec2cd0cbd376690882cd0cbe1d4c25f8c809b0736ac2978dde9b030b4c19e82f29aeb0b142dd4d658f1e1cc467243ff87fe1482692c0991ea9348e2c98f229a43133c77e4cfb8b263bd2643cd651b0531762c98c5c98df132c7964b6d898e2db24efc5f113bd31ae2f5935297b3016c94f47a780ee1e9a5e9c1a310d52f1e03b8bd896c317b46ba47a18bde1e825abc2bf016d1a6634c861c95bf2f4c56f4af38b1612942a74abb80fa020c2144a978fa237f47038e16950b460c8bd83f11c29298e27b83b923c1278e1a0899893532a3c2ce8a90816702bc0594985a4d601224bad27b0ce1258e2fd89e292b3071c1ab42478c26152a0bfcea114710096012833702fe091c1dd895912324a243238337099e2ea2223c443088e487a4acc4cf01fa067409c8470928b13e40fc851e924f07d412b47f98b5616bc12b42db85b6487a1d8c1b90325091e012817f076217d494484d1066e126c69382468763134419b85f512320ec41df91bd0ff200bc3228635040e2496323812b1ec9246614082830a420b0427c84f504ad21f64de80a913951fe614082830582095a012c0251b720eec3fc484586822f1c4c341f7847e0982012cb61004a1224268817f03ee21143fc83bb085211c42348083193a04042f19195148e47840f3888283ef12240fb83bb1ca507de7ae8ea51bb22c7c3c7879924221bd438681f7190d1fe669380248f9f31bc2bf479f8f7a31ac3814793859a25a20fbcbdb059a3f240fb89688d0b02a44a743a3877211142374025804a0e8c26fc3bb1b7111562d5858a87470094268817f08aa0eec21483a3152e3a2a22ac02509a22d840bf85f50c6613d422a83bb148e478421487bf09aa19142d989190b162fcc9ca890509be1b1c08080b50bb2179c238819309c23d3409c8aab056e3d64892445589ea18cc0128b6109a205fc2fa86fd0f321c341dd8a4723c210a43df84d516ca19142d989190b162fcc9ca890509be1b1c08080b50bb2179c238819309c63d340e581391e6a3f2422a43b18c662ea210cc237150907a61a08fbe804b00940f48b6112fe2aac53f89db1f462c6a105c3411d4d07a60128b6109ea07a428f91e100aa4e542c585ab0b362aac3cf868483ef0524073821883d3159c27a8633004a2d84268817f0bea141c4248b65082a07dc28d85b90b661914944858b123208dc5f99395120a137c02880b50326138410581e915560ec43c9879f868229fa3c9d16122ca43dc84f8df122ae10d415c8af287633e1c8a941e9908a04e47b681e91556) (q (ReplayFast.packedGroup 6 0x17cc2fb849b100e1faa40cc5f50c8217dc14088131abd20465f98bed0501201e2f985f71a4e33a41f88b5e8fd72d9c67683ef1a010fe62f98321102a32cc65883f124522d22039c7ff0b9e172c2f982c1058a16dc1fc83211962288c1ef801d00e50fe63ff83f904ea1fac62243f99daa1ffc1fc933f169d0fe617287ff267e22845c78cd9104620641fc82c100061e2c3ff87ab037e2044403933f13ca3002411c819058216dc3ff825910464cfc6714823806e02e402c80030f16067c21783e105324cfc66248198ffe173c32082c119be288c3f585b70832007402a858904ae0a023ffc2c504b2206403483f507ee340440a82e51046049c09981390ffe2f1461583d1173e09d462b482390320fdc65f48198b9e172c2e98641058a20645b388150b6e4a2491b8ed50a8a0a046768bf307ce340409d8125062520662f982c507d220641908cb31daa2d2240cc3f307d2173c2e585d30c8220645a98ce90b6e04ec9449237024a15141898bf3050120661f985f30bee3b5424d8b5e902b17cc1908cbe902700cc00f8c1c90230dd45f2480787f217cc2fb82591022201c3f5849b19b5204634b92e10ca9201e1ba8b988fff2ccc1fb8bea8ffb2e6c3258b8a8fd7013c51147e78b563dba3f1c01107a51f8682990210456366a3edc7db0fc2346c1148d168fc308ac1168e728fb73a447408d2a8fab3cac6f342698c6617cc13491ee8fa71f4c6618d908d0b165c1d586848da30d041a289ee86e7138405680b684d31b44316837304d216ec2d5831d1ffd0dce368862b0c5a04ec3ea82698b6e0dcc26e841509c616341348c828fab08bc26e84e3038210547c785e30b1e09b470c81fe815f32dc0578d45044e3bb23cec0e102c102be05782291a6908be7fb822f0f3a3fdc1178d988f8b0d147ce479d84523652395ced30b5a16ea368c5d909ba1a1e27181c11f1d199618e830c8b23007401983c28007000c2b28840897b02042c985970fce11543f143598872123422c427184e23b1a148c4cd07762aea056c0ad010601fc79940af845608b47704003805a4724001408780fa00a400c807f020604ac0cc4073843a151a010c08301021642001c003010e00843089044804302b4271808300fe1f8425e8021015a02bc343822b0da20d64041808100fe01cc7d6907920ee129c40c8831067a201a039c4bd004202b4057868704561b44610807f06b2101402c808300fa01cc3958fb71f6a391c7978fb1085a0fc405c84810522199477d472b984212f405780ad06b208ac010868701061e7484e8f532136129c24088548da302bc0568359010201fc83d90a10f3a3ee225ec55119ce12f2117c22b045a407a043c82b010e2264001822d0e562fdc3f5859503ee1b448f4822e8e5720ec3fe8351930e48443848bf506a24e12256c44109590d461938360845f261c3fe40878102078c448855708aa225a015c0b91809001640c823f10dd000e00285511a32000c44b855d108d000e00180050aa213cc123802b0562082482c87fd045e1af49088987105500ae987861300fa02042a88cd3184a2fdc13f83371a0602bc056835700fa20ac3fe883b0fb60b341a093851a3e05bc370400580061544002930f097a02bc056802106a21a1c650860f10260c84820883a800b12f4001930f03c602bc01580050e5616c40438dc2800b01f403f85510c5618b40998139032633fc002402b864200aa112d21118f100ae05780ad06a200ac1128813107620ac44b833d1fbd05667278e54810f02bc00181e30b6200ac1128e0d0a561ffa002c7d50aba1f12001d30f0006021c05780ad0aa2001444b882519ce0d5c41c8341003200ac1018d9c800b000c0438e050aa214ac2ab80af015a00ac448882319ce0d5c41b8341043e36b2001c0871c0a1ffc2958003000a0564449480f863e18b20acc0af015a0d6c0ac4005810602042c64003901e181c057802b044a017c056808300fa01cc040807f0b3616c42b8800308560d6c25e8839104a0d1462f8f211a3e35bc6e087b702de068405d828f0e1a4e3c75380048fff02bc0158225015a020403f8da71ad60d6c6d684bd0f3b0c9c40a83450ffd1d36801874c8e57175c057802b044a02b41ad81590f2e1cac4084797810602042c7472b912620a429583491b59056661080af0056089404085710b62056439587970a56203c1a488248f2f369c2bd8dba8e5737042bd8df682b302bc0158225010637bc6ae8db31cb20bac4074087815e02b404381590c260d6a0acc087015e02b42a8835b1a06222a0aac16f039d021e702805f010601f4039808100fe365c82c8c210f2e394420281551a92343c6a88d611aba129c218838d08120a4425383270e5a1cac120927125161a343e48159010e003c3ce4155a0b241f46108797035e149402f808300fa01cc040807f10b6383c6948d791b9210ac19382911aae1c5c961927b258a055405d81731b1e04ac6a14d578106383c1c6842b005a00642a883db07aa11e41f48a851bfe12641e1485b8902216a3cbc525010601fc6f78d6f1ca2355c3cb8df29ca302b42714797871a10ac2538e510f2d41f630785510c59416630790458aa2340a6cbc019010200ac03f882b040636746b483271b2d41061a28dda9c1b38342948db09c0b006401582031b3d370e0f180811b86020c7028e0d0af6) (ReplayFast.packedGroup 6 0x19c41e980a100dd136e21684da8d230324348485b885a2f0a0dac3331fe9058e06a81b502c5093e7af89fc80af00cc1278255054e015a412c82505c521567f08d7b044e3f72423cef30a1921063ab921118c2143241dc2cd25e120e62668b30906f15b45a880550d2920ae2d680b690530ef4068482597f2143a408c051008e050a403c5d90bce0c423ffc2c506f51ff622185fb168e11bc24483a51b891fbe26280ed196a11723e4cc7913791e8e2cd8d748d3708fc195459f868a3a9a2a1c4150b1d150648784c515d90f6e7548aec87ab133c04a83bd08510ec62f285d7061d052e156814a87434dfc26891e524010c0e06183da85f70cd41bf415b837e0ec2032c389177d001e29283e280030e8400087fd1c4d00060ad80650742001c4158d0d00b200045b88b6f24fe38d403d85411c6610ac1c6822d1c761fbc7128e2d1c7a2fa4943837706020bec181828d0a4a14e47178e1f0bd206bc96292c307aa0fbc1f58e371c6218a4722454180ca000405b802d0006209471d43a19c5620a4001882b1a1a000411583a0893f07bc10f43db851a4b121ecc4f50a41056e15488071c5d0246048815a87432ebc71341bb844214fc7e0410b85b2374c27f4011817e01ba006c293093d000634d80011c4e003471d82270a850036000822b1c4d001e06180c11c461ffc6864001905602d40008be91c4900060008e3b0a7a38f40038e1f038607143d18e2e800f000471d853d1c7a150471984331a1a00440068e39038e06ec0034011816a167a003c0071c45003671984811c7a14940cf82e502161a7c38f83d907b601b4006801117b20a6414988111c5d0006686819f016a2dc45b78837045a38e47128e2d1c560ddc5f4830105fa0bec17283031c3e38bc0008e23036a2f9c7108ba504ce279422a8e290d2e0c9c93d87c902b638d424e83a0906f07140e381bb1c3e000471143d989020f622cfc3771c49150e2dc8e2a800f38940008e3b1a1a02fc05a81e5191e2fa471985250a7a38f42198249172e38c2000cd0d017e38bc0cf80b50b3e38f441b8e2506ee2fb42a182e50a4a38cc1f880011c7207047108ba513ca2fbc34f91d11c621c7c33a806f000e0f542158bb0906f34341168e2a8b3f343405f8e2f0b3e38840e087a38c9638e22a1c0b50a862fa2000c0bf033e0fc4240843100020a641458e3d0b6e38aa2cfc8371a1a1e8c71984331072167a3d1c7a31073079471247a3906e34342cf842f0f45167e0658077033e02d42cf483785260a347148e2b179e3892418c1c3022520464088e28900f0aac71e80b50c96201a415d2891c4920a62dc8e3a904b15041f24823811e4722409cd4123791f5e14987d6902307b417e8e2c900f138c71c47ff826a38b23fec2270d371a6c71247ef8b6638ea3d1c8a11c691a6e9448d0c8ba727fc70b45459d4e2e3416f43f988d61a2c5bb43d19c923022135c26b14060d24525426b868a0d044f842159fb60d141a089f2810f25cc4958349127501ce50083491491019e54c88e501da26aa031c26b00c601cc59c80870272019a043c26b169201ce0318073026a04ec80e8c2680e7018c60d901d026e32ea031c26b058a018c17283f926b20b1403182e50be60c840e5863f0c822edc043819d0b7201cc10a8814810f0b1403182e504d61ffa031c37500c609ac033d01d16bd018e03185cf0b9619042dc85b71daa151491b881080c709ac0318b4100ce407463b40678276318a031c067010e018c162826b07f2044434d408780ce0494091901d1975019e12c87fd00ce021c2e9813b17aa0f44098813b176d174e09d8b86810f019c3fe82c504b240742e585d30fde204c097831280cf019c3fe826b0b96174c162825907f22ccc5a98b2b0626068c1e88b2f02662d7c23c810b0d3e1c7c2dc85b700e61e8c5b540678ffa09ac31f85cb0ba619042f985f7058a09644038321062e208c5998b2b07a22cbc043813316be019c2e785cb0b7216dc2d18b670a8e2dac5b1852908ee2bea411c5cb0b9e16e42db8547103346f400f83e490272e645f283d11781201e13585cb0ba60b1412c831307f22e1c5ea83d126b22eda3ffd23707f11ff613a826b246e2cf23f5c0c717b11e6e2dc8cbe84d71ffc3cd880704d6204c2db85cf0b722e7c2fa8c170b960b043fe878b0a8a2fb43f547fd974606e40dd87fc9027096401548078f3609645be80b90ffe301210ac5f50bee26ec2b082148f3709d403e826b05820ac461c85b718b6206403283dd18a6192c7918c4084d70b04162826b017e02e4608920116f10d2e029810284d7201c2dc85b70b9e172c1a585250a8a18fc2fa91c9114200cc00f8203188a1e6c13584288f37316c3208281186a0a4c20e8c4d07122a1a1a5c5b900e616dc2fa85f305820d2c5f6821f18ae316c01983e51892149c411434b900e16e403985b705820b1440c920104ce204c1f287eb19be20546848c7b192633b4172838708661e6c297834a8fd717d42f987eb10472b5c2b08ad09033315c1158c308d3717d4320869b047601f460c48078b7201cc12c84231032099c6028b7c8fff16e403947ef8be61fba3f5c7eb0a5214ac67847eb98fe149c63643f98be60c845a44073858a1ffc03983f90b9e172c2e986410b6e15143f58cdf19aa0fb41f88cdb169e04ec91b812510220c4a3f5c0732452)))) (q (q (ReplayFast.packedGroup 6 0x35ac5674d8f8c663ff268dcd1b156d35e62ef8b0c9ae72b0c6b7c4d7158135ae52b8ac9094226ca6b0c09909a20662434c23f10d10cb61a4919b25fa47fc269832d0292083a6aec1ed1b6d348e3e289f90f8a0d2452042e79a460b9a67dc55b15a11dae3aa876b19f520a641480349aaf3f6413f4d51859a2e92191c337064530e62f185e7187135260df8e8e9a8b2fe46184cb186ce0ad4636c75f0d8232c22a6c9b3158640342a64009801231b246fc00911bd11260048448971f00245c74bcf80122f3a07cc00901f10816004820492e700244b9482b801220aa6a1c00924fd052e004814a9a8300247cf46c380121b0a1b9c00906e50cfe004833e96af00245ab4a6b801229aa625c00918950636004818c977f00245df4d3d80123de23d6c0090f592ed60048bb48477002411d43dd80120f721e3c009078d168e00485a29a5700248f340b7801202da01ac009006934a6274850d1ed21d7a691c8a10a9d346e26288ea99f3002404c8cf89a2f0d8411b82b11851343e19a8f00964713a41658d3d164534365fc83668a13142459a4af389f62bca684c33509a23dd259dc4c71675029600480a49a0b110c3d74d03876a2ce2680c0090132331c16084d119f32e14535819a99e336bc2978df899db0e1c1d74ce389923aea5a2c2cd11211f6e2638b448fa71f4c0bb87da99bf45a4852852b22b933663748f3896f72dec7be4b5d85962d72662c4e91049027604e806e997732ec8254cc38c1e18ba65fd04b204232ee2979054963b398c2f187ae95af2dec7bd4ad395a62c742b18ad695a715742ab8ad2996f0b4c1668990996b40e431490428c4f0eec26686269967166c77f4c6b89d2158c6354cb18aae4622655c4cf08e1325e09b922908e1325627c81e50a3d2d6e5ad8d229927240c26b88fa991f314c4e54c7f9982072263dccc1009130ce5a080ed186531de03b8e8285f3053c17c425d851a0972636d19508dd2dee5bd848108ee455a5bdd15908f245821d9c45300820eca46fc6350bd2112622584490069236606c828891af0a241a5852091ab235468588e091ab0c7471f88d711aa2dec46f856311b20eac274873318d71d6c28748d991ae237446a888711b131860268202848b077c14782448a07140c126858a98b7112c0724c59942228d41e68a24986313a46184c5389ae270a586c5f7161931361529024989331240c94109a3a60422624cc9700c1211e2cb82b5108d176e23a84771eed151e2ed85e50a8d311604c8e8a9887261c2ab8e40988310541734c399046153a618c5570a1d30be0a48eac98570cdc4874a9995320d8a39bc7370a99309e11b832e981f30246078fd6984717b46b94b5d8c022d72610c8eb09862b0a60ec5fd0ab6187260cc341183121762778ee885eb0cf4169919710ba0bd43c78799034e2f4c37a870d25460cb41b086b302da030c0e74c1b867a0b4c17086dd0dce484437487990e1231aa60cc7b906c50a7610f8bf3053a09f2606c3330c3e3032608c237200129ce018801f0205262640382a9057922e64c488b901da27a245dca7306820d2445d4c0d8da609f2604c33d0659301646e8341207930062f283108a0b1e74282816097df0b345d848dd9526131446e4beb95ce164c5754be7817a0f825f2c3ab0fdd2d465a886fc97c7031c43147d7886a1f5a5eac16d1f91232e5c988ca979303b41a48bc8890b110426b8484979f03dc07f803482ab06840aa45338c0614ca4bac1a112e91046208903a83ef16540fb44a18ac22f5a0d6c1ad09412f162158e42970f173c5c34bc3899a3c723cfd2770f3d2f0605c8faa8d470b14351476588ea3bf235cc16d1de905f618c8f6a82c7131c35c40a382fa058a030c1bd0ec9001631981b90c6a0ab492f85b300c2052c0018cf900fe30348dd8d05094e49ac655863d00fa0cfc13f80a3000a32525dfc1391ed92ede2f78c4290d3164c4344bb18b263bba5d7c593185d081e31e8206974b165477744ff8be23c5a131c59704c51036199840c85b30b6427f4ba387260e742374b9f83fe080c0f38fe8973717ac2f889d2971f0144902415581760552084c1a902112e360eb83809717016c0d7934c8bc30a9c2c385e0857b176415e4b878bae17942ee8ee681f3040407c820496fb0aa411145378aba14da5bcc5630c1a0f3427482130a692dde3058e1496e315b467346df8b761b7c99f85488f8315ac18f87c096df0b149d2840c96d7183c5948ca11d8a0aac1bb4b67866a3fd25b1c3671ac64e4a29bc60d079a14da427c5eb109d2d4e3a885a896a34dec7e44b4f8aba084c85b47ff86661ffa5a4c56919cd2d060768e06967b132420883b70851255e2c9859712ad14ce277859d0a652ce62668468966701e499142dd89aa0a22047c2dd011d0c4618883130552127a597d075064e422a595c14f06592a668fe82f2950f17ac9b74a2385a61e023c3c5f10f0e18e43ad86e71445292e2cb87572422288e808850c93fb139c2de89f39846162a4f2c5430bc63e3a4ddcc590df926ae0e284e292e7479c17d45c989d218242e4493b859a3b6a495c443082a083423748998b263ca244bc4f50a860f643df804d17c5224e29e8f8a9123154c2fe92f090df05840b381c1096901962178064907b096c817473f898a20f2249c56d03e90f4e218847507a61cfc24940a18e2e) (q (ReplayFast.packedGroup 6 0x2dac30080e50c3a1e3c9088cfb98f22762671c3ff077640b40fd8008994348dc6d54c9989de1674774445188a22b9a634cae709822c0a625cb03098624225b5cb6b189630e66da89b296d72dac61c80e50c2e406424d8321228e159c82782ef2126084c4eb48f791e223dc1e688e696d7312c61c80e51386180430e87950ece0eec6dc89b316d6275a61cc60101ca18743c79211187218042c984eb2349312e30080e5202d30e663c89d497ff0a448168de71ff12f26275850a978723ec2618af4970707e42904b6b89de084c1e6853496a3089c8734ad387ca0e742344abd8be237f2557c3371a012a1667d8ad2890b1814242441189921042103c63b040d146627b851894a711145e14a0b94164b2a506c63d050619741404a0b803602c431e863b0c6a010c0228f64907717c46ec45618ac220ea4d7c56916d517262f685c889b7069c26d492b899224aa1fcc44707f10836264820c92bb25744bf45bf9a2216fc3e349ad8bb230e24d4d15b1bea0fac8aa408784d6165c043495b8cf6256c6b3823f1b75256e575823f14bd255e72d8a1c838f071c5c148d9828a2364418495395d21314485491381da0d6246cc14701a6051246bcc6915cd22763008d3a902348a429147a18bea479236fc89d14391aee4ab8953155d16be6d48912871f367457340e58aca354c2a880e5071e3712246c5fb0c9d039600185af01ca15945448a0b135a1e8416586bb1afd03966e285510b5e334c6dc800301ca124424686df1eb6283465989ae8d7708a436e86e923bd03966e28db9074a185c01285651a3617ec37e80e50f1e171c90882df1365186630b8d268b5f000c2b285af0c32282c55e895b0d761e865058c7913591aee36e92fd0d36294a2d7cdc51b72154419982c51aea16bc211827f0d76387a30cc5651b8a334c6dc80550c2e00940018551245607f40f28e9b0b361e8430c88eb136628445e48a568f4315446e28cd3245636e402a81fd03ca3a6c2cd8565074a185c01280031a361e8464f8d65135d1e862f587a11021227626288c2902327d44ec87ef11911e8640885950f41204644e89288f431e84408889d922e1fbc44e4811847e2ffc2e186808f4322e43d0480383ae02da3f4c12d02660df23d6c3bb0a4519ee4b284c112e114661db91e0833b0134028819c862f312c0ce431189e632841c98e64861f36cc4de43058776478216ecf4503a1094665c84d31f5107d64cf83411349076e36191e0827f0c641a78111061903963d48456804f148c1db87ac8007076c91486171b8a00945a881db077e0b7407285191a4e1bf43c78731076e0e9424d85f5000615443f48027021e0c1401a81eb03ea07e421b844d0a86159468d845706222af2013c6171b8a00940138b5103b60efc16e80e5061e0c6400183b71a7a126c09f91c117d209442ec831708bb06e405b425185ba0c6430b8dc5004a009c5a881db077e0394187849b027e349c37e878f0e621064210867b096a1594128430f91b20c3a072c2dd0632000c6e281db076e0efc69e861716a2126c01380250aa2147c3d685e3021e0c3c0728801245204fa187c3df0aa2039c0978803061d0c466de859512b50c3e30b8d270dfa1e3c39883a50936106421e84dd190e11745218a8504a10b760018dc503b60edc1df8d3d004e185c5a8849b004a0c4428c830f05ba043c08888d72452185c24d8003028e470405b42dd800634f418889a916a2154416e89451c1e470410f85a106190c462fa80030aa2147c3d685e30bba175c0878310861f076c91486171b8a00940ed83bf00060edc4088b5109360b744d481d1022215440fe8c9509aa34f469385f50fd2051c18785d90c2e349c24d8003083210f48dd8d2b1b863eca187c1eb061e338c22649a9a512050a408cceb000615441d8cd7502961ffa0edc0271b8a15448f08b870bae17942ee85e30d2a185c5a88d27093617ec01285f50006076c361810f06220ec48de831106322a5c40843b181ce04bc54b8c991365076e0138dc50aa247845c385d70bca17742f186950a46185c5a88d27093600942fa8051008e2a5c1d881db0dfa1e3c39888110222138c30b8d2704a213240e884b690231bf43cc870d027e072c8e08fcf062e0cec1b189a91d99076e02380511022051c08881da8763154429191e109f2000c18c8811022238841d8834d869a02da710cf8117da16ea5a8c0030aa2232e53183bb0c4e47842a6c4f9179d09462a68ab6804f37142a88db9076e4724128861309e6399410d8cd300aa000c01a8d3d0c2e0eec693849b25121fa42fa80d711be166c7c680251c42009c5a88a43191e26ec4654e219b72334c02a84f30c2615441dd83b70936349c732821b25121fa40fe8e1f866610845d44d71866a35c2403c807093d38560ea837c99f715842b28cfa9c1f05049ac81449c1b110c263820c96df0ccc5b74e0790961e7a702c5f7031635026ffc4fb0b56398a6fcc2b10b7537be2668de708d611a41da8bce9bcf1334222818b179e0ef42384dd389c6070425d4dc9899e178c07c846a9b8b15842b28ac89b8715946b94c6184f6318413f4dbb898229ba63fcc7f039249243234b5183962d442b28a569b6f3e4c2354db3898a22c26d7c1c7016d369e26182f898b7057c62d4c3b887203b461d4d9d898a242267cc4d119f1365e2cb887a9b23) (ReplayFast.packedGroup 6 0x34212fc219066a13440ea80fd032e35246278447084611ba0eac21903b208640ea809909a23f1c1628f3709b230a20eac21904be46bc0ea425f83b208620eac5cb067607542cd8b7283ab08640ea85cb066a13446a485130cc2141c0ff895d237a097c5d6803318fe191434e836d0f351a761c1813318a1097e19a84d104be22ac1c181331bb1172e10c83350a260bec2db821909a2097c28381ff115626e401981c90c8a16e462b425f8baa236a0eac219066a13440ea85130cc2141c0ff825f12e60d6c15682a9237a25746b5869d0b96153c1e285fb163e1e3c3ca87570e460fec1d58a61136a2762289c1d50fd2141c28985971889251e2b785ba8fd317ec30d878f0eae3b244ec8e5f128d144e2fd8bcb0a25198607d8f0c83ab08648d78797066a1fa47208e5506b607543308e2b070519867208219235e1e5c72a835b037e0cd42688b3f0a0e19844ae81ff18a1390610c91af0fd20bec715c5b7083a16223f4c219235e1e5c26887e91caa0d6c0ea81bf1f8d1fa610c91af0f2e134419a8b3f05f61fa40ea8d2a8fd3141c0ff8219066a05343f4895d18a132967278ce8927f24fc054894091db00cc4764bf18b2e3292595c3330d91266e8ad852f21451a1e71786871cc5086649482188d0f1bec2cd8e5a848b49c4122421984321a1c4cd8b1f139f1e3c908899d9e860b7a4cdc5fb0c3a1e3c37a89cb00e626444588b2b133d1a1e10c8b6b082a266c221868702c5266e10c8b6b0c2e10547f884111a4e126c1f283211c81247e62f8e2b0d95247648e80a9123d086610c89298abe141c6b546c98992105466885d10b9e12d421e8e63038220aa2b0ce0309fb17b43a94219963e1e3c3ab8ec90432276458f878f242231e451b42198c66158427d85ab08aa3fc40f684fd06662c3420d86450b96153c1e2821920321b2210cc5071ad62c7c3ca87230c2e2644752821907f60eac4cd456189fa0ccc3198b0d163e1e3c908856118f21b2650e88c301da2fc22b0c3330ac218cc58689910d9226f458f878f0e62245e05489b28d93273c605899c8ac333442e885cf0e2113f658f878f0bda15843a984fd163e1e3c3ab8e03061e110c38886c91255158658f878f2422165c48b8c790ac1245e2cb89208e23398c3d7859b0e21086658f878f0dea203410c832a8ac317ec48b8561125102a61d580a89ce71e3c3cc92110dea1c343c94e5b8f6e317a72cc4fb1a81395605a82a51c65389e53787db14bd340e1668c3a99f30cdc67c4a978bee389a280c501152d31de2228d028a0b02c4282450b8bda142a18bce8d062d1ff626387fc9877131461d4b238be22c8a0d4c1a918ed325e0948c96874340541d04e4f87d6336a5a2c4910fe5251e4a38b45130529862508ec914c116f62de8a8695e722845794841a45204bc23845138a262e044eb8b1f0f1e397c420845312cd257630b8ea51cbe257217dc1d905f539260f8858a9c8f00741104cd78922335a2a6c5f50bd215342354afd95fa2b32722cbcf0fb5390e21c8abc9b3b05446cf49d1866a0c644e84c018bc617746004d718b3a13bc6ce43f98886131c1fc4101899e006c0808f64989f133c6b843f987f21f4a3f9c0ed189e1fcc30d479d8f3a1f4a720c353224644e471ec24f1a460f3410a41478c860a0a0a1c147028606dc0894e3b97e632a2054c491015138e62a8864901c938de2dd8e358e560b1a622c97d0b2625e259dc5b30fa10b9e27d82e691f3098478a8ea68ed71dac76448f385820a94212827e91e323e4478844111e523e621d843911f1002659d8008815f04e409d80ae96d310545b44af18aa21a540724ae189a2311255fcae115e20f3455f40019c9a3b0c00046c989ce1b22719c82b0b1538c601683c3157516f62de8ca49c5f302471691928da308dc4f240738da201ca716c23702922792715c4d30b362c72713c4cd167d0fb68a883ed22a526a671389a89c530fa488e4a4596ca0f940198a449c4f389c6f583f122a1389e1fb83e91bd936a67148e271b5138a68a88deb07de454a713c3f507ce37b2712d16307d2455a294d16922ba0fc46fb45278a52149c84d4e238c6a47e2710c50100ae2a5a522c5011c01093e12783491ebe29124fdcac9200a2c524f4c9fb06820d144f44ca58bda3292700cf910b1136a66f883eb22ad2a5e209858e8fa7138c25b47d1952e1f4477c8da8815f1f4c0574dfd82b233fc1f58e4d000237f40b78ec081e7031c079886a9bfb3b3c1f58ed09beb00c41e14d5d8b563fc46ae845495e716ac5794bed89f214821d8c3b119d5199e3338bed06f53446266842890a321446884de79bce14a4295913e9bcf423c29390989bc71154757856e814b162c2c68083014937668148da3044e410a6e2c05307850ec65fb83b09b8722844254dbd87ea0fbc8954db5a24a3dc417590949b6723641be4217842e089c85583eb21652d6e5ad8ec89b531f447004d119a2244ba6cec23f0d0122662f688989acf44fc84c852b229d34466f183eb22712f762f683ab0872142a5eac3ab17ba221a1d1c6bd046900261ff8291077613341d18e8b009a0024816809a8f271e4c5ea934496d72dac8c68d109aa7230c2618a2c9a2303945b586210f1e48446884d3b85220ffc52380f701fe1b0a688c991130e27ba680c98713d9243657584c51219116e2e1845a96d7))) (q (ReplayFast.packedGroup 6 0x116e7e481cb1ac205249c243c78e6a116a1a7c34f06990ca61a088f8864b02fc93142ab956a26c407688e883fb2dec6ec41df8bb62b5a0cec47507ce1d9438d8741092d063601b80b910b63c4c045414b88be0f0a038c49d09b901960ce81fc801b007c018802d006618cc31a8013237a01c4155872f00ba063402487dd10960d4c5598bd100f61ef41ae8775105e1b6c0ef88ed2456096400682ad078e052c3d58827253a4bcc2168662801b09643ba885f0b76003428d86cd0f860904032418d8e5e18f431a85dd0baa18cc00f80310066100c8ec818d119a1f0c1f4841d032a16e42d9879f10be153c37f852f042a192c1bf91bb104d0aae31a8bad043a1bfc05a82ab10be13841924071803e46f432383290aa2007c8de80330e021cbc03884a911dd01c600f91bd00660ca42a887010e5e18d42ee85d50c661e6c9af865d109601c437f877523b2233469183270a9614ac16289c7047e25823cdc329003e46f411487bc8e0326e49a4821c895315442ee85d5041208a42a58dc30f790ca655d801f237a18d43198031006620546c881950ad6088439788ef158e284c50b8a150b261674301885f251a3f6491187750e020ca43cd8b5b0952283a563c01f237a00cc110872f0c66084c5688ad510e626da477c9e70426296240ac63516522b1c01288ef102a2c92594c5d50ada18ac0ca813b0c592aee31a86171ad60094592900b0c66039455d4b2781ca2f5a592c5dd040a3ef255dcb1f17ae1e3c11289e6955f10d414681a70572498a4f1c3050aa22f5a447c60705e63d5c8ff4569a4560dde27985690c1e39941bb82ab23922ca23e7c7e5267e26ba3c9d211164d1b1e1a48b768d7f165411f87cf268917960018e5e8a03228459244bd83ee1afc4c344639b3240fc1f79042888b126445b44138e1a1b9c37d879287ab278c4d04247879a091a1dac1fb03f200d2191c0c7194d0b9e6ed908b0456449a123c247045a382c1148db0845b08b46984247a2163744115908484373e0c10d822d0456420210dcdcd045236b2102d289245214820c5c05f00f610ac962410f8ad63572080c9290202042c30980f8821707545b540f9820217dc085863508862d9c61686c716d603e41238d4081f3042c616810116ce2dac22186c70bca081407c810e8217149408585e309ce062c6e480f901a20e942448cf70a1d062e44783370435042e28385250216062c12382e70102305c191821a85cf1b1c2fb8d410041091e1da8dfa83171b1c8de81950b6616e40c584191bf5062e0248c7b1c0e02640ff86da821711142f385df0202133c2fb85070a4a208c92283d50216062c55d8463182e2abc10dc4bd10a61fda085c5f70042042c10d85b3048d040601084fb0f2e16ac7f884551cc6104c08084a505ce17dc3638500820313ec3198503066e040470242e78bb20b9a6a2cde11bca129c6b645bd800616f2671c0e5109d1f461f287d0979f159c6ae441f83f2133420f8bcf19c533766a289868b6b16d43f047e386a6012238ad2810e2a120421887e306f12dee5bd8cdd1b3e11e46a64cdd82a2089c66e4b7ba07e11e47a345db8bb62dea6b2cdc721b60fac86b48f9856a23e26a7c3530092100c37f8e3d119935260f6831504f934f600d8df49a4b42846f9822b22cd0dc61b8846c9a3b062c2364d039d2a34741f58e9298ff016402f8dde98b710d4219913a97f72fec1714c57a11e10c484a4c4f80062dca2c3c5870b611b4e02e828e8c3f1b4c30f827e988b16e4614428f83be0a3c5994bcb899210647994271800209c41f381589707251401a81fb004d13e627c8b828783178c1e0818a96ff18d42648c8a922713144894b618992105481b4af38c2636e42b38cd3062201547c34a838b2a35c2530c4430c6a17dc6c68e608a9b13d473143b988862db46db83b91a7a153252ecb8707be47824b9c4d11ec51e762f3879c92bb0edc1df8d3c8e8b11043a247e78c26115425287e6914b259426288a4927f221c6358732923b23ac56089b314ae340c55b48078c2217cc403830c8d5b053c70b417ba68a1b7437292fd0d5a1b140bd8237010a09fa46dc335069e3852455c4131a49198619a81d90cc120a621c8609176d0dce2638372902b053c52e47e98f5e398c2a18f8f03820cfa1b9c4430fa5043e0878c5a82bb398c7c787af0b5a05741b9479b8bda2dfa364c4150f7e380400e809a8d3b165c8e746859d3e2a4a2e5caf31fe114063198e588203024c0804019803238c2223c6350bee110c20882d9179e20a220fc4cd0a020ed4209826f0851021e65689d880430864043833709a207545b586330c2e141c6b5855f00422054322402181320cdc26885b30b7215bc2818021198e1b24121820301f63d92043c5071ad6157c04381d50c2e141c19082f583fe414a043c5071ad6157c30b821903aa2dac31985b30ade378c7f881ed08320bd44ae808685eb17dc4d68dfa810f16cc0ea8b6b0a0e185c2b784fb1cc635ac2af8b1f0f1e0bd4043844685eb07542838d6b163e1e3c3989211083e111c5b08a83123a24fc4b29345075602a46b2868505ea24c2289c24d064513f61258c2889b304e40998b84888f13f420fc67b1cbe0df66a789bc83ab24a40ea436d866a05347e380f517a1097e929837c83ab08640ec825f03aa086419a8b0d2362012407e8c4f083e) (q (ReplayFast.packedGroup 6 0x754634419b876a09440a984e703aa28e43038b1b14fe0d2415f85510336052499486fb0f6e1e8c32742bf81ea0ed415f825102a6075451c832b046e176a15fc6f70eb23b220cdc251147212fc05680f5076a02640a983351ac2066c073851307ba0afc614823714fe276c4ff832a89cf054c07a83b50a9e094458a8a3301ca139a289c15301ea12fc8d884b689cf09440a980f5076a153c58a81d9170a039c5ae89d4876b19ec31a80f504a225fc0a984bf124240c43d0897884a30ed40a985f301ea0cd412843b582a603d425f8c8b01320ed402487ff06360efe00691c6876b0b1493b438f8c6e15020a9c153071e0efc0a9838f09ce03d404c83b50c6e144c3428b1f0f1e1d5c7648aa9082a1efc7f883a500162a9a2a0c85306f9144e0a9838f09ce18dc2898853133d144e0a9838f01ea0ed427fc337163e30641a0878f0f32072c37a870d1ac213fc1b044e781ea00d41da8b1514f2139c4ea44ff856205246138c2889cf03d401a88d7059a2cd21dac3b5077f2aac07a8337097e276c22d8a7e876b03d41da8035154a157c6c843b5800603d41da8035004231a21dac0e5000603d401a80211466247c53c87b10dea38ba1c7c15312fe03d433d894312a20d041c784d3076a24cc62780030b362c7c58e878f12fa1d5c0128ec912f10ed61728b6b0f5e178c343438f82a625fc2fd867b128625441a086510f621bd41c789331c5e2daa1c7c00317990d56314910685770d241a28a4882a717cc07a84bf02a609445ac863505760c3e6dd8a5e857703d425f8b590c6a0df407a84bf16b218d4342826f8682125a128c0f51c4619ea0a9c0f5066e09442cd815312422544422860512d5025604a83bf0851094607a833704a225e42b685bb0562054c490835112a109460a980f5066e248433d895104de2fd49c282b1046e05242dd89e50ad60942137c3511241094649082cd0c6e15446218bb11305054e07a8337128503d625f8c870c6a054c36f826f071e08642a08251166203d4452833311ba0c3c81e8c0505962fd46678a2f081e1b849c28293086a0aec0b887a681eb054c137838f0432150464382510b361b7c07a88dd068a0d5448f890d0b3a254c2b585bb05620d84384921118f20c3a07ac15304de0e3c10c8541190e18d425f8b3101ea054c137838f0432150468d86df18f2158c37188730eb624341b3810f12a509460a9826f071e08642a086df190e18d425f83b5121a094446e8c8b114a40f4303834910d10946137838f076a243427581530dbe317c3d887b30dea0c3c81e82cb09fe25a40a48250876b054c64386df050240f21aac7b70e1a054c2cf86de8503181c1a4864f0f621bd41958e2d265109be0a986df0c0e321c31a84bf04de0a042a08c8b114a40f41a483550c9e1ec437a832b26521a6c11b814913ca24321aac26f097e0a042a0903d190e18d459880f5191622940a986df0b36153448682a38d361bdc8f48c788503054c36f8281069240f2140cc870c6a12fc5d482810b362dcc71c8b6901c90a06643830f207a1534593426f82a61b7c64388dd04de15045b584f50d0e40f2137c1530dbe2374187856d207a09bc1588cb30b7509be0a98a2f0dbd094664384bf0c6e10dc2e18f8f09762434201857d0ede47a40a98c790dbd074e25f863704a219320a9cc8703a60e3c31a84bf02a62cc42a09031061d093644b84f50a86093456283bf0891074e6438635097e2ea40a9c30f02a615440018d190a81054e0a98953207a0b3431b8d29071e34b40e98540848b18dc5ee42078ebe1b9c171870d1d4e4e4c0d2802282a7054c46e833301ea40f4122838f1692081a133c00317ad091681e82cd114a321c31b85e5130e15043718ce70eb61544679850d174a0e9427386c91219054e64381531bfe24320a9c245097e321c0a988a5061e40f416680ad04ce0e3c5d885631a35099e309864109e61f94151895d10ae07e446f4245861e40f4103c2cd0a82000c0e9cd271669057e3dc820a82a709641ae833881eb0cd418740838d0a0df46bf8956807f122c67740058bba215c002851f23c2108c8de84190092381c9438646800b18ec31a8633006a09640028809010607e4133851b04de2acc7ec8429174e100c8ec9289119a4b043e18fbd0f7a1c0c42f8433007e054c5f340838c660014404863d0bba148491484230506106442540058bba18f4002828108461482002c63d0106146c31a803504b24dfc07a841d251246ec02487c31f7a1dd43ee8827000a33041c4885b06aa1cbc396857b048903d601a825926fe107494480491f7a1dd43de87290fba16cc0d080c310be33042bd842f0da61cba041c5b904fd00d62fa83370132020c5c28d6101aa00d48da89730bba081c11e80b523c2095c622403581ea13d442b81e3076a144c01a40f5876e22aa041cf41004a15b4366808301ea2e0a041c4d1066e17d40418c07130a191207ac6cd004a074c2a7809909a20cdc07a819b02be187c570841900922cc2366c09909a20cdc2fa8031076e13dc59e852125122494322454f8a9e198e2b680248cbb0264206454f8a9e176e1628c288a9f3d0449382a71ae9152e19b8b3e89c30b2c17944a9867a125e24b80e7268a1b7490892fd0e12345c362449789a2026419b8b850336072c617445b8682026422d870924221bd49a28c3f1c2d) (ReplayFast.packedGroup 6 0x55620e818f1cea19f433f92e100ea02ec95186b502aa3ebc45080ef033506765e98f508337423c02f80531dc6425462b81a7010a4e3c43582851ea206f46a1419180a63b8c0b680c921261b640c2418f80a63b8c20e818d8f1239d2094cd4300a63b8c35286a1025241fc11d829f165d04a60298ee3019206843528157093a350c0c690990252422c152818f1766423a0c7c1a100ee017c2198302831b0a84156907f0252422a0c2c419211905be0e58053091205020afc8a1211d04a60618ba082071d9475f86d8810b11d42408085212500ee09b8daa802300ec00840d9a45236aa069d099051a41fa051cbc101721a0a045c3a10fc1014e0698053025a3fca029c08b01a604c46d580bf00a6423401d80a314e6046c7a881a32392423c433806f158219bc24080cf0e1e425427184dd038212747d78fcb178a05bc84880d5883a39d2045c0d501a631940988dab017e022c0c781911661022e029908d01a604c46d5803b02d6035473a808b0cfa19cc9f18bc1212e219c2b58b651ea9035606980a30935034e84980a31a4e035484a86172126014c846819d116e0f8c847405380a64cfc84780d32126036484a84750251036606980d589c614b40e28e0e81a7028c24d841901a603542b6862d0bb2036206ac0d30146046c7a881311b56126c99f80d5211d034e99f908f083242441c684231cea108405181311b56034c0298c6318ca057c84a8645020605ac0c2818d1f5d057e0518dc5072e106406cc4dd09c6070421e40d58ada425484b848107e22b02069c0a31a7a034c7a880d501b24cfc847805318c631940af9093093604c46d5819b01ae1454316419b8c46425c1f88ac10902425426e84190879057e23c812995820fbc0944145884639d2094d1bd1b55028e0af80a3211e4cfc6318c65167217642f38822822f0adc0108d548147057c63b9093014642345b6819a8147057c849844f083242441c680a3022e36ac1f783d313564252084c3ef0211028e051815f24520512051c15f2126028c21184191cea424409481151b563d441f78479021304145e040a3a12642345b691bb0146045484a8faf1ea211dc084876482bf119484681311b56113c0968ff302be0fdc433909723920f8c2b385b911da32a20cdd1c9211e0f9c560847908ea3d448eb909482bf02fc01d806f0ce21c4c67683af211e0e148e4415da67e423a07ac9751f5d02b60d18085824a3d42015c02b04b2096c81085e120e9020e64a8eb880af021402b80f5015a020c11f82b50de5054e2cd8c5e81eb03d40a9408381ea020c4ec40f580ae02b4041808501ea0a8c0ae40f5815a015c042833d1f7d015e0428057015a267c1658a4905761512041c057010a0b9405680f502d6057c342830f067a0b4c0cd832b181208e41be80830dc20ae4667840f1dfe10d43d3419b80ae1a1404280ad0dea1c242cf415f810a057c20a83490502166c58e858d09a608dc8ff8bab0655057e0428057015a29242cf8cc9123d021604280ad13de057c1a08fbf1321057e04280571401057602b8aa8810b05740af80851a31057e07a80ad04b2057c001820714fe02140128b150336155c11f8b190fce2c6a0afc0f5004a057c056805703a629fc555820713b60b3432c8ba517ea05243688b1a83a702b42fd8b1f1cbe1e344cf815323360d04725848d09a6166c4de8b1d13b240d44d9415f94f22c544ea8bdb08a226ea042c0f5010a00942a8820b03a6057a105c08501ea009420a8ff10add057e02b80ad14fa2c6c0af8aa883a7015c05681d3040e17ec58f89b50f322a9453c870d0415081e02b8a7f06822aaa0e9c0ad03a629fc11f819a83a7015c05685fb163e26d43cc83911549066e02b80ad0c6e23e455540858aa217cc2b5856d015a015c0428a49133e29ec53c84e906ce081c423408580ae02b407a8637033626945528987059a24ec3718ba5074a1d6c35b8367010a2c5a0cdc0ad056a0d4410589d713aa05966b1836682bb015c34280ad06fa07a4187408599a21efc04281870da2098a0a9c9a500af015c07a8335015a09640a981651c4607fc18c8c3c82a7054c0ea815d01ea015c05686170c6a0cd42bc8a791466066c2cd8c4101ca2c4c34d92fd0f1a27ec310419b80ae02b453c834902a6123414087b116261bd434d415d81ea015c0a9819b23620574072419b81ea46c402b91af02ca054c3888b1f0f1e1e34908876d2336066c4ec81d313ad066e31b8853130e29e20b2c0f500ae18d425f87a082a7054c0b289da82a712fc07a80570c6a1e840a98b1502cb03d402b86351a1d054e25f80f5066a015c31a8b31015a29fc8d791b102a615446a887e9163505768d787e882a712fc02b80f5236246bc0ae84bf01ea0cd402b86351662388c056825914fe2c6c11f81650b76094c0a94165815a096453f8b1b047e05940a9c1ff1869015e056825900ae07fc0a9802501e9054e056825900ae07fc07a8335097e34245988ccb12b63ad48de877480af02b407a833504b212fc0a983db1a122cc44ad8c3700ae49040e4415386fa0e3c6348e3917ae0c3a056c251015a0f6c0a980f5076a153c1c78c68815b0afc07a819b02a60ed425f80ad0632026419a88db16ae0f7693a837a857f054c1da84bf07b9066e1da8153097e0afc0cd83dd815a2caa15fc15301ea0ed42a7825107b6))))) (q (q (q (ReplayFast.packedGroup 6 0x334a01ecaed007a000c58f878f24223e5201ecaed04b2287401e8db919a601544de939520321154072403d95da28745748c1d0f1e48443e4403b94be0ad41a889bc80630ad41a28e7a805b1e1c043402396322824011402b815a3cb46b340239fbe449a008c0111fe6008c015802c8047008c8e4839d07c600c484680ad1b56014c1fb83f5212e424c06880608057008c8e4801f00a63b8c0568dab00223fcc6318c6500563e6c5e080c11cea41fc21286890ca6026a015c02b212210b4018908d071219bc3878d6f081100c699f8023806200447f9802300564244847838d00a63b8c08e8dab024200e4849810907de39d405084230e261474846403180223fcc01181b7211e00c4849847509c64252018c0111fe60484011c0ad1ea2423c015909100a63b8c6d58039007600c40118efa806300ec0188dab1ea200ac848908f08560fc484b80531dc6031c0088ff30056424403d8c6318ca108c2108645011639d405c8b9d178e06bc7d7908b03023aec400403b9ea2423c0088ff3090200b2018c0531dc63d44063802b2122423c21580111fe64234433803d005b14b484a40238e361c7c8e88677013a21aa008c011034e014c771802d004639d2016c03b005a022400881a7005642440298ee30062423c05d818b00de4a8c0408866806300c4042406f805a014c7718089211a010400881a70056424405d818b258619cc0378efb013e36aa018c02b18c631948e4839d00621094322818710dd02160159091011242341c4801100a63b8c7d784a70d721aac120885a81030494042819c80c315ac24d403b80564244044908d0022014c771909301023ebc055849d00c200ea055d09300a63b8c01590910022022484680811f5e10b41c4803b01561d3426d40ab837a134c0158c6318ca11d45c8908f23920f8c1ce8b9505ba0b6a040c0c902da129c36c8bbb0d7100b6040802d1b56074c04fc085002100b6044908d005a0fdc055402d811201a41428053211a00440e5809f211e472401680b7017e04f204fc0531dc6010404f806f0cde00ac848842d078a092438a8f51019e41fc2db8de7015502fe0159091037a3cd407a4081813e014c7718089211a01040159091017e3d440408dab01a6423c433810481a70a148e483e3158200b41fb87ab212e422c29d82992131020605f8f51050a022484680531dc602040648faf00fe06f43c5908f15820f9c06a4081817e3d44067907f010241d414985b72131020605f8f51019e41fc1428089211a00440298ee3010216dc84c82992116070c3c5908f01a6040c06ac1252125034e0298ee302d605dc8138e74819f0a2c143828d211641d484c808105fd02fe0298ee317a602fc6d5819b01e502fe8e88675013e022484693e30157425c045c5b90b66034a044c1cb00a60224914813c811348a46d580891f5e0164055802b2122004421681a700f60c940de807f01a902266d580bf00a63b8c01c8059015600ac8488011085a069c03d8c65094e1ae494580cf0cfe233c3578285039a0d74159907f0b720b1c0458259011239d206ac285016d02ae0298ee302ee051201dc05303960502008c03b212600ac84880531dc602ac846804108a60e240568dab07ea406c00840ada5124082055c0d90076424c05583ef02b902ae0298ee3084639d40bb820a807702ac84a802b212200ec847842b00be01ec0298ee301aa423443383e9015a425c2dc85b320fe4264061828d271e4b843c480f3a46e39d206ad095015600ac848803b211e0e3421580531dc610842118e750f1219e4387840b01aa02b401140d58056318c6328dab07e2425c2dc85b30c8a32a440580550a3609b410040aba12a014c77180ab01aa36ac01c80bf00de19c497084230319035691480ab815602ee05d80bf194239d2055c02b212200ec847842b071a423405586b10d2e19c40298ee30082017c03d806f1b5602b49c78285024a3d44063810701aa01f405b8daf0382422c7d78343260d03560298ee3211a010401590910076423c215838d015619c40378dab024a081c73a40aba7d600ac8488071081100ee029803a814f374c26e403ba3920f8c26e84c917463c4424d402b9142107473a802b1fe6014c77181770832423402081551b56219c051402b81aa1064015813700762284433403b80a600ac20c8ee300763ebc0b981371b56423402080a2807701d401580531dc604847a880c7096242540d88a6b050a22848478c5709022e7405c803a807b0de4240869f0e3e02aa015c0d500563fcc0869095007a03bc7d7403d80563fcc086909500a63b8c0bb909302de071401e8693032100f635981288057424c0298ee3007a36ac05c802b1f5e05cc3488184805700f4201802b0962425201ec8a1030a423c849811d1ea20f9c847838700a63b8c229805f007a01d4063847902be324414a80a710d603cc35386970d3e0b3c38987430766224424a415f88a600f46708716821b014c77190930176069c0bb81cf08321acc84692c30eca057a015c02b212103d60298ee3036e06f407a8ff28057424c6d580531dc600e46318c65083a106c20c8e75211a0fd4051816b02ee05cc7f98faf1002043475d907f211600ac3259098820b0414037420b81b2014c771803d0145081e0298ee31ea2068c01141d39daa423a0cdc0531dc6063e5e9900f0d2d) (q (ReplayFast.packedGroup 6 0x34c3d4887c81a710544e18fbb01a506164eb80030fee2c7c3c787311a7e165c2c9892113b20ccc5958a971396245c01e40f988861f6c3df892b03063e3a054c9db00062c7c3c789d50152184c7f8884f00ae105407c85608153000c3fb85970b2624844ec8333165626cc54b89cb163e00f433480a882ef270c02b8bd5007905be1e689c282cf2a1c2ff89c2808313ac2ca82cd047e261c1988f190dc61b7402086b70ee24bf413181f70afe160436280bd02e60a6421781ab25a9057e28c8b8281d703b401e40e980062c7a055c0e9007f29fc0558b0114ae03ac53d85590bfa186c3c687390f2a1d9c9ae878f0e62015c01e881b103e299c1ac83cd007e477413b83a7075a031c0d8815f018e206c40f83230d2e195c4cf82cf1669057e1e682130a6e08cc1188535051a10d403684f124d903ae05580e914fe2c0401e80151b7200941d288d10e7e267a074c0150ada03a453d8d2d030903a652b855d0a4a00542b680ab007a295c68c8a6707c6122c1e6917d227a04ec7058fff045a0c744cf89ef1cd231e2055c99f01d229fc52b85650156057c53d85fd0c361e3c908801501d60e641ff40eb81d6267c0748a7f14ae1594055815f14f617f430d878f2422059c17180e7002a208420f800882cf03a4012801481d7267c0748a7f14ae02ac075815f14f6250c26a816705620ad452480e914fe295c2b280ab01d6057c53d85fd0c361e3439c817d13a2058453383731ece29ba0b3c5650bfa186c3c7921105be171c2e282e30f1a1ce43ca876726ba0b9440f8231046a08440368a67079a48342988487086a06c43f5415f89be0052075c0e914fe295c2b2815e81d300542b68a631a5a05dc0b740cf9b9618a46eb40ab802a02ac53f8d2d015629fc00a87cf02dd02ae0558a56802b295c0c38a7f002a02ae2478a66802b29e40c38a7f14ae157c310878f002a3acc4cf401594f2267c0c38a7f0042295c2af818d11a203b401e84cd14ce17fc30d878f1496250c00a8a4906660c642fb8ceb0c8a325c323401594ae29e40c38a7f0abe00844cf818d11a203b401e84cd01ce299c2ff861b0f1a1ce43c78747242203a407582e51036207c0b383a50752320471384c3107e164c2848a7d059e00548e880cf015629ea067ca67019e3fc20b3ca5714f2267c0c38a7f0042157c0c6819b11a203b401e80e714ce17fc30d878f1496250c3ab8a531042317453e8633033a29ec27d81b71c0a006c1de8097088e059c72641b78b56140a0cec55f0bfe186c3ca8723230d066e2af818d11a203b401e80e714ce17fc30d878f0eae072c639833b166a1714164850f074a03447cb85d90272408a0c6ce5701ce06345248e5f0c42250c3c78799170a1d5c38681cb06ca0ac47648c2914fa092c67c418d83b22e1472f8942830f29e40c38d0b14ae29e44cf8a7b031a38fc0c34191856a292c1d1418d8aaa13a42f9803d00ae0eac44c869d104a29f44a180ed0c6646d4468416f831a29e453d816f133d063653d89ef0ada295c52e8a67079a062e7ff8b4e830f267c0c3856314ad061e4f7887314fa267c0108a7f021e05bc53d41859b7226bc1c9817786ee3b120b7c9ef0c16084c7a1889114fe089437582f313de0cec039816f063e1ffa0b7c99f1286343463c415f963e1e3c90889ef18f2267a0aec3ab18d505569448810828b16546714141943e31e44df412984e600145d4411d842a093c1238d22821b448c88f83ef1bb5042627b8520820b2d446ed41039d12307a07acd590f6a14ca079c4c50fe50366185849e81ab12cc46940d39c72335a067c403191903264ec80bf81ca35f205dc09b1d1502e61098010815b37e49c640ab879a48341918486814303b4484409fa37a006c02288310281024e049827e813b37a411390f280df360c6f4403d937a00ec573803d1a5a01ba042c03b15ce01bc5b8803c807700ec01e8d1900dd00ee01e8ab70ac60214549803b12ca17cc02b8cad15d618cc8da88f514be2fd49c282370292053c4f28ae2810b00f42b5803d00de481c01d896506660c6c1628ceb010a09ec09b8e3a81173ffc815406f943a027457b803b12ca022c199803d00de0c7c008886d062a09ea04ec03b12ca00f4045856b058a16ec2d58aeb137a2adc04e8ae700aa1f9204eca1d0ac621ca045ca1d007a015c04e808b0ad626f46c48d5d17d50276045803b12ca00f42b689450fca183c04e89b90621027650e8a93007a15ac2dd859b1dfe26f2045ca9315d228744de80898596021e63c8cd90db9021601e8085063e0e0a042c03d00762594037831b14be0dec19d89bd03b2196447a814f16fe2b8a037ca1d15ee0bbc030803d807a0214573403d95da00f450e803b12ca180442680351a6e23d430e878f0f1a1bd48cd806f049a297c571814f265101be5768d37007a2874300861d0f2a1d9c02b884f15d62dac0378c9915d10216576803d004102061a08c4e807b297c5768003007a2c7a037c03b12ca2fac6dc8055800a387a01ec78f18aa26f201dc03b1526015c01e8ae70b2e015457685bd03a9015601e803b152609644de8055143a339c2b58a5f15d2261c5fc8d8480ab00f45738ab70ac626f42cb82e518f221cc3718aeb0eb6043c5c08ae8807b00f401d8a9304b2015401d8a93007a2dc450e856d15ee3ffc030c31f002101565b880538ad2) (ReplayFast.packedGroup 6 0x3ac20c5c18702ee17f40a282c502ce1ffc79b82fb027204ac09a88c31f4223ac0c58d3b1bb20636248803c83170ccc3978ba905961f342a882c517ee09640fd81f90a36305468e8eb105ee00f42d9841b084a06bc68990b9211239fc85590c5085e09720c3c18702ce05dc2a885fd06660014586803d02e203b47518a10830f059c0bb85fd0c2e35d42cd8185007a03b417186e30dce1d9c3cc80051c3e2bc434a861b15be21740bf418597ee232a0bbcbf702ce05dc2a78185119600f20c2ca350596242c16f86e50e6a244c57d41778aa2059c80c8a3482e3015c5a2803c82df084c080416781a603264ed801700160b14064816703aa27540b6cdb90ace307c0729229032a387a0b3c01700160b143fb817d06320d343ff40c981a6276c0058017019200144ea818503a903264d989d701a6276c00b800b06662c3401e8ea5019227545d484c9139610ec4e183cd191e1cf2064c0c913ad034e0058017066626cc06989d7063e0ec42b689d50192485c2ea8838828b0bbc43686a282031ffc5be801081a71f040054061829e02aa029c0570f09002e00589d700a6018405489db0006002c4eb80530152276c27d85ab1cc6272c22a8237002e02ac4d281f509fe2c7c458878f029e1bd419740a99fe216ac27d850080c3002c4eb8053179e2754010810f13b5014e02989db16d603944ec800b13ae1fdc03080a909be275461c85930bee1884609878f1c061d5c31a84110886317416c83a51c8902a630989db1366005c3fb8057007a3a9444c862113aa1e3c2fa84f31b72334c3988857074a25740fc88df10f901864d98017006a30e44ea810100ae16fc01e40538016275c45b84990016275c4d989d900ae00f468587cf13aa158c44c400b801615744d9400b934a005c12c87f10c0601844ed8b1f0f1e1e343cc86f523361ba4386800b13222dac62f86cb0ae216940558fc9271a464c6c081a701860a3a005c06113b6269400580a913b1002e00586370a4a01844ed8b1f0f321c343c6919b0f1e1cc437a8603134a07d462792150d320d842cd85a50b4e0ac406180531d5e251a029c0ab034e134c4ed89a50fe21fd411b8ad9065e0b5c0a4805302da053c4e5874f041e0d6401e40538fea069c3f888cf2516314c0ab400b80c2276c58f87990e1a1e348cd878f0dea17ac4d287f10fea02a44ec81f5189e48542cd85a50b4e02ac7e4938d0ea6069c15880c3119e4a2c005823715b20cbc16b81710359002e02b80170a063abc4ea8c6100160cdc1d280528153167404080aa80c302a42b689d500c226cc71f80c9807a0eac02b893f138502a668c8061932201844d9856d13aa270c5bc87690cd61b1c05540619366270c1e689910a4a0f8c0c5405381f2380a00bc0d313ae014c05489db1242005c2b689d5136613a41b387550ec2018406485890b3605144e140c98152276c00b856d13aa24842cb89b30aa2175c0b380610152276c00b856d13aa034c4eb892106ce1d7c36a859700a6269415a8261046e16cc2c640618152276c00b856d13aa034c4eb892106ce1d7c36081ff0aa2014c5b2816f134a018406482b50b0a2644118831d197505be06980a913b6005c5b2856d03fe26cc4eb831f02de412a030c0a913b6005c2b689d501a6275c49083670ebe1b542cb8053134a0ad413082371105005e02980d313ae02a44ed89210c0605dc3248837002e26949ca82b51d5e166c0fa8e7a802f014c0bb86490152276c27a872b01a6339c00b899113ae084c030417782ee034c4eb89b313aa155405489db00a609a402b89c307c60f348bf8d05191d05de06989d7136627542aa84e917e22482069c0530152276c069817709f615ac71b41778b56014a069c0a913b605dc18d80d282ef02a478889da82cf485c0bb40d38152276c087805393b202a44ed80d313ae02ac0c381670bda014c4ea4187924208fc05489db0ad6183c316859506360ca44d2416781a6275c05489db116e059c24c803c82cf02ac65b899113b2034c4eb8921047e02a44ed89c30872183402989d509d61ddc37b832a81a7149405489db13b224844d9855d01a615b4055823f02ce298c1f289c3079a4374249825482cf276427789210b2a015c01e85ef0b3a1a02069c9d913aa034c05541458c12157444a40c992420ad406440d3924208fc2ab859d0ed503264908c6d06cd02a605489d70bfa24840b380d313aa154c2cb800b150e0e9402b8e0301f20322069c1670152034c0a28af113ae17f44d9861d0f1a1ce444b89cb138630e47b341679242185c0b380a913ae009469f89d482cf165c01289d4815317ac49087f10fea059c4ea85970152264410c81d50c0205ac4d283450202015c3368d8712da2abc38e40a982ce000c49089d50b2e185c2fd8b1f136a1e3c4ec86cf08aa02a411b8f071349059e0698db88193039449089d90b2a059c02b8e0313aa27642758921015608fc2ca84c70886061c3b785810806383423789c3074a17fc064418781ca27643c8875918ba0e946c98b6c828b039449089d9015608fc0a285fb00ae380c0c389d50ffa187470684e50f1d061e490814500ae380c22180e513b2165406980091ff2383424484030c421e3c3b68cb91b72275a069c9210c2e034c4ec80e50b2a0eec02b8ea5182505160a289d881a70e942fd8617077626cc02b803d1d4a))) (q (ReplayFast.packedGroup 6 0x49b2130c0750e49097603a8c7c84b701d45ec425580ea2e72129c0750d19094603a88ce849b01d49c7424b80ea1c9a124c0750cb5091e03a87a48483246c5eb893c816702cc10f423f82ce2cb4055423d81da1cdc170423b8be615b431683b1100a17642eb888d23c213542648419206d08e624c809e845f165c3c34047a46e011a116ce5301da2e22108c3552215083663c8d00819f033c6ea420b84b640ca100c83d207107e69449052817302e451541f7a29614ac89d41dda06e178c2c7404180ea010204dcbf31c92088203dc557170101e620c8b6510a101de1ae800a80eb01dc03a80e900ea17ec03b80750c3a30742a880e51aba21fa03bc0ab0f1e1bd41eb816680eb01d441a80ab00ee01e45a186f723d201d44c3800a80eb01d403b807b1112219404f88590882034c24c8057095e1d2c37d83d7015501d644481f700ea09a43d785d9101d01d65bf85f3100a15ac43f8a45082a01d42d98e630136178c00d8b6080eb01ec03a80791d0a12942d981dd1cf907de03d807901a602ac44083d70df21dc42c185cd10fe21e45a487ce83eb14f47c041cd9252073207cc3a501f1073672f816683731054106416fa7460a0a0a1cd8b040504560e2800a821b43ac88f835f2011027e18f809e81eb13346bc846a809f0f0c0278282808f0a0c0238b9e81d7282c8de409f81a618c42b681f71986481c07a8a3302de18c42b681ff0c6215b407a8ac9013e07dc0758551240e28cc1658213040238741fa904881eb18bc2ec809f03f218c40fb80eb0aa217546619207021a04541b3893301ea257a08ac75d0ebe1cd43738b751422073451288870079043619987ff19d6322c0dc88f306b503d6165821303ea38741f18dbc813f18bc2ea92070c6248a42b680290286027c1a5846704162b2466183df03ee15442eb8b31042216e42d98381171a045427183f91aaa10642c48a33021a36d410480f506922a02108c36b11b1082e0fb84e9074a03ac31885511049081e19a8c0283ef18c42b681f683f312fc234805683ef330c9038a3501a603ac31885510c5e17e42eb8cc303ee3acc5ba87b10dc61b743ad92fd1d922c5c05583490d8a08dc4f941f799862c420aec3ef209503ae0ae862f198607dc07589bf0ff607e431885510baa15b44db89dd0756027c45a84c523ba1ccc3ad8cf312460ccc67587ff166223cc22e40eb83ee0574661809f01d6242a0fcc15d01ce330c10381f915b9081e661815d138a03b404f88fe83ef18bc07381f682bb18bc07385d9166e057401e42019986481c0fa415d81a603b40ae809f11f507d6109801103930bbc827409fa40e027a0aec0d301da057421c8631240e15b40e4809f866a0764601809f1b650726591890882bb039c6618631240e15b40e4898f132a262c4c981f9131a07d421c848b0756131422b815d0e650726073862f0bb22cdc0e441f98c5e07de2ec8b36839300f4318856d0c5e17e42ea8cc3240e03b42f88d0f118e22fc0e488bd087213a40ae8773059a22e20fac62f0baa481c68788ac8393264c07688c481ff00340e440bf817e186205dc4cd18ee00241dd80ff16da02ea05fc0bf01ce03945908c38817f122405f80e503ea2bf478f8c23074a3e5a0fac1f5017e12240728f9700122bf41d28c231e3d07d624483bb195502fe05f81f500ae12fc24480e50c6a30b45a38b6d01ce0e9457e816716ba46342e08f1f077217e45fd40bf80ae12fc2448afd01fa11c42fd83a5017e015c1dd8f1e83eb2f0c2478c2083a7397439941cf995218a411741cd839e0e940e641cf899a289424c8b6d08e20dbc07382e30dce22dc51a8f430b91073624c88b7146a337405541c5930e02aa014c02f005237bc69e41c189d22fc20b2c1651d4d06f618d8646836f13140d6c0ed033b0b8c41283c70dc9066e20a80a70f5d065e3ab8ccc832b13d4182417f969a33920a6c4d1032e05345c88e9882ef17b40bf40a38ba205da018c607006100de01b80a281270cdc049409589a20252041c8930105052e1cb814a83170bbc6a441538bae054a0c3c7971c6504a614888ca80cb02c431e863b047a01949c88129040502be09980ae82ff164c5e441778bbe26b20b6c13b1081054e2e78c00815b1f3c0b68a35028a040455380ab02ce315438487b102a602b20b6c1450202059c0b680ab07c605dc055817f18b215741a9915a830b1674422417f94222b2c0bbcb7718aa1baa0b6c10100e5051608081670aa215b42b38321028a13e4110801102ee406451a85fd139e18720a2c5670ada0e9428a851b028a00440b681779e6228e20b6ca47007a00d40558fa10fde03b40bf8c1b1eb905162118d4882030b1402a856702da15b451c8b19042604040a2818502ee059a0c2c6330de21de20bbc5670ada2c6451c860b04260b2c19d82f30dd648440bb854f121d05de1998e53161a00f20a2c0550ada159c0b68a391632084c0808145159e0b145fb833302ce3cdc17d8139025604d4487872f175205dc076803d030a13e41e0846c830b146c213840c82ef3bac69a83f51dca146c76b4055866635d44a2800500aa2ea434a82c5066610946ab416d858a05b4162814502ee061c0c583b1030a00f40ca8f3705f604e47d0855b1a26430a0cacd75055a16c43198e1f0d29062e2a8818702ee17f40b3818b0676198c4618fa1182a) (q (ReplayFast.packedGroup 6 0x2b0c20a91b502c62472052c015004e090c476810b002a009c564835d01e601ec2928643066e09e41368ac107ca0474055834109d2180c32c82cd130e337442281490dc21b741d2859b0396466c55e80ad014a194421b805108f611bc0ac88e6823b26641ea88af05f226c420a81dc821700540138ac909d2180c31980f30be646d447580150be62a5c6688ac3007a0d7421d800b01da0b8c36e8abd015503fe00a831d09ba35cc82840cd8c062c8c10982cb068a3bfc2078d7f01822a642d385a5019a0982079c015004e01ec56485570382257a070c027002901ee03d89b281bb13a41a482d30c06084c2ab86c7111e1bac3778a230ece11ec29a407b94ae00540138ac9059a18dc419807a802b2b3c03e80dd002a2b240708acf01ca2844300861d0f1e48440128057136636fc00440e1959e037407085eb01e603a43c78753159a16544af40f3959e03740728a110c022a1c30e878f242203cc2ca8cfa81e731e448d40e1802a2b2406e80e10045005606e8acf0bd6042c0748791002a1e142c98acc802b2b3c06e810b01d21e343c780e5158217fc00a903113b1005602b86370eae141c62e84eb13660e9441d801481bb03745648acf004203fc0798acf01d21e644758167151a104c05540f381e60ccc56780ff01d21e3c319816711d61e4c586808481e72b3c06e80f30006090207fcacf01ba03cc4af80fb89a2018e19b80990a9603fc0318cc702de0c5c07d82ec81ff0b0427e40f3839a2b22070c167159e03a43c792110389037656780dd00fb03a43c7921100f9037656780dd1422059c06fcd27193d037650884f5060a15442b39019136e302c4cc40db866e116a057c16702e2242204bc13b03f1023e1008e66810718042fe8eb7113a231c50a849101e5013e6af804e806f31e445940279a5a00dc2b6802704d2023c3e784e3016a294406d4037863e009c11d84dc804f009c04f803702422dc42b68b911d0e023c18f862d0bae223426a91e10baa1464687834b01060b0c1d0823b0f9e0f947ff848900220f4464981f715f622d40d488c6806f009c2b68e87011e0c7c31685d7111a13548f085d51a1e0d2c612808302aa0b0c401813c804f15b468c80730106023c2b687cf015e128c06d829b012e126402b848907c6320c5de80ff02aa3ffc13282b10bea34940708d7323da0ce40b58c6f004e03748f081db0bc6013401b8ea081bb108c5e5803782fe052401b80dd01be37042bb8df681c3015c4d48529074a062457d81410dd61c2407040af8106023c27a856d1c69025e041808f190615b45aa84d502261f3c1f18fff177a128c039809583be2bec0c48cde810715b42dd8d190f9e020c04a831f0c5a175c04b91e0812b15b468c85bb01060f8c0578419012902be1a985232512047410d4095811e15b42dd8d1906a602bc07f8ba906720f8c0418095237a04742b68d1906a616ec041821a815f15b4268842123c2109429185d70c5a15b431585bb1a320d4c0419289015e22ec10d40ad8c12390a047cd2d0159008e002894500aa2dac1908023101208840418bad1b72282420c90cb22522994890402380aa0c845b580050bea0d4c504802309e6001402a8321040a0b9a011c353141232bc0118615011e0d4c1f28022820304042fa8cd109b9040600286430202147c29185e3022b10640534101800a09cc2dd810109e63dca080c0050c86478420c80a7000a39440fd89450892137204bd2290fa901f60e28166800b025c002807d0b5a311a002c097000a17d42d982e913d501f603e80970a2e24144414097812e01540a280e90f1e484408a409782ce02ac2b68055155615b42b38b191636180c0c240918426265a03ec09117da01f469d856d0ace16e4914827d0202349c5f98dd8812301f401a856d00aa040404883d90a4224642f184f70c863a2c2dc827d04ae02d48e087d318e205840e8801b103902462dc851500fa08142b68d3b1a4e04042b3829d1bb101f62b384230a422e1c69d8423084a107404b807d0a421b0c2f192370ada040469380a7096a07d46d1809120c507d66938d7320dd040669d849a80ab01542d98101058a0ccc2fa800505d22a7c4f5831907b906ee91b840c83570a9c2c341a9859600f461d890a8313149c4cd417f9d3a39dc1158d1e81c303845028ea71269038602b860d02fe269c07084e082ff3a9c491817f12cd0506908873119ca0502071c2cb0a89038610982cb151e2a7454a8d2f05bd037e06e80e101be26dc4b084bd14b103864a589a1097a290206fc0df13ce36244cc40df981e24b47d1898a81bb296c50b8ad5181e2a4206dc2c70b750306667840f08fa2c8a048cef10b720f1404883ef042d024603483c5012203746d4409187d60fbc77883c5005e0cec0fa917508660a6406080db01223e12060c0c11d950376034802f175a0bf442840db878a036c1e28ef10b72085a06dc0df01ba0fac66d8ef1002601a401781bb06022142048c0691de20fac6d4805f035609448e880db050206a417590ab00d23bc41f58da900be06ac12891d101b60a04126927b018a00bc1bc810722e20b940f6821d1aca02d4193809081b706ac66d8013018a00bc07180db01c23e14083818905ca06ec85541ab835606bc7e980db1f090a067ea8fd307d635da03ac075064909ee03a926284ef01d45c5426380ea) (ReplayFast.packedGroup 6 0x75451389f1059a341a042c03700c2110c0578489168e06e405f406183aa235c0ea80af010a059a01bc1d5015e17ec5198d551e3e312c00191f10f1e48443a380c1095a018401b40c18fb229a2057c07709a2198419a80af03fe05a43224085946624244308084815f005407980af03aa17ac4848565163e1e3c3c6874723361ce478f8af9036a000c6258d551e9a39e47b3918f0aea0302057c1d50aca02ba079c0990cc22dba060ca3316262c4406080aa81d701dc07f40ad802a157400a85651631020690181bf096d000e0408003004e027c056833501d6076418f8ceb03fe053468781310db503ae05680030102343c070c0eb037902065508167010202b40b5800f1dfe35fc667840f0186069c21a828d00b609ea040c0770006020405680e11a3238fc2a88057045e32b45838f3f12e1038605689ed0682125c7df89308103000c0138b02801f0b2c1a286e08007000c05680251605000e070802101c2045405689710006003c01a8a70801f0384074878f2422261c0018971015a00d44e64003801e0384074878f0eae000c764400f81c203a43cc870d0f1a466c3ca87670f1e1bd400182e50bf603cc056816b021604744a787df128230649c680811c96069c14680c3086a045c1268b3324f6003c0f0815712d10476070811581d202b401281cd0f1e484453889871399042e05581150215045e1a08ad9065e171416b82d502ae1aa49458751048e09442d4805f0a69045613380e08217038400180f3015a13fc4d140f380ee02b419a8f3b01c203cc0ea80e90f1e1d5c0018ec913b2128453a40f381e6009405640f394e227340798077015a03fe19a8f3a81e72c9c07040c1963e1e3c37a880d01820caa070c0ad01c2009458540e194ee02b40708a3101fe2a8c07989770952274a07fc07714ee0384518834905a602b42688335167e46c4587859309d603fc4bb869b0dee1d6400a89d30a22210c57240ff80ee134419a864501321034162927725121bfa070c077015a134407083350c8a03cc4bb8099058a49dc7ac40f380ee02b426880e1066a2cfc5878a7710e2274c020c4eb0082354425e934f0d7d038653b8aa3068202b40708977092e274a070c9d314ee07a455140df845e13a45b18179108d03361d58014815b059c06f80271606037c0568e3f1a32015c2a88015007a0eac0d68902815b037c2f880ad041a1b7437386e9019a18e46a980570596477c24c8213116e2c12066c20d24221c2436e86e9233602b42c98a2d05960d143658c5f0dae477c1b18361086a06c414b80c300ba03342d440ad815a2a8206fc0ad15422c2400a85fb01be47c42478af481bf059c4818e730155034e0028128815b02b406f807d01a5037e0b38239002a027c2448903007a02ac0138be51605034e06980ad13a6241c53b82c51c220ccc18c87ff19d60cec0e580df15ca137415b8cbd1619037e076817a81a7034c58c8977173629dc70880df15062c3a06fc875015a29dc06f8b0b01a62c644e989870dc64d7400a855d01c20ac41188209027e34aa070c34f00f305f427a8319002a0e04102882b030e27ac2528bbf00f1037e0698b1912ee274c2cb8c4281a725dc53b89d31c22034c6cb8b0a81a729dc0818b0f0b2a21ea060c59b182102b60568b090182086458140c1818202b458440c182ce030407290191459030605684f501820eec4f18af1203227b2060c015031a1bf43c787310182154480c88c11726286a060c015031a1a5406f83a511822d0450d40ad8472015c00a80d3120628b401e822d15e90176382875104a6097402e82f080ef02b403b848901c101de03b928900ee30f409d8c50815b4a2403bd01d00ee0dd45af4077815a01dc31f85d11142029a056c0ad002a0dd407f40ad80ee18fc2e8811480ef18fc2fa85f30bee1744056801501820dd407980ff074a106421184b51a4e33a467a8b9908620fc41c680771aaa0adc0e680e90caa1e3c33c87570e1e317420540ff994a0fd41f78cd481e70dd406080150c7e17d42fb85d1267e47241cd84b5203a336c6aa83ab1485038680e8c50818317cc2fb83751a4e33f2056c5f30bee0dd46938b5e80f706cc1f040778bea17cc08b4047826204dc91b83d0802b005403b831d008e2b2c788801480ef01dc00a807b1422034c2f88b4b088a015a052c3bf0fc501ee03b801501c22b242c980a9159901de5658047808e01ec00a80271592155c00a8027159232b45664047802a03cc31980a5004e0ccc1628c8b008e01dc12185250be602b406089b114aa261c8da84cd0dba0aac14486e90d8e283c18d866700223bdc1138d38818300545bf80f2815b03cc31980a5002a027c2448c8b0be6034c05591b5099a0b34475823d0109029603b80a5148220b400a8027159213a4301863301e617cc8da824311da26844c386e30dba1d6c3748abd18621b1c21b83a513f22d843088a8b171e10ec0688a8880ef01dc31980f30a4a02b45208015004e2b2429280f30c6601dc06080ad09d2180c4c386dd0dd22af4363843713f203fc264819a81832684056c015004e027c6458333058a1a8c0238bf3039d01de0568077158200540138ac9018200549058a10815b00540138ac90aae03cc24480ad06ba0054085831d0c521f141a9905a8217414490190470682295a056cac10c6600542f984d309ae)))) (q (q (ReplayFast.packedGroup 6 0x48843be404f817a0ccc1628055009e007c2118b6e825702f424d40f5a51206ea05ec2c5066606d405e80f50006488458680b124ee107491b877c81eb1ffc79b8333025604e407a40db830a02ac0b384cf01b5061605e81568017002c58a40918016024205cc00b0171060e0058b188303002c55f417f801630aa033c00b00cd05f60058f9882f7002c7094179801638420bbc00b110905ce005888a82e3002c5154169801629b20b1c00b15fd057600589c882af002c55541558016243a0a6c00b12fd05160058a388283002c4a4412d801627da094c00b1271047e00588e4822f002c4b7410980162402079c00b163503be2aa801481d3070c1ad40d7876e0422065c443000501f647e80ed15b5002e03e800a80eb1f4400a405980b201d2032c06501a103163ed8002817b01947fe40af87ca22847f840a3866e018204cc4b500050236107800280ff009c58840658cba18ec19a81d900ca076431d8635066a01fc1bf406584ea01940cc407f81320db202fc48b0029012e0418202807703b42e94029805200542b183a5032e1af408b922900fe00ec02f804a80ff068c03f8f488077141c00a8563074a48a46cd933f20960fbc827803b0846399c036806b18fe00a408b808d1e92063c76f8ed907c211946e2842b072a4132046d2291b364cfc82583ef209e01b463f811b1db21e2433c824b0866012e2d99054807700549148d9b267e412c1f7904f00da01ac63f80290ac60f2c1e4803b1e92046c76c804b00ff069c0d281a120a2411c7d2807f17220c242d18ca88097093497087890846399a01dd229267e31fc82583a503461204241847f049a41449f592e10076031416880c7019605dc76f8ed91f4a102c04684650696060c0778e96807717b412d8263059613b45f04029a67e00542b183a5032e1c8435e811724521b6c283804b028200a4244812d0b6618a4090849907f6100402b8ed920aa3d2469e806d0866031c210841900c241341c6805f01460f3423f803b175e1fb2051c255178e067c43b8fa480bf0a3414b8230805300549148117267e012c0a08563074a065c390850700be04a428380150ac6045c1d281970e42012c914933f0282017c01486bd023e0c7431280a30b7248a400a933f08c6027c36d83a5084210642118061015e36740fe83ef15360acc05e40a3822e012c18e801524524cfc0a0811f0a0e158c1d281970e42017c01486bd0db60a1421080a30832108c03080bd07de16e46ce40bd846a0ff46a68da11a2a11e421580bd178e35a40c08f2481470a14914933f1ab60054104889303da0aa4119823100d601b41f790691e96415c0d7841908464184735842f04160f8202fc09f24521b6c1d2801507f61004827805f00d601b408f831d0c4a028c06b80b52382108420c842316622d640c085b91d7a41ac73784a506a6138c2028cb5085627841f040d7a45216e46ec80af844602bc10e8397003a11141e140a3850a16e465a8dd9051a088c29e90728097028c7f18015245235ec99f8fe707de3fac0938f3d022e141c2dc8fe10b663fbc14684330ade215429f806d0a4a1b6c2b1849b08be012c06b82c9029a3f92051c1170a0e16cc2dc856f0a4a4cfc00a8563074a065c3c780e90e421af491486db01460fec200806d028a04e4090849b20aa40e46548f4908be10cc146853f0a72012c07982c9208e05365d88b5304ed05162b785b30b72149499f9229002a118c75e90730a720a340a284191cc641ac404838d1e4e1fb20a2d1bb056e41ba051d33f2452005405183ef209604ac2448d27168e46ec15b9064814712241198d9b041204ac69380a3166d05066bd8fe31fce18a41f78fea822f00542b19053028241c408b81391fd9045e00a8563028241c49148da500d60164829933f20ce005420c842320da39c41c68133024e3b747a78789018e063c1cf867d10c6092424182cb09da045a0a0d229002a158c99f8fcc809714e429f804a825305746cd411da26244b42538fc2822f0eac2458439048a2eda074c0e9001503661d28cc480ef01dc06c411580ee2e3a085c0770a0903fe03b882281e701dc18340e580ee07ca06bc0771ff5034603b91b4818301dc06b40bf80ee475205dc07703dd02be03b8c84815b01dc1c5408380ee07aa030c0770c89012e03b85e8806f01dc59f402397fe02ea010c073047d005e2648002801700540058021031a00dc07285fb0c361e3c90886170046267400b40378016185c27a803700aa00148f08bcf06420d4c05683df224e38f489e4037801600dc2b386170042009400a818d0aa2020c30d878f2422005c63c8171118500de005869508323862010c00b009600dc2b3802109ea291c91583e50a3617ec2a88617004a005444b92890c2a01847cb80d1091210dc30d878f24221d1c04293971a22100c057801718f2230a057c003098612ac2578c8f02920b8c6fe81730272340a042c5b31d5d018603b84d5245613d40f1863318ea2e3c9ca846116763aba025c00b004200dc2b38617004a0eec004804b1a22352c69d861514c100de03b800b14c6185c01080250f5a309426a8195006e178c2ee85d7171e002201bc305001500860058617004600140ca400b804200dc519800b1e3e327a01bc03700c217ec0428167002a02bc8f8878d065a0b2c05f81d514d102fe6838014815f) (q (ReplayFast.packedGroup 6 0x1060558341006b00240ab40258006032c26685ed011a038c26980c90cda164c07940098012000c05e803509be002c01286130b9603cc0b38177008202aa012c0350012000c26f800b0b2e277c01280f31fe203ac20180c9007e058c0bd8744804b00d401281668077133406580c9014e00b60648066804702540c84009805a0124004877b03ce00ec0288c2509aa1b0c0018045060a01e4042802280f3000c0248c2500124a2426a922b07ca4bb40c1813308c2046c04580750f96045403c86148117046c09980b900f304fc1a6830c809300ec69d80028013000c01d83ff0012000c01d808b0a3603140bd85170cc600fc0c18fbb080639b47cb8437091212ac3a491e90e760244441803b184a079c70d894d00f2012416f4091831a0572004c0030076022c3318008811700ec313800280cf032c0c2403b950a060c01d8067000602f44ef800b0b2e045c09480dd0281019e01d8003017a060c00584e90a1a1d7c37381ff0ade060c1f1808b20ce024403a8c7902e100ee00180bd063215bc54282f4804b051415180aa800b17bc21c86050cbd000e0b380ab0006015c43d40038006002c2c980f3000a00940c1802b88aa08dc11f40058156059c1668005005a000c005859301e618dc0be8341019a3d7407d80671a8d00963018167000a00b405580030016164c07980250056194462a87b0805705242698157028609bc0a78154804b02ac32c8166800b000c00585970299000e012803d01ae00ac079859502ce05340b18101000a05cc0aa81570156057c1a08da70076005c058800281af00ac0798595006b00b40a6402b8936349c01580d7015e040c01a812b15e62f3a095c18300ea058a081c0c91c320324424403582f601c48bd402b89ea00d4002810323c22974693849b03060e94095917d030201d4015419190de038a0c7d13b1f8a129c89b417982f23c0a072c149002e032426980e4831b01d424240d7a456035a0bccd39002a3c120b4c1790aa205a430784990c55061604a809882f30eec0b7c123001505a60b483bb150905a6013812b02462c420adc0cb012a11aa0a8c12b024628ea0a3c151026a3762001c1490005050e00b80c901c900561f58014826b0fbc00a406b80d60052036c06d002904be1f88014825b0fd400a412b8aba0052091c5630029047e1f380148213127422640f9893a4992001c4b70005039625c800281c712ec00140c9882a000a058c44b0005025e2658002812b131c00140818c6a000a03fc5f10efd010e0218b7c80ef190c479405591aa047a022c0270049010e1548076807f010c0bc80570776225c07984431cda039c31b84df007e38340c1840319721dbc8f493450191010e005805702f218dc01f80c9002a158c5f7893b01f203ca015c15d02d20b340ae81091a4e30ca010d229006e020440c802b0b6646f4944801d008a010c7cb9229006e00840408819005616cc2dc9289237a00740218015004e015404a807f196a027c01e8097056a41741d58aac812f26041d5905c80ff01fc00a4095879a418c03fc48b0079015601b80210102206401585b3251246f400e8043004e027c57d8a9b15f22894658896a8087088400a855100d212243148499008632fc57d4043997e01fc02b803d110e0eac0e9402b81020154040803700563e2c2db804302764a247e84043810200dc0158f8b103248a431586310bb204bc2368043002a157404a928920cd0256318812f0aba4a2404a821321860f9c856409594323b7482f845320e101d61e68014808f458c23c8f7e8087020440c801525120f342ae9066805700dc0408055005618c409792290c5617642368047103200840138015012a010c03a4095977216ea015c819027646f4723802a810322dc09d8f1080eb02048b1915b07ce455202ac015008e008401b806900aa158c0b3897b03222a9a02ac027155a28ec1a28054808f48a404f813b002a4a247888819012e41241f4904a8043008402383b10276027a023c021006e48a401391bd251248dc00e801b003e01148e480470b6e204c03a8371012901d62a48353012e04ec03a8de704290256409854906a618c4021813502460054040916322aa3c3c229915b0a9202545c280151f4e09c447b408187da0fcc7124075802a025c09d8e29223d011e2dd814704fa1fe40d58428804300dc2dc9289246e03d413e82370041010e00a824f1c7a27a4651826a806f184468c856b0b7246f401b9289246e007418e80f5028e09f4141829d141a18bc5ac81250cca0af460682a51912256404080471926414201bc045004e07fc30885510ad616cc2dc8819063a18bc2448125026e00dc05a828509c632d48258ed91e923f8c8288431018e12041304037863a1844317812502a604dc2448e3f00ae0054021801b003a07fc10f866506260af495f80e50b16023c03a835713a22ff40b0879d008e000c47888a3115200dc4534075808a010c0df815b008e227c2d7887b113501964d38aad149a2fbc55840559476260455680e313b9013e041814280930b34165812c806f13043e3402d80ca03d41998055009e04ac024840d11da00dc20d802d1fe215bc03a402d866603d402a82c5009209fc0b780bd00ae002c0798ab30b263cdc0eb833f1aea15440164037806e018431a8e8a80930ccc20e842500c218d405880490006) (ReplayFast.packedGroup 6 0x401688ed251201041e783e5001a046c0bc8121002e00940084017805a007406492890c8e07fc020804b236e004603e89d4800300b40208057003a032428383cf03fe23b412183e52512191c08385510b6616e400681110236048400881090036080c20b8503002e46dc05680010065006e02680110bc600b4283801d11da4a2402083cf07ca0034090811b0222041c2dc85b30aa207fc02b802f1ec2009405e8c4d003600ce6568043122900be01681210236007408881070a0e16e402080c9005d00460168507003a23b4064928900820f3c1f2800d0242046c08881070b72191c0ff804b009a0044017c71917e6024c7f48001005e0152008c01d0a0e00b4944810700820f3c2dc8011007a03347558ddc805f043407180cd11ed009602681ff066e3122006c01d11da032460b9289020e16e4323824303fe009409e802f0106012c019830d176a024c0064033843e2fcc04980f2805f00744c48be90579009600e81530192045402882bc803b011400e802d007e049407e811b00820f8c0048011004a00cc04f8097014607fc0178ca8806700b42448d3902f201dc11380810b7203c2012c045003a00b401f80111722048408d812500820f8c0048071004a064c04f8f090072029a012c41d0846009200ec0450076134400f864701460072017c5b500cd007600481ff003e191c016806f04423ffc00e802f0066034c04683e502960122037c00903fe007c65485b90fc100ee01680410075019e05d80668077002402b80450132029c01e802d0912059c165803b00dd029e02b802d091200f40a88167010a01ba04cc04501ce026404fc011007a059c0768fa0813b265407688c68133088c11080f3003a205a037ca331a662be2016c1030059019e0089047197603a2021c011013a01bc2978c9a805b007c075800b07c6033c04f85d9084210640538099005a135c6f28135227500b600580dd01d60f8c0678421013e1764085846b01ce108c1d280c9001200b41778066805b01e43238ca917e6010c0c5808f005a0d14497410b813e03240058009079e16441108ca881d7002c07581038b720372075c09f0192007c0e487ba81c74474874835f200d033e0678ddf025a44aa067c11f026a377200ac0e301d6033c00a810281d7047c0968dd081c7373c87d813521fd00de07180cd01d5003600685a0800700dc00141079a32000a032c00d00c9029600680a4820b003471e40cf819e000a081c211000502a605480028203043c00140fd801a353a07cc807000501ce006807281eb003435d40f3801a4702078ccb500050156006805481d7003413540e9801a0852071c00d13d103860068a0681bf348400140dd8c62000a06dc31d0005035e315800281ab189400140d38c46000a064c6110005031e3078002818b003455340c1801a238205fc00d156102f60068356817700341a940b9801a2a9205bc00d134d02ce0068aa88163003452740af801a238a055c00d140502863148002813f18bc0014095801a2552048c00d1499023605d80b280a3000c0f2805105de02cc30880c08103146c1e74079801a2a6a033c0030c1e000c00683530aa21894008810504d608546628166808312640014029899a0f7c56940278aae037a010c3411b4d0036001831f0006009c0018029008a00340b3809f091201040338021074a0f7c69e904b06963b6403c807512221cfc57740218006019c02280210115019e0228041001a07fc12183cf11da03d414483e5010205e2014c0450082019c01481ff079e0ccc07a82c51bba199c8748227002100a60b3806700524122033c003008a027c0668067011a04dc0989237024a3f8c76c8e6717c63d22046c3a501170f8c024406783fe305c67580f50ffe075c3238067017d0216066819c8103059c020807d814200f203cc167008201f203bcd391e0a04bc785406780ee02da00fc02100050006214800101f20354064810a8037006c00f816107ca00060008159002a33fa024d04b209200546cd403b819a351a006c003066a134468780e1040e0764330838300060a7c18f800d237a03a401d813c808b3c44001403b80060da459881c7007602048e3877c808308e40014025804a047201fc223044202d40178112807706fc0ba825e8073084c55c4035806a00e46f6812d22ad00e608f80151be100d68a98deb026a4542016cddb224604d4096911f07be4472015c56b000500966a28015031d002e45b80028013009c001c0410012034c0014009806a00241a080aa8013002400581631b4e02aa005c02b02a900260b380ab0012002c1a08156801700ac01f800b004a18140b140258bda000c01281491c2e1bec3db86390ca2164c269802d01e500ae0b38045000600ec0018045009238840578035005601c40bd913b00721a2c2ec85cb150a15bc8bf403982d6000c22780fd1e3604ec09c81271c12404c7c480390346031c078868f2502333c0834049808a363c0014045806a000c07980db01563e8c0a6402b8056010406d8002808302ac0b3814d059a00d41a08544805705bc015803f0016059c117814c805705bc055804102ce00fc00585ed008a05fc0248035082618e42c9802b01e501260048003001617b40c1896300ea2a6c20987b70c7219442c984d301e605ec016404582ce002c022863317de03ca022cb0d0005))) (q (ReplayFast.packedGroup 5 0xc26680bb00320094065815b01be03dc20c8022804b01c426b8df322c204d48ac4017a2b6005c0234021a6b200d200ec01d1dfd007e020800a8027004c2cd801f00160404052848900820094010805700f200f4066843919ca1cd401389d902462eba013c07f09d602ca012c01f014a004c2cd80b90043059c1a2802b018e0b2c2dd82b106c21c2c37691df041215242a380fe803f0004588801f0002004c0108593004a02dc05f8c790c66034436e80e9012203048cd92fd0cb21ab407291fe804b009400940218042009600e81668043096400080b7059631e437186dd0eb6466c97e812317621434074809109da47fc3eb832a803f000400980c500020d1400e89230b2e167c47c87090e0e08dc3ab919b003e27644fe81230a19007e0918ec8803b0d1400082cb18f2333c36e800f1afe10d437481a7051a030c8ef805d04522ec42d440139466000451a8007801601040808057024632b451b40018012167400a801d0022007c00185510b4a169c292800101c228f44ec800714420334019400793b228f426680070196056c23480e701b1001e4ec8a3d0026001c49b802702ca00b45b1400794523ff4464802113e9000600e85250022007c0038013001a166c04d8001099a018401781ff009e09b45ef4001803a004400f80070a4a01a40018551006e0f3c01282270b72000201bc59b0a4a004400e801f000e026c017c069000616e40a3402580d20bbc05d8035006e429c09a90aa803f14941f1801f0a4a167400a801d00224a241778003001207fc0128a3d13b200bc1d2803399ba27d2017c52519e2033451084cd193a03f40568428804b00240ff852505de000c2cd8503080e2e5c05d803519e23e5c01b401f802200542ce801f0a4a00946cf886d0442088c03a81f1016a061c514402d868e0162012cd950a5e367a00ec011017614941f18fff00e6062200ac167011200745918015000600741658437004a00f4266846b08d2039c1d28c67186100561098015003a0b2c301802d007a01e406680ef09d2017c21c88290c6e142a016c01d01de13a416585f10c06149403c80750a6a1d8c3b487810cd60bdc23983e3008245f2012c43900f100761658087001202e200ac2cb068a180c17982250dd5000600a800080371364000401982da000200bc1190001004606d8000801b035400040038142000602280090006007401683e318fe041c00080410b6616e400884210b220064211800d195241545f9821f055e316c0478285208e005c036806b1cce01ec82840178c963792006c01d0006191c4e0800c8023000c000808a801b26ac6d780f88007000c00e40018012) (q (ReplayFast.packedGroup 4 0x440b3800f0026000477f8a32800300440018167001e048c00e801702ce00041178cad126a03ec51f40038006059c00785f1001a00f40058011118a004c018800480170044001800d007a059c07684c50002002c5198e530dca1cd422c843915f1002e244800b1621003600780150006015c000803d02ce0044006801d01390056001803d001e02a40b38003019a015c09181ad195a004400e88c8801f000c0b385f1007a02e400780a9002a033409181b7015e164c3c1875900a5005600180b9001e059c054803d019a048c00a80f5127602c443980078022001a00ac00f018e00ac00d80d6801f02e400780030002059c05c803d09a202444c386e30eb603340918cf300ca018c04a400f8006000401e80c1098a000c01e80cd0002059c060812303590006004801902ce00540008603001e004442289f0803300240078015002202aa007c003007a0044000860302ce155c2748525019a065c3b187b10a62041432740058c0e333c1658eff18f235fc207800f034e10d414686dd23d2030c02d8017049a1e142cc85730cbe001421f8254802f000c02b400d82460212001c01100e6007c0018afb002a2892001c0bb0006010426680d70bb2031c234846b005205a400b40038176000c00684cd003211a423885df0bce03fc0104019a67e) (ReplayFast.packedGroup 0 0x480010022059c519800f00263bfa000c001001e001c00e81668003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40520 : (runProg 6 (evenMask 217) (s40520,get4 s40520 0) p40520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u100 100),Z7437,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5436 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u40 40),Z6262,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3022 57),Z6861,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4659 u48 48) u112 112),Z7579,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5573 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,⟨Z3378,Z6969,Z3378,Z3378⟩⟩,⟨⟨Z484,(R Z5027 u107 107),Z7710,Z484⟩,⟨Z1375,(R Z5809 u107 107),Z1375,Z1375⟩,⟨(R u121 Z2550 121),Z6694,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7127,Z3610,Z3610⟩⟩,⟨⟨Z681,Z5298,Z7838,Z681⟩,⟨(R Z1657 u128 128),Z6052,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2744 u61 61),Z6782,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,Z7265,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z7491 u18 18) u28 28),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z5469,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6320,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6885,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4925 u100 100),Z7602,(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5625 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2299,Z6508,Z2299,Z2299⟩,⟨Z3441,Z7014,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z7735 u28 28),(R u76 Z579 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5902,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),Z6723,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3653,Z7162,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5340 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6096,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2839 63),(R Z6800 u18 18),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3874,(R Z7308 u18 18),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4488 u48 48) u100 100) u112 112),(R Z7516 u18 18),(R u1 Z44 1)⟩,⟨Z1034,(R (R Z5509 u93 93) u100 100),Z1034,Z1034⟩,⟨(R u57 Z2095 57),(R Z6366 u18 18),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z6909,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4958,Z7627,(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),(R Z6564 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,Z7060,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z595 76),(R Z5227 u93 93),(R Z7756 u28 28),(R u76 Z595 76)⟩,⟨(R u63 Z1557 63),Z5978,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2649,Z6744,Z2649,Z2649⟩,⟨Z3729,Z7196,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z746 71),(R Z5380 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z6154,Z1758,Z1758⟩,⟨(R u57 Z2941 57),Z6820,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4064,Z7347,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4614 u107 107),(R Z7546 u18 18),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5547 u93 93),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2166,Z6408,Z2166,Z2166⟩,⟨Z3324,(R Z6946 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z430 65),Z4986,Z7682,(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5759 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6624,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3566,Z7096,Z3566,Z3566⟩⟩,⟨⟨(R Z646 u93 93),(R Z5253 u100 100),Z7791,(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6016,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),Z6761,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3784,Z7232,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z828 1),(R Z5410 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6208,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2960 121),(R Z6842 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4228 u48 48) u112 112),(R Z7400 u18 18),(R (R Z4228 u48 48) u112 112),(R (R Z4228 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4342 u48 48) u112 112),(R Z7446 u28 28),(R u1 Z11 1)⟩,⟨Z917,Z5441,Z917,Z917⟩,⟨(R Z1893 u38 38),Z6280,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3032 57),Z6866,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z268,(R (R Z4667 u48 48) u112 112),Z7584,Z268⟩,⟨(R u7 Z1135 7),(R Z5588 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨Z3386,Z6983,Z3386,Z3386⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5036 u48 48) u112 112),Z7715,(R Z515 u12 12)⟩,⟨Z1384,(R (R Z5821 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2572,Z6710,Z2572,Z2572⟩,⟨Z3615,(R Z7134 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z689,(R (R Z5313 u90 90) u93 93),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z6064 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u118 118),Z6786,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3841,Z7275,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4408 u93 93),(R Z7497 u18 18),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R Z5477 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6340,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3117,Z6889,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z316 7),Z4933,Z7606,(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5634 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3447,Z7025,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z583 76),(R Z5208 u93 93),(R Z7740 u28 28),(R u76 Z583 76)⟩,⟨Z1464,Z5950,Z1464,Z1464⟩,⟨Z2620,Z6728,Z2620,Z2620⟩,⟨Z3663,Z7172,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z5348 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z6106,Z1715,Z1715⟩,⟨(R Z2848 u56 56),Z6807,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3878,(R Z7314 u18 18),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4554 u107 107),(R (R Z7523 u18 18) u28 28),(R u65 Z65 65)⟩,⟨Z1049,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R Z6374 u18 18),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3230 63),(R Z6922 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4962,Z7637,(R u1 Z392 1)⟩,⟨Z1235,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1235,Z1235⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6576,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3522,Z7071,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5233 u93 93),(R Z7765 u28 28),Z599⟩,⟨(R u63 Z1566 63),(R Z5990 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2662,Z6748,Z2662,Z2662⟩,⟨Z3737,(R (R Z7205 u18 18) u28 28),Z3737,Z3737⟩⟩,⟨⟨Z754,(R (R Z5388 u90 90) u107 107),Z754,Z754⟩,⟨Z1767,Z6172,Z1767,Z1767⟩,⟨(R (R u57 Z2948 57) u61 61),Z6826,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4086 u107 107),(R Z7359 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z141,Z4626,(R Z7551 u18 18),Z141⟩,⟨Z1104,(R (R Z5553 u93 93) u107 107),Z1104,Z1104⟩,⟨Z2183,Z6418,Z2183,Z2183⟩,⟨Z3337,(R Z6950 u18 18),Z3337,Z3337⟩⟩,⟨⟨Z446,(R Z4994 u100 100),(R Z7689 u28 28),Z446⟩,⟨Z1355,(R (R Z5769 u48 48) u112 112),Z1355,Z1355⟩,⟨(R u57 Z2509 57),Z6638,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7101,Z3572,Z3572⟩⟩,⟨⟨(R Z651 u93 93),Z5275,Z7796,(R Z651 u93 93)⟩,⟨Z1634,Z6024,Z1634,Z1634⟩,⟨Z2694,(R Z6765 u18 18),Z2694,Z2694⟩,⟨Z3792,Z7244,Z3792,Z3792⟩⟩,⟨⟨(R u65 Z845 65),(R Z5421 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨(R u121 Z2964 121),(R Z6847 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4246,(R Z7405 u18 18),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4356,Z7466,(R u1 Z16 1)⟩,⟨(R u20 Z924 20),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1902 102),(R Z6294 u18 18),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3048 121),Z6872,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4688,(R Z7591 u28 28),(R Z272 u38 38)⟩,⟨(R u7 Z1143 7),(R Z5594 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨Z3413,Z6990,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z525 76),Z5042,Z7721,(R u76 Z525 76)⟩,⟨Z1390,(R (R Z5838 u48 48) u112 112),Z1390,Z1390⟩,⟨(R Z2585 u18 18),Z6715,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3632,Z7145,Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R (R Z5320 u48 48) u90 90) u112 112),Z696,Z696⟩,⟨(R u1 Z1675 1),Z6072,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2771,Z6791,Z2771,Z2771⟩,⟨Z3860,Z7294,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R Z7503 u18 18),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5486,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u7 Z1995 7),(R Z6350 u18 18),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3123 u128 128),Z6893,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4945 u48 48) u90 90) u112 112),Z7612,(R u71 Z327 71)⟩,⟨Z1182,Z5643,Z1182,Z1182⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3470,Z7037,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z587 76),Z5214,(R Z7745 u28 28),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5960,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2634,Z6732,Z2634,Z2634⟩,⟨Z3708,(R Z7178 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5355 u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),Z6120,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6811,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3882,Z7323,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R (R Z7528 u18 18) u28 28),(R u65 Z69 65)⟩,⟨Z1072,(R Z5519 u93 93),Z1072,Z1072⟩,⟨Z2149,(R Z6386 u18 18),Z2149,Z2149⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6926,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4972 u48 48) u93 93) u112 112),(R Z7650 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z5693 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6596,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3530,Z7075,Z3530,Z3530⟩⟩,⟨⟨Z615,(R (R Z5240 u48 48) u112 112),Z7769,Z615⟩,⟨(R Z1600 u93 93),Z6000,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2666,Z6752,Z2666,Z2666⟩,⟨Z3756,(R Z7217 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5393 u90 90),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1777,Z6188,Z1777,Z1777⟩,⟨(R u121 Z2952 121),Z6832,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4098,Z7370,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4641,(R Z7562 u18 18),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1110,(R Z5560 u93 93),Z1110,Z1110⟩,⟨Z2188,Z6425,Z2188,Z2188⟩,⟨Z3352,(R Z6957 u18 18),Z3352,Z3352⟩⟩,⟨⟨(R Z462 u12 12),(R Z5012 u107 107),(R Z7695 u28 28),(R Z462 u12 12)⟩,⟨(R Z1362 u28 28),Z5781,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2522 57),Z6650,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,Z7107,Z3579,Z3579⟩⟩,⟨⟨Z656,(R (R Z5285 u48 48) u112 112),Z7812,Z656⟩,⟨Z1640,Z6032,Z1640,Z1640⟩,⟨Z2719,Z6771,Z2719,Z2719⟩,⟨Z3806,(R Z7254 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z853 65),(R Z5425 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z6234,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6852,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4285 u48 48) u90 90) u112 112),Z7412,(R (R (R Z4285 u48 48) u90 90) u112 112),(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4392 u93 93),Z7483,(R u65 Z20 65)⟩,⟨Z954,(R Z5464 u107 107),Z954,Z954⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6308,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3079,Z6880,Z3079,Z3079⟩⟩,⟨⟨(R u102 Z293 102),Z4716,(R Z7596 u28 28),(R u102 Z293 102)⟩,⟨(R u7 Z1149 7),Z5615,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),(R Z6496 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3425,(R Z6999 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5194 u90 90) u93 93),Z7729,(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),(R (R Z5845 u48 48) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,Z6719,Z2596,Z2596⟩,⟨Z3645,Z7154,Z3645,Z3645⟩⟩,⟨⟨Z702,(R (R (R Z5328 u90 90) u93 93) u100 100),Z702,Z702⟩,⟨(R u65 Z1695 65),Z6086,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6795 u18 18),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3864,Z7300,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R (R Z7512 u18 18) u28 28),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z5492 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R Z6358 u18 18),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6898,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4952 u93 93),Z7619,(R u7 Z335 7)⟩,⟨Z1196,(R Z5666 u100 100),Z1196,Z1196⟩,⟨Z2345,(R Z6548 u28 28),Z2345,Z2345⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z591 76),Z5220,(R Z7750 u28 28),(R u76 Z591 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5970,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2643,(R Z6738 u28 28),Z2643,Z2643⟩,⟨Z3716,Z7182,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5359 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6136,Z1746,Z1746⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6816,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3899,Z7329,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7533 u18 18),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5527 u93 93) u100 100),Z1076,Z1076⟩,⟨Z2159,(R Z6396 u18 18),Z2159,Z2159⟩,⟨Z3320,Z6938,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z422 65),(R Z4982 u107 107),Z7665,(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2415 63),Z6606,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,(R (R Z7085 u18 18) u28 28),Z3546,Z3546⟩⟩,⟨⟨Z623,Z5245,Z7779,Z623⟩,⟨(R Z1604 u127 127),Z6006,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2674,Z6756,Z2674,Z2674⟩,⟨Z3778,Z7221,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1790,Z6200,Z1790,Z1790⟩,⟨(R u121 Z2956 121),Z6838,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4114,Z7386,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4651 u48 48) u112 112),Z7572,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1119,Z1119⟩,⟨Z2198,Z6440,Z2198,Z2198⟩,⟨Z3372,Z6963,Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z5021 u107 107),Z7703,Z473⟩,⟨(R Z1366 u28 28),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2542 121),Z6668,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7120,Z3594,Z3594⟩⟩,⟨⟨Z667,(R (R Z5292 u48 48) u112 112),Z7822,Z667⟩,⟨Z1649,Z6042,Z1649,Z1649⟩,⟨Z2731,Z6776,Z2731,Z2731⟩,⟨Z3824,Z7259,Z3824,Z3824⟩⟩,⟨⟨Z897,(R Z5431 u100 100),Z897,Z897⟩,⟨Z1838,Z6248,Z1838,Z1838⟩,⟨Z3018,Z6856,Z3018,Z3018⟩,⟨(R Z4294 u90 90),Z7417,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4330,Z7438,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5437,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6862,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4660 u48 48) u112 112),Z7580,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5577 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2209,Z6452,Z2209,Z2209⟩,⟨Z3382,Z6970,Z3382,Z3382⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5029 u48 48) u112 112),Z7711,(R Z491 u90 90)⟩,⟨Z1376,(R (R Z5817 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u121 Z2551 121),Z6700,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7129 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z683,Z5303,Z7849,Z683⟩,⟨(R Z1658 u128 128),Z6056,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2745 u61 61),(R Z6783 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,Z7266,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4400 u93 93),(R Z7492 u18 18),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5473 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6324,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3105,Z6886,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z308 7),Z4927,Z7603,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5630,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2304,Z6510,Z2304,Z2304⟩,⟨Z3443,Z7016,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z580 76),(R Z5203 u90 90),(R Z7737 u28 28),(R u76 Z580 76)⟩,⟨Z1458,Z5906,Z1458,Z1458⟩,⟨(R Z2612 u118 118),Z6724,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3656,Z7168,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),(R Z5344 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6098,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2840 63),(R Z6802 u18 18),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3875,(R Z7309 u18 18),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4494 u100 100),(R Z7518 u18 18),(R u65 Z62 65)⟩,⟨Z1044,(R Z5511 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2115 121),(R Z6368 u18 18),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z6911,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4959 u48 48) u112 112),Z7628,(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2358 62),(R Z6568 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5228 u48 48) u93 93) u112 112),(R Z7757 u28 28),(R u76 Z596 76)⟩,⟨Z1558,Z5980,Z1558,Z1558⟩,⟨Z2658,Z6745,Z2658,Z2658⟩,⟨Z3732,(R Z7202 u18 18),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z6160,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2945 57),Z6822,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4068 u93 93),(R Z7354 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4622 u48 48) u112 112),(R Z7548 u18 18),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5549 u93 93),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2171,(R Z6410 u28 28),Z2171,Z2171⟩,⟨Z3326,(R Z6947 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),Z4987,Z7683,(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R Z5761 u48 48) u112 112),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6626,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z647,(R Z5256 u100 100),Z7792,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6018,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2682 20),Z6762,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3786,Z7240,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z830 1),(R Z5413 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6212,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4236,(R (R Z7401 u18 18) u28 28),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4344 u48 48) u112 112),(R Z7447 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z918 20),(R Z5444 u100 100),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1894 u38 38),Z6284,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3033 57),Z6867,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4668 u48 48) u112 112),(R Z7588 u28 28),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5590 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6468,Z2244,Z2244⟩,⟨Z3388,Z6984,Z3388,Z3388⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5037 u48 48) u112 112),Z7716,(R Z518 u12 12)⟩,⟨Z1385,Z5826,Z1385,Z1385⟩,⟨Z2581,Z6712,Z2581,Z2581⟩,⟨Z3616,(R Z7135 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z692,(R (R Z5315 u90 90) u100 100),Z692,Z692⟩,⟨(R u1 Z1669 1),Z6066,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2767 u118 118),Z6787,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3854,Z7276,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u93 93),(R Z7499 u18 18),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R Z5479 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1990 7),Z6342,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u128 128),Z6890,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4935,Z7608,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5636 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u61 61),Z6528,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z584 76),Z5209,(R Z7741 u28 28),(R u76 Z584 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5954,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2623,Z6729,Z2623,Z2623⟩,⟨Z3666,Z7173,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R Z5350 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z6108,Z1726,Z1726⟩,⟨(R u120 Z2852 120),(R Z6808 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3879,(R Z7318 u18 18),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4562 u48 48) u112 112),(R (R Z7524 u18 18) u28 28),(R u65 Z66 65)⟩,⟨Z1053,(R Z5515 u93 93),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z6376 u18 18),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),Z6923,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4966 u93 93),(R Z7643 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),Z6580,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7072 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z605,(R Z5235 u100 100),(R Z7766 u28 28),Z605⟩,⟨Z1574,(R Z5992 u28 28),Z1574,Z1574⟩,⟨Z2663,Z6749,Z2663,Z2663⟩,⟨Z3741,(R Z7208 u18 18),Z3741,Z3741⟩⟩,⟨⟨Z758,(R (R (R Z5390 u48 48) u90 90) u112 112),Z758,Z758⟩,⟨Z1770,Z6176,Z1770,Z1770⟩,⟨(R u121 Z2949 121),(R Z6829 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4092,(R Z7361 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4630,(R Z7553 u18 18),(R u20 Z157 20)⟩,⟨Z1105,(R (R Z5555 u93 93) u107 107),Z1105,Z1105⟩,⟨Z2185,Z6420,Z2185,Z2185⟩,⟨Z3339,(R Z6952 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z457,(R (R (R Z4995 u48 48) u100 100) u112 112),(R Z7690 u28 28),Z457⟩,⟨Z1358,(R (R Z5770 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u57 Z2512 57),Z6644,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩,⟨⟨Z652,(R (R (R Z5278 u48 48) u107 107) u112 112),Z7799,Z652⟩,⟨Z1635,Z6026,Z1635,Z1635⟩,⟨(R u120 Z2697 120),Z6766,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3801,Z7246,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5422 u93 93) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z6226,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6848,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4248,(R Z7407 u18 18),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4364,Z7471,(R u1 Z17 1)⟩,⟨(R u20 Z926 20),(R Z5448 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1903 102),(R Z6296 u18 18),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z3059 121),Z6873,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,Z4696,(R Z7593 u28 28),Z290⟩,⟨(R u7 Z1145 7),(R (R Z5610 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6486,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3415,(R Z6993 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z545 u107 107),Z5043,Z7722,(R Z545 u107 107)⟩,⟨Z1391,(R (R Z5839 u48 48) u112 112),Z1391,Z1391⟩,⟨(R Z2586 u18 18),Z6716,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3633,Z7148,Z3633,Z3633⟩⟩,⟨⟨Z699,(R Z5321 u90 90),Z699,Z699⟩,⟨(R u65 Z1689 65),Z6074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2777 62),Z6792,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R Z7297 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4442 u48 48) u112 112),(R Z7505 u18 18),(R u65 Z33 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R Z5488 u48 48) u112 112),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u7 Z1996 7),(R Z6352 u18 18),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6894,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4946 u90 90),Z7614,(R u71 Z328 71)⟩,⟨(R u20 Z1187 20),Z5648,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3471,Z7040,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5215 u48 48) u112 112),(R Z7746 u28 28),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),Z5962,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2635,Z6733,Z2635,Z2635⟩,⟨Z3712,Z7179,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z6124,Z1736,Z1736⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6812,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3883,Z7324,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4590 u107 107),(R (R Z7529 u18 18) u28 28),(R u65 Z70 65)⟩,⟨(R Z1073 u93 93),(R (R Z5522 u93 93) u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2151,(R Z6390 u18 18),Z2151,Z2151⟩,⟨Z3317,Z6928,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4975 u93 93),(R Z7651 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5696 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩,⟨⟨Z618,Z5241,Z7772,Z618⟩,⟨(R (R Z1601 u93 93) u127 127),Z6002,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2668,Z6753,Z2668,Z2668⟩,⟨Z3763,Z7218,Z3763,Z3763⟩⟩,⟨⟨(R u76 Z785 76),(R Z5395 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,Z6192,Z1787,Z1787⟩,⟨(R u121 Z2953 121),Z6833,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4102,Z7373,Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z194,Z4642,(R Z7563 u18 18),Z194⟩,⟨Z1113,(R Z5561 u93 93),Z1113,Z1113⟩,⟨Z2193,Z6426,Z2193,Z2193⟩,⟨Z3353,Z6960,Z3353,Z3353⟩⟩,⟨⟨(R Z464 u12 12),Z5013,(R Z7696 u28 28),(R Z464 u12 12)⟩,⟨(R Z1363 u28 28),Z5784,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),Z6652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩,⟨⟨Z657,Z5287,Z7813,Z657⟩,⟨Z1643,Z6036,Z1643,Z1643⟩,⟨Z2720,Z6772,Z2720,Z2720⟩,⟨Z3811,(R Z7255 u28 28),Z3811,Z3811⟩⟩,⟨⟨(R u65 Z854 65),(R Z5426 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,Z6236,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6853,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z7413 u28 28),(R (R (R Z4286 u48 48) u90 90) u112 112),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4393 u48 48) u93 93) u112 112),Z7485,(R u65 Z21 65)⟩,⟨Z958,Z5465,Z958,Z958⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6310 u28 28),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3092 u64 64),Z6882,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4921 u90 90),Z7598,(R Z294 u72 72)⟩,⟨(R u71 Z1158 71),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6500,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5196 u90 90) u100 100),Z7731,(R u76 Z576 76)⟩,⟨Z1427,(R (R Z5848 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2602,Z6720,Z2602,Z2602⟩,⟨Z3647,Z7155,Z3647,Z3647⟩⟩,⟨⟨Z703,(R (R Z5330 u90 90) u93 93),Z703,Z703⟩,⟨(R u65 Z1698 65),Z6090,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,(R (R Z6796 u18 18) u28 28),Z2825,Z2825⟩,⟨Z3866,Z7301,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4464,(R Z7513 u18 18),(R u1 Z39 1)⟩,⟨Z1027,Z5494,Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R Z6360 u18 18),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6899,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4953,Z7620,(R u7 Z336 7)⟩,⟨(R u20 Z1199 20),(R Z5667 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2346,(R Z6554 u28 28),Z2346,Z2346⟩,⟨Z3505,Z7057,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z592 76),(R Z5222 u93 93),(R Z7751 u28 28),(R u76 Z592 76)⟩,⟨Z1553,Z5972,Z1553,Z1553⟩,⟨Z2645,Z6740,Z2645,Z2645⟩,⟨Z3719,Z7185,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5361 u90 90) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1755 102),Z6138,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6817,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z3939 u107 107),(R Z7333 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4596 u48 48) u107 107) u112 112),(R Z7537 u18 18),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5528 u93 93) u100 100),Z1079,Z1079⟩,⟨Z2161,(R Z6398 u18 18),Z2161,Z2161⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),Z4983,Z7669,(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5755 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u48 48),Z6614,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3550,(R Z7089 u18 18),Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z5248 u100 100),Z7780,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),Z6008,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u20 Z2675 20),Z6757,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3780,Z7223,Z3780,Z3780⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R (R Z5401 u48 48) u90 90) u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1791,Z6202,Z1791,Z1791⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4116,Z7387,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4652 u48 48) u112 112),Z7575,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5567 u48 48) u93 93) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5022 u48 48) u107 107) u112 112),Z7705,(R u76 Z477 76)⟩,⟨Z1369,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1369,Z1369⟩,⟨(R u121 Z2544 121),Z6672,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7121,Z3596,Z3596⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5293 u48 48) u112 112),Z7827,(R Z678 u30 30)⟩,⟨(R Z1654 u128 128),Z6044,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2735,(R Z6779 u18 18),Z2735,Z2735⟩,⟨Z3825,Z7261,Z3825,Z3825⟩⟩,⟨⟨Z909,Z5433,Z909,Z909⟩,⟨(R Z1839 u40 40),Z6252,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6857,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4296 u90 90),Z7421,(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4334 u107 107),Z7442,(R u1 Z6 1)⟩,⟨(R Z915 u90 90),Z5438,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z6268,Z1885,Z1885⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6863,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z247,(R (R Z4665 u48 48) u112 112),Z7581,Z247⟩,⟨Z1129,(R Z5579 u93 93),Z1129,Z1129⟩,⟨Z2210,(R Z6456 u28 28),Z2210,Z2210⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨Z493,Z5032,Z7712,Z493⟩,⟨Z1377,(R (R Z5818 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2556,Z6704,Z2556,Z2556⟩,⟨Z3613,(R Z7130 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z684,Z5305,Z7851,Z684⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨Z2757,Z6784,Z2757,Z2757⟩,⟨Z3839,Z7268,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4404 u93 93),(R Z7494 u18 18),(R u65 Z26 65)⟩,⟨Z969,(R (R (R Z5474 u48 48) u107 107) u112 112),Z969,Z969⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6328,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3106,(R Z6887 u18 18),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4930 u48 48) u112 112),Z7604,(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R (R Z5632 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,⟨Z3445,Z7020,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z581 76),(R Z5204 u90 90),(R Z7738 u28 28),(R u76 Z581 76)⟩,⟨Z1459,Z5910,Z1459,Z1459⟩,⟨Z2613,Z6725,Z2613,Z2613⟩,⟨Z3658,Z7169,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5345 u48 48) u90 90) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R u63 Z2842 63),(R Z6804 u18 18),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3876,(R (R Z7310 u18 18) u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4506 u100 100),(R Z7520 u18 18),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5512 u93 93) u107 107),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z6370 u18 18),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6918 u18 18),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z387,Z4960,Z7629,Z387⟩,⟨(R u120 Z1223 120),(R Z5683 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2367 62),Z6570,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,Z7062,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z597 76),(R Z5230 u93 93),(R Z7763 u28 28),(R u76 Z597 76)⟩,⟨(R u63 Z1560 63),Z5984,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2660,Z6746,Z2660,Z2660⟩,⟨Z3733,(R Z7203 u18 18),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5385 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z6823,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4076 u100 100),(R Z7355 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4623 u48 48) u112 112),(R Z7549 u18 18),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z5551 u93 93) u107 107),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2177,(R Z6412 u28 28),Z2177,Z2177⟩,⟨Z3328,(R Z6948 u18 18),Z3328,Z3328⟩⟩,⟨⟨Z436,Z4989,Z7684,Z436⟩,⟨Z1341,Z5766,Z1341,Z1341⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6628,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3569,Z7099,Z3569,Z3569⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5270 u48 48) u112 112),Z7793,(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6020,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),Z6763,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3787,Z7241,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z840 65),(R Z5418 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6218,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4238,(R Z7402 u18 18),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4348,(R Z7451 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R (R Z5445 u100 100) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1895 u38 38),Z6288,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3034 57),Z6868,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4674,(R Z7589 u28 28),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6470,Z2245,Z2245⟩,⟨Z3390,Z6985,Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R Z5038 u48 48) u112 112),Z7719,Z519⟩,⟨Z1388,Z5828,Z1388,Z1388⟩,⟨(R Z2582 u18 18),Z6713,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3619,Z7139,Z3619,Z3619⟩⟩,⟨⟨Z693,(R Z5317 u90 90),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u118 118),Z6789,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3858,Z7281,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4424 u100 100),(R Z7501 u18 18),(R u65 Z30 65)⟩,⟨(R u20 Z989 20),(R (R Z5481 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1992 7),Z6344,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u128 128),(R Z6891 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4937 u90 90),Z7610,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5638,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u61 61),Z6532,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3456,Z7032,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z585 76),(R Z5210 u100 100),(R Z7742 u28 28),(R u76 Z585 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5956,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2629,Z6730,Z2629,Z2629⟩,⟨Z3668,(R Z7174 u18 18),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5353 u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1727,Z6112,Z1727,Z1727⟩,⟨(R u120 Z2855 120),Z6809,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3880,Z7320,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4564 u48 48) u112 112),(R (R Z7525 u18 18) u28 28),(R u65 Z67 65)⟩,⟨Z1056,(R Z5516 u93 93),Z1056,Z1056⟩,⟨(R Z2131 u107 107),(R Z6378 u18 18),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6924,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4967 u93 93) u100 100),(R Z7646 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6588,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3525,Z7073,Z3525,Z3525⟩⟩,⟨⟨Z606,(R Z5238 u107 107),(R Z7767 u28 28),Z606⟩,⟨Z1584,Z5996,Z1584,Z1584⟩,⟨Z2664,(R Z6750 u18 18),Z2664,Z2664⟩,⟨Z3752,(R Z7209 u18 18),Z3752,Z3752⟩⟩,⟨⟨(R Z779 u12 12),(R Z5391 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R Z6180 u18 18),Z1773,Z1773⟩,⟨(R u121 Z2950 121),Z6830,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4093 u48 48) u112 112),Z7364,(R (R Z4093 u48 48) u112 112),(R (R Z4093 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4632,(R Z7555 u18 18),(R u20 Z160 20)⟩,⟨Z1107,(R (R Z5557 u93 93) u107 107),Z1107,Z1107⟩,⟨Z2186,Z6422,Z2186,Z2186⟩,⟨Z3341,(R Z6953 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z459,(R Z4996 u100 100),(R Z7691 u28 28),Z459⟩,⟨Z1360,(R (R Z5772 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u57 Z2516 57),Z6646,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,Z7105,Z3575,Z3575⟩⟩,⟨⟨Z653,(R Z5280 u107 107),Z7801,Z653⟩,⟨Z1637,Z6028,Z1637,Z1637⟩,⟨(R u120 Z2703 120),(R Z6769 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3803,(R Z7250 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),(R Z5423 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,Z6228,Z1826,Z1826⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6849,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4254 u90 90),(R Z7409 u18 18),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4372 u93 93),Z7472,(R u1 Z18 1)⟩,⟨Z928,(R Z5449 u100 100),Z928,Z928⟩,⟨(R u102 Z1905 102),Z6300,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6878,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4702,(R Z7594 u28 28),(R u102 Z291 102)⟩,⟨(R u7 Z1146 7),Z5612,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2266 u12 12),Z6488,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3422,(R Z6994 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z573 76),Z5047,Z7727,(R u76 Z573 76)⟩,⟨Z1392,(R (R Z5841 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2589,(R Z6717 u18 18),Z2589,Z2589⟩,⟨Z3642,Z7150,Z3642,Z3642⟩⟩,⟨⟨Z700,(R Z5322 u90 90),Z700,Z700⟩,⟨(R u65 Z1692 65),Z6076,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),(R Z6793 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,Z7298,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4443 u48 48) u112 112),(R Z7506 u18 18),(R u65 Z34 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R Z5489 u48 48) u112 112),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u7 Z1997 7),(R Z6354 u18 18),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4947 u90 90),Z7615,(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),(R Z5664 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2342,(R Z6544 u28 28),Z2342,Z2342⟩,⟨Z3472,Z7047,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z589 76),Z5217,(R Z7747 u28 28),(R u76 Z589 76)⟩,⟨(R u126 Z1542 126),Z5964,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2637,Z6735,Z2637,Z2637⟩,⟨Z3713,Z7180,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5357 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),Z6128,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2911 120),Z6814,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3884,Z7325,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4592 u107 107),(R (R Z7530 u18 18) u28 28),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),(R (R Z5524 u93 93) u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2154,(R Z6392 u18 18),Z2154,Z2154⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4979 u100 100),Z7654,(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z5698 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2412,Z6602,Z2412,Z2412⟩,⟨Z3534,Z7078,Z3534,Z3534⟩⟩,⟨⟨Z620,Z5242,Z7774,Z620⟩,⟨(R (R Z1602 u93 93) u127 127),Z6004,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2669,(R Z6754 u28 28),Z2669,Z2669⟩,⟨Z3775,Z7219,Z3775,Z3775⟩⟩,⟨⟨Z787,(R (R (R Z5397 u48 48) u90 90) u112 112),Z787,Z787⟩,⟨Z1788,(R Z6194 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z6835,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4104,Z7379,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4644,(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5562 u93 93),Z1114,Z1114⟩,⟨Z2194,Z6428,Z2194,Z2194⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5014 u48 48) u112 112),Z7699,(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),Z6658,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7116,Z3591,Z3591⟩⟩,⟨⟨Z661,Z5288,Z7814,Z661⟩,⟨Z1644,Z6038,Z1644,Z1644⟩,⟨Z2722,Z6773,Z2722,Z2722⟩,⟨Z3820,(R Z7256 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z856 65),(R Z5427 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z6240 u18 18),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6854,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4287 u48 48) u90 90) u112 112),Z7415,(R (R (R Z4287 u48 48) u90 90) u112 112),(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4394 u48 48) u93 93) u112 112),(R Z7489 u18 18),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5466 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6312 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6883,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4922,Z7599,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5620 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3428,Z7007,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z577 76),(R Z5198 u90 90),(R Z7733 u28 28),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),Z5855,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u118 118),(R Z6721 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3649,Z7156,Z3649,Z3649⟩⟩,⟨⟨Z704,(R (R Z5332 u90 90) u93 93),Z704,Z704⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2836 63),(R Z6797 u18 18),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3868,Z7303,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4478 u100 100) u107 107),(R Z7514 u18 18),(R u1 Z40 1)⟩,⟨Z1028,Z5495,Z1028,Z1028⟩,⟨(R u57 Z2091 57),(R (R Z6362 u18 18) u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3199 126),Z6900,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4954 u100 100),Z7621,(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5668 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2347,(R Z6560 u28 28),Z2347,Z2347⟩,⟨Z3509,(R Z7058 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5223 u93 93) u100 100),(R Z7752 u28 28),(R u76 Z593 76)⟩,⟨Z1554,(R Z5974 u18 18),Z1554,Z1554⟩,⟨Z2646,Z6741,Z2646,Z2646⟩,⟨Z3722,(R Z7188 u18 18),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),Z6146,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2939 57),Z6818,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4056,Z7337,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4602 u107 107),(R Z7542 u18 18),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R (R Z5530 u93 93) u100 100),Z1080,Z1080⟩,⟨Z2162,(R Z6400 u18 18),Z2162,Z2162⟩,⟨Z3322,Z6940,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4984 u48 48) u112 112),Z7671,(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5756 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6620,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3563,(R Z7093 u18 18),Z3563,Z3563⟩⟩,⟨⟨Z629,(R (R Z5249 u100 100) u107 107),Z7781,Z629⟩,⟨Z1606,Z6013,Z1606,Z1606⟩,⟨(R u20 Z2676 20),Z6758,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3782,Z7224,Z3782,Z3782⟩⟩,⟨⟨Z811,(R Z5403 u90 90),Z811,Z811⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6204,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2958 121),(R Z6840 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4197 u93 93),(R Z7398 u18 18),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4654 u48 48) u112 112),Z7577,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5568 u48 48) u93 93) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2202,Z6444,Z2202,Z2202⟩,⟨Z3375,Z6965,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z479 76),(R Z5023 u107 107),Z7706,(R u76 Z479 76)⟩,⟨Z1372,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1372,Z1372⟩,⟨(R u121 Z2547 121),Z6690,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,Z7122,Z3608,Z3608⟩⟩,⟨⟨Z679,(R (R Z5294 u48 48) u112 112),Z7828,Z679⟩,⟨(R Z1655 u128 128),(R Z6046 u18 18),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2740 u61 61),Z6780,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3830,Z7262,Z3830,Z3830⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5434 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1841 u40 40),(R Z6256 u28 28),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u57 Z3020 57),Z6859,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4308 u90 90),Z7428,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4340,(R Z7445 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5439,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,Z6272,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6865,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z261,(R (R Z4666 u48 48) u112 112),Z7582,Z261⟩,⟨(R u7 Z1132 7),(R Z5582 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,Z6460,Z2213,Z2213⟩,⟨Z3385,(R Z6982 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z514 u12 12),Z5034,Z7714,(R Z514 u12 12)⟩,⟨Z1378,(R (R Z5819 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2560,Z6708,Z2560,Z2560⟩,⟨Z3614,(R Z7131 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z686,Z5308,Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z6062 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,Z6785,Z2761,Z2761⟩,⟨Z3840,Z7270,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4405 u93 93),(R Z7495 u18 18),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R Z5475 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1968 102),Z6334,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3107,Z6888,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z315 7),Z4931,Z7605,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5633 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6520,Z2310,Z2310⟩,⟨Z3446,Z7024,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z582 76),(R Z5206 u90 90),(R Z7739 u28 28),(R u76 Z582 76)⟩,⟨Z1461,Z5942,Z1461,Z1461⟩,⟨Z2619,Z6727,Z2619,Z2619⟩,⟨Z3661,Z7170,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z714 7),(R Z5347 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z6104,Z1714,Z1714⟩,⟨(R u63 Z2843 63),Z6806,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3877,(R Z7311 u18 18),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4508 u100 100),(R (R Z7522 u18 18) u28 28),(R u65 Z64 65)⟩,⟨Z1047,(R Z5513 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z6372 u18 18),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3229 63),Z6919,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4961,Z7631,(R u1 Z389 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5685 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u126 Z2380 126),Z6572,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z7064,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z598 76),(R Z5231 u93 93),(R Z7764 u28 28),(R u76 Z598 76)⟩,⟨(R u63 Z1563 63),Z5988,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2661,Z6747,Z2661,Z2661⟩,⟨Z3735,(R Z7204 u18 18),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5386 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1766,Z6168,Z1766,Z1766⟩,⟨(R u57 Z2947 57),Z6825,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4082,(R Z7356 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4624 u48 48) u112 112),(R Z7550 u18 18),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R (R (R Z5552 u48 48) u93 93) u107 107) u112 112),Z1103,Z1103⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨Z3333,(R (R Z6949 u18 18) u28 28),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4992 u100 100),(R Z7688 u28 28),Z440⟩,⟨Z1353,(R (R Z5768 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2507,Z6632,Z2507,Z2507⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨(R Z650 u93 93),Z5272,Z7794,(R Z650 u93 93)⟩,⟨Z1633,Z6022,Z1633,Z1633⟩,⟨(R u120 Z2693 120),Z6764,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3789,Z7242,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5419 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6220,Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R Z6846 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4240,(R Z7404 u18 18),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4352,Z7455,(R u1 Z15 1)⟩,⟨(R u20 Z922 20),(R Z5446 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z6871,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4676,(R Z7590 u28 28),(R Z271 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5593 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨Z3412,Z6986,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5040 u48 48) u112 112),Z7720,(R u76 Z522 76)⟩,⟨Z1389,Z5833,Z1389,Z1389⟩,⟨(R Z2584 u18 18),Z6714,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3620,Z7143,Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R Z5318 u90 90) u107 107),Z695,Z695⟩,⟨(R u1 Z1674 1),Z6070,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2770 u118 118),Z6790,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3859,Z7288,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4434 u107 107),(R (R Z7502 u18 18) u28 28),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),Z5483,(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨(R u7 Z1993 7),Z6348,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),Z6892,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4940 u90 90) u100 100),Z7611,(R u71 Z325 71)⟩,⟨Z1177,Z5639,Z1177,Z1177⟩,⟨(R Z2320 u61 61),(R Z6536 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,Z7033,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z586 76),(R Z5213 u107 107),(R Z7744 u28 28),(R u76 Z586 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5958,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2632,Z6731,Z2632,Z2632⟩,⟨Z3670,Z7175,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z6116 u18 18),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2858 120),Z6810,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,(R Z7322 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,(R (R Z7527 u18 18) u28 28),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R Z5517 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R Z6380 u18 18),Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6925,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4971 u93 93),(R Z7649 u28 28),(R u1 Z404 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5691 u48 48) u100 100) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2393 126),Z6592,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,Z7074,Z3528,Z3528⟩⟩,⟨⟨Z609,Z5239,(R Z7768 u28 28),Z609⟩,⟨Z1585,Z5998,Z1585,Z1585⟩,⟨Z2665,Z6751,Z2665,Z2665⟩,⟨Z3754,(R Z7213 u18 18),Z3754,Z3754⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5392 u90 90),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1776,Z6184,Z1776,Z1776⟩,⟨(R u121 Z2951 121),Z6831,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4096 u48 48) u112 112),Z7367,(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4636,(R Z7561 u18 18),(R Z163 u12 12)⟩,⟨Z1108,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1108,Z1108⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,⟨Z3351,(R Z6955 u18 18),Z3351,Z3351⟩⟩,⟨⟨(R Z461 u12 12),(R Z5000 u100 100),(R Z7693 u28 28),(R Z461 u12 12)⟩,⟨Z1361,Z5774,Z1361,Z1361⟩,⟨(R u57 Z2518 57),Z6648,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,Z7106,Z3577,Z3577⟩⟩,⟨⟨Z654,(R Z5283 u107 107),Z7806,Z654⟩,⟨Z1638,Z6030,Z1638,Z1638⟩,⟨(R (R Z2716 u84 84) u100 100),Z6770,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3805,(R Z7251 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5424 u48 48) u93 93) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6232,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6850,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7410 u18 18),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4386 u93 93) u107 107),Z7477,(R u65 Z19 65)⟩,⟨Z943,(R Z5450 u100 100),Z943,Z943⟩,⟨(R Z1923 u103 103),Z6304,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3071,Z6879,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z292 102),Z4704,(R Z7595 u28 28),(R u102 Z292 102)⟩,⟨(R u7 Z1148 7),Z5613,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6492,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z574 76),(R Z5193 u90 90),Z7728,(R u76 Z574 76)⟩,⟨Z1393,(R (R Z5843 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2590,Z6718,Z2590,Z2590⟩,⟨Z3644,Z7152,Z3644,Z3644⟩⟩,⟨⟨Z701,(R Z5325 u90 90),Z701,Z701⟩,⟨(R u65 Z1694 65),Z6080,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),(R Z6794 u18 18),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,Z7299,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R Z7508 u18 18),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5490 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2083,(R Z6356 u18 18),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z6897,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4948 u90 90),Z7616,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u20 Z1194 20),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2344,(R Z6546 u28 28),Z2344,Z2344⟩,⟨Z3501,Z7051,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z590 76),Z5218,(R Z7748 u28 28),(R u76 Z590 76)⟩,⟨(R u126 Z1546 126),Z5968,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2638,Z6737,Z2638,Z2638⟩,⟨Z3715,Z7181,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5358 u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z6130 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6815,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3886,Z7326,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z7532 u18 18),Z88⟩,⟨(R Z1075 u93 93),(R (R (R (R Z5525 u48 48) u93 93) u100 100) u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2157,(R Z6394 u18 18),Z2157,Z2157⟩,⟨Z3319,Z6937,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4981,Z7663,(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5700 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2413 63),Z6604,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3545,(R Z7082 u18 18),Z3545,Z3545⟩⟩,⟨⟨Z621,Z5243,Z7778,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),Z6005,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u20 Z2670 20),Z6755,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1789,(R Z6196 u28 28),Z1789,Z1789⟩,⟨(R u121 Z2955 121),Z6837,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4108,Z7385,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4650 u48 48) u112 112),Z7569,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5564 u93 93),Z1116,Z1116⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z3359,Z6962,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z470 76),Z5016,Z7701,(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),(R Z5792 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R Z7118 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z663,Z5290,Z7817,Z663⟩,⟨Z1646,Z6040,Z1646,Z1646⟩,⟨Z2723,Z6775,Z2723,Z2723⟩,⟨Z3823,Z7258,Z3823,Z3823⟩⟩,⟨⟨Z859,(R Z5429 u93 93),Z859,Z859⟩,⟨Z1834,Z6244,Z1834,Z1834⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6855,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4288 u48 48) u90 90) u112 112),Z7416,(R (R (R Z4288 u48 48) u90 90) u112 112),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4395 u48 48) u93 93) u112 112),(R Z7490 u18 18),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5468,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1957 102),Z6316,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6884,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4923 u93 93),Z7601,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5621 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2297,Z6504,Z2297,Z2297⟩,⟨Z3430,Z7009,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z578 76),(R Z5200 u90 90),(R Z7734 u28 28),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R Z5898 u18 18),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u118 118),Z6722,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,Z7161,Z3651,Z3651⟩⟩,⟨⟨Z705,(R (R (R (R Z5333 u48 48) u90 90) u93 93) u112 112),Z705,Z705⟩,⟨(R u65 Z1701 65),Z6094,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,(R Z6799 u18 18),Z2837,Z2837⟩,⟨Z3873,(R Z7307 u18 18),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4486 u48 48) u100 100) u112 112),(R Z7515 u18 18),(R u1 Z42 1)⟩,⟨Z1032,Z5499,Z1032,Z1032⟩,⟨(R u57 Z2093 57),(R (R Z6364 u18 18) u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),Z6901,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4957 u107 107),Z7622,(R u7 Z339 7)⟩,⟨Z1210,(R Z5670 u100 100),Z1210,Z1210⟩,⟨Z2348,(R Z6562 u28 28),Z2348,Z2348⟩,⟨Z3512,Z7059,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z594 76),(R Z5225 u93 93),(R Z7753 u28 28),(R u76 Z594 76)⟩,⟨Z1555,(R Z5976 u18 18),Z1555,Z1555⟩,⟨Z2648,Z6742,Z2648,Z2648⟩,⟨Z3725,Z7194,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R Z5377 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),Z6148,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2940 57),(R Z6819 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4062,Z7345,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4603 u107 107),(R Z7544 u18 18),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1086,Z1086⟩,⟨Z2164,Z6404,Z2164,Z2164⟩,⟨Z3323,Z6942,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),Z4985,Z7676,(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5757 u107 107),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6622,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3564,Z7095,Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R (R Z5251 u48 48) u100 100) u112 112),Z7785,Z632⟩,⟨Z1614,Z6014,Z1614,Z1614⟩,⟨Z2680,Z6760,Z2680,Z2680⟩,⟨Z3783,Z7225,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z823 1),(R Z5406 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6206,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4221,(R Z7399 u18 18),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4655 u48 48) u112 112),(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5570 u48 48) u93 93) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2204,Z6446,Z2204,Z2204⟩,⟨Z3376,Z6967,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z481 76),(R Z5024 u107 107),Z7708,(R u76 Z481 76)⟩,⟨Z1373,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1373,Z1373⟩,⟨(R u121 Z2548 121),Z6692,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7126,Z3609,Z3609⟩⟩,⟨⟨Z680,(R (R Z5296 u48 48) u112 112),Z7830,Z680⟩,⟨(R Z1656 u128 128),(R Z6048 u18 18),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2741 u61 61),Z6781,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3833,Z7263,Z3833,Z3833⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5435,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1843 u40 40),Z6260,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3021 57),Z6860,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4316 u93 93),Z7436,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40520 ok40520)
