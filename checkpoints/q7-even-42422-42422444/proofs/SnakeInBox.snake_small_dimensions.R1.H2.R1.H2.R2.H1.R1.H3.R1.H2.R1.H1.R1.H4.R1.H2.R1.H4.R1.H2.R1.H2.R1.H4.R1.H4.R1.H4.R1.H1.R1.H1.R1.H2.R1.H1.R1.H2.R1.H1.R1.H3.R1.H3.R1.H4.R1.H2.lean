import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s20036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822320292945868685340) (lf 90117) (lf 90117)) (node (lf 105564995961004) (lf 1117002666804461640) (lf 105564995961004) (lf 105564995961004)) (lf 123160269275294) (lf 3424615)) (node (node (lf 7527046286980976582794) (lf 112163071557696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55531042054213) (lf 855780694075883568) (lf 55531042054213) (lf 55531042054213)) (lf 13355938164705535475786) (lf 14362001415)) (node (node (lf 85232590831888008332066826) (lf 1026915279751823404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388921925) (lf 936849886958714892) (lf 44535388921925) (lf 44535388921925)) (lf 140754200363192) (lf 123151745499147)) (node (node (lf 58827831877675) (lf 123152416636982) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295802005) (lf 828755801064947750) (lf 14295802005) (lf 14295802005)) (lf 3309867) (lf 1008918473160097816))) (node (node (node (lf 4630585349) (lf 963856089278496796) (lf 4630585349) (lf 4630585349)) (node (lf 34638576050203) (lf 1008918473160212556) (lf 34638576050203) (lf 34638576050203)) (lf 17248821457) (lf 3252619)) (node (node (lf 1695903) (lf 13422641224) (lf 1695903) (lf 1695903)) (node (lf 125908377247941) (lf 936849886690279432) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 94567328563244)) (node (node (lf 990878240020267148) (lf 918828889097732140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886822541) (lf 7674701299961603538964) (lf 130305886822541) (lf 130305886822541)) (lf 3162371) (lf 85767946993688)) (node (node (lf 33538393350181) (lf 109957203165242) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101239497) (lf 909828291207708714) (lf 15101239497) (lf 15101239497)) (lf 3375425) (lf 125351439925272))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (node (lf 34638576148511) (lf 1008922871877861460) (lf 34638576148511) (lf 34638576148511)) (lf 129757943210180) (lf 3539325)) (node (node (lf 1450129) (lf 14362034262) (lf 1450129) (lf 1450129)) (node (lf 126457663258818) (lf 828743704692031500) (lf 126457663258818) (lf 126457663258818)) (lf 7449944113) (lf 116557561364534)) (node (node (lf 14966841503) (lf 136347495383094) (lf 14966841503) (lf 14966841503)) (node (lf 16040730831) (lf 1044936278686892054) (lf 16040730831) (lf 16040730831)) (lf 3244301) (lf 16643981336)) (node (node (lf 1062944631225090188) (lf 1117015860944044090) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765561280206010400794) (lf 8560226095687728234544) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3457357) (lf 136349911810076))) (node (node (node (lf 1155211) (lf 15301640246) (lf 1155211) (lf 1155211)) (node (lf 12953575601) (lf 1026943867054456922) (lf 12953575601) (lf 12953575601)) (lf 8121032807) (lf 85771235835932)) (node (node (lf 47832447000599) (lf 15301689444) (lf 47832447000599) (lf 47832447000599)) (node (lf 1908937) (lf 8781343810401557757964) (lf 1908937) (lf 1908937)) (lf 991351) (lf 954875280517398604)) (node (node (lf 1315075282931302404) (lf 954875276826345526) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1008921229322158224) (lf 1071957876719599642) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3424537) (lf 112155286781976)) (node (node (lf 16040468655) (lf 8412634141893413404744) (lf 16040468655) (lf 16040468655)) (node (lf 14832804045) (lf 1071971072872398928) (lf 14832804045) (lf 14832804045)) (lf 3473755) (lf 1026906483658768412)))) (node (node (node (node (lf 286731) (lf 900805694495195164) (lf 286731) (lf 286731)) (node (lf 1515685) (lf 1026930673317609544) (lf 1515685) (lf 1515685)) (lf 1585320401457348688) (lf 3441003)) (node (node (lf 385035) (lf 123158187999296) (lf 385035) (lf 385035)) (node (lf 97926681115943860034904068) (lf 5460866824533992112136) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1941613) (lf 15033171979)) (node (node (lf 10604470410) (lf 7527136367765052981292) (lf 10604470410) (lf 10604470410)) (node (lf 44535388872717) (lf 7674701295563557027852) (lf 44535388872717) (lf 44535388872717)) (lf 1711431637323710524) (lf 9329000538)) (node (node (lf 90068884532267570048622602) (lf 136347495776310) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104422856248672278) (lf 909828290939273254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309873) (lf 1026937269984591896))) (node (node (node (lf 4630814725) (lf 1116978477548650524) (lf 4630814725) (lf 4630814725)) (node (lf 1414163272302936090) (lf 8412724216084984234060) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 7181492323) (lf 3449251)) (node (node (lf 1140957193) (lf 13690945612) (lf 1140957193) (lf 1140957193)) (node (lf 8412670172896167502018) (lf 7674701293364533772296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 909419) (lf 864785695783780396)) (node (node (lf 6375596059) (lf 94565114265644) (lf 6375596059) (lf 6375596059)) (node (lf 8707854109071898132620) (lf 6272586621870053474326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3449251) (lf 442392)) (node (node (lf 97318390292645) (lf 954875276826345530) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159665344712) (lf 8781505956480817807402) (lf 123159665344712) (lf 123159665344712)) (lf 3522881) (lf 10469425180))) (node (node (node (lf 79791760533807327459983364) (lf 125355869110316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12886466734) (lf 1026938369496268886) (lf 12886466734) (lf 12886466734)) (lf 1062977070777794724) (lf 3441023)) (node (node (lf 1812111379) (lf 14362165334) (lf 1812111379) (lf 1812111379)) (node (lf 1646665) (lf 7674512144379207122956) (lf 1646665) (lf 1646665)) (lf 1657385143260479536) (lf 105557411708939)) (node (node (lf 12953297041) (lf 963875879145439286) (lf 12953297041) (lf 12953297041)) (node (lf 1958095) (lf 8191210135125922136086) (lf 1958095) (lf 1958095)) (lf 3260687) (lf 1026915279751708696)) (node (node (lf 3288719399) (lf 136347495776314) (lf 3288719399) (lf 3288719399)) (node (lf 6241869909) (lf 999903583229689918) (lf 6241869909) (lf 6241869909)) (lf 3375445) (lf 7527046286976412385308))) (node (node (node (lf 1155085) (lf 12885426234) (lf 1155085) (lf 1155085)) (node (lf 17248559281) (lf 125351439925338) (lf 17248559281) (lf 17248559281)) (lf 66527500738633) (lf 11543085063)) (node (node (lf 84023517546408279781031942) (lf 16643981418) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15638077641) (lf 828753600296828940) (lf 15638077641) (lf 15638077641)) (lf 974951) (lf 1008918473160097803)) (node (node (lf 15369281669) (lf 1117004865827602486) (lf 15369281669) (lf 15369281669)) (node (lf 6107619411) (lf 828755800930730020) (lf 6107619411) (lf 6107619411)) (lf 3440925) (lf 7114014744)) (node (node (lf 12819226791) (lf 954873078205808712) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 8560172060188781084734) (lf 53332690034775) (lf 53332690034775)) (lf 3318163) (lf 900805692213379100)))) (node (node (node (node (lf 1138821) (lf 8265060165114212745244) (lf 1138821) (lf 1138821)) (node (lf 12349374612) (lf 954875277229064268) (lf 12349374612) (lf 12349374612)) (lf 17248821471) (lf 3408241)) (node (node (lf 1187979) (lf 136352327729216) (lf 1187979) (lf 1187979)) (node (lf 117111747289283) (lf 8559964864919107715080) (lf 117111747289283) (lf 117111747289283)) (lf 7315742765) (lf 15301959780)) (node (node (lf 10478164998020038606868) (lf 864785693569187884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 130306155323595) (lf 8560199054298754662412) (lf 130306155323595) (lf 130306155323595)) (lf 7449862207) (lf 1117015862219309152)) (node (node (lf 11678343306) (lf 963875879145439290) (lf 11678343306) (lf 11678343306)) (node (lf 1761431) (lf 1071957877524906022) (lf 1761431) (lf 1761431)) (lf 3522871) (lf 1008923970718318616))) (node (node (node (lf 13221568645) (lf 9150611967044938924060) (lf 13221568645) (lf 13221568645)) (node (lf 4362575917) (lf 9150611993433217990732) (lf 4362575917) (lf 4362575917)) (lf 57731139018789) (lf 3187075)) (node (node (lf 5435957257) (lf 136353133035596) (lf 5435957257) (lf 5435957257)) (node (lf 8412670172896167501956) (lf 8560226073697495678984) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7449960527) (lf 94567328858156)) (node (node (lf 1302683) (lf 1035922479409578028) (lf 1302683) (lf 1302683)) (node (lf 5436465227) (lf 828752501456273430) (lf 5436465227) (lf 5436465227)) (lf 3383707) (lf 13690830872)) (node (node (lf 130303739125901) (lf 116554273030202) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354475966664) (lf 882806693846089776) (lf 136354475966664) (lf 136354475966664)) (lf 3408201) (lf 112160655638556))) (node (node (node (lf 109960827576452) (lf 475190) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819218590) (lf 8412724221582542372950) (lf 12819218590) (lf 12819218590)) (lf 108203214782563847118798886) (lf 94567328481304)) (node (node (lf 46731190542357) (lf 15435874394) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874249) (lf 6272568601973985820684) (lf 57729796874249) (lf 57729796874249)) (lf 958547) (lf 7114014731)) (node (node (lf 123155906789520) (lf 1116998268757737526) (lf 123155906789520) (lf 123155906789520)) (node (lf 53331750395977) (lf 6272640667264605274138) (lf 53331750395977) (lf 53331750395977)) (lf 3195157) (lf 112155286749208)) (node (node (lf 4228243499) (lf 963875879414054976) (lf 4228243499) (lf 4228243499)) (node (lf 6510321741) (lf 936856486981271620) (lf 6510321741) (lf 6510321741)) (lf 3490133) (lf 9150359765465805717532))) (node (node (node (lf 81000834017446539126980612) (lf 14362001466) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1614019) (lf 1026943867457142880) (lf 1614019) (lf 1614019)) (lf 136904835915977) (lf 1138742)) (node (node (lf 14362591383) (lf 1026915279751790636) (lf 14362591383) (lf 14362591383)) (node (lf 99739700883462732043010058) (lf 8560054939110678544396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 1117004867103031372)) (node (node (lf 10847144912193109417990) (lf 1008923970718318646) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1744981) (lf 8560081973902582349860) (lf 1744981) (lf 1744981)) (lf 3162407) (lf 954873077803057176)) (node (node (lf 1450033) (lf 9150539933640156676168) (lf 1450033) (lf 1450033)) (node (lf 6510338079) (lf 8781587038866296668234) (lf 6510338079) (lf 6510338079)) (lf 3473761) (lf 85769020981276)))) (node (node (node (node (lf 1089541) (lf 8265096193911231774748) (lf 1089541) (lf 1089541)) (node (lf 1396180759362191382) (lf 9150539935839179931724) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1843421) (lf 3506545)) (node (node (lf 1302667) (lf 13422510152) (lf 1302667) (lf 1302667)) (node (lf 125907840344261) (lf 828759097586614280) (lf 125907840344261) (lf 125907840344261)) (lf 7315693645) (lf 1138794)) (node (node (lf 86322065875085) (lf 9150485875051465343020) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510062301381) (lf 828753600833699860) (lf 121510062301381) (lf 121510062301381)) (lf 17249018081) (lf 85765799510040)) (node (node (lf 26941055131661) (lf 105560230330426) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711868629) (lf 7010555475006696325162) (lf 16711868629) (lf 16711868629)) (lf 3473723) (lf 1117010363385823256))) (node (node (node (lf 11074183301) (lf 11543199788) (lf 11074183301) (lf 11074183301)) (node (lf 35738356244535) (lf 9150548947436481200212) (lf 35738356244535) (lf 35738356244535)) (lf 130307766132933) (lf 3416479)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (node (lf 15503843523) (lf 6051198665889813790732) (lf 15503843523) (lf 15503843523)) (lf 16040706222) (lf 3892756491)) (node (node (lf 10671579287) (lf 116553870164022) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 882806692101259286) (lf 7449731147) (lf 7449731147)) (lf 3260681) (lf 15033171992)) (node (node (lf 130303739076749) (lf 117654858416186) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1071957878195994672) (lf 52232909840411) (lf 52232909840411)) (lf 3244363) (lf 123155772080156))) (node (node (node (lf 106507) (lf 14227767350) (lf 106507) (lf 106507)) (node (lf 175926223028272) (lf 1026938369899003990) (lf 175926223028272) (lf 175926223028272)) (lf 130857454854310) (lf 85771235541020)) (node (node (lf 14295474325) (lf 126458870415456) (lf 14295474325) (lf 14295474325)) (node (lf 15638012101) (lf 828747003226963980) (lf 15638012101) (lf 15638012101)) (lf 1666396741098553426) (lf 105562445135936)) (node (node (lf 2617548835) (lf 1008916274136809526) (lf 2617548835) (lf 2617548835)) (node (lf 101553310987325458780586000) (lf 7453250302382673575962) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211543) (lf 7113981976)) (node (node (lf 7449600047) (lf 1026926275271098432) (lf 7449600047) (lf 7449600047)) (node (lf 6241755165) (lf 936859785516154954) (lf 6241755165) (lf 6241755165)) (lf 3490135) (lf 918820090991263772))) (node (node (node (lf 112711552966797) (lf 15435874362) (lf 112711552966797) (lf 112711552966797)) (node (lf 42336097181763) (lf 1035953265735155812) (lf 42336097181763) (lf 42336097181763)) (lf 136355080077512) (lf 12886040640)) (node (node (lf 1269787) (lf 918828887084318764) (lf 1269787) (lf 1269787)) (node (lf 927853687049044106) (lf 8560081960708442816524) (lf 927853687049044106) (lf 927853687049044106)) (lf 1693419988264583272) (lf 116557561544788)) (node (node (lf 1884327) (lf 1117010363385823286) (lf 1884327) (lf 1884327)) (node (lf 102762974726246480931749908) (lf 7674701308757696561188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3309863) (lf 109958276907032)) (node (node (lf 11215908654132681342992) (lf 963880278534307912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 105784551419033653416149022) (lf 3391845) (lf 864776896402423836))))) (node (node (node (node (node (lf 155653) (lf 7896107269240841109532) (lf 155653) (lf 155653)) (node (lf 97318457409680) (lf 8412724213885960978504) (lf 97318457409680) (lf 97318457409680)) (lf 1008928926440472734) (lf 3457383)) (node (node (lf 7527046286980775231620) (lf 116561118134336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042086981) (lf 104465953628222) (lf 55531042086981) (lf 55531042086981)) (lf 13355938164705535475754) (lf 14362001419)) (node (node (lf 85232590957989897410068490) (lf 94565114003500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388921869) (lf 999900281742016524) (lf 44535388921869) (lf 44535388921869)) (lf 893021) (lf 123154631229530)) (node (node (lf 58827831861283) (lf 1117015860944044086) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510330671253) (lf 828759099599880230) (lf 121510330671253) (lf 121510330671253)) (lf 3375405) (lf 1035940071326973976))) (node (node (node (lf 1409392645) (lf 9150548916650155622428) (lf 1409392645) (lf 1409392645)) (node (lf 1414164371881812010) (lf 1035940071327088716) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6913040483) (lf 3375481)) (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (node (lf 117111747289221) (lf 1044936277747367944) (lf 117111747289221) (lf 117111747289221)) (lf 15906480301) (lf 94561892663303)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132676) (lf 8560172037099036901396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195139) (lf 1026906483658555416)) (node (node (lf 26941055082509) (lf 1026930672914726970) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950549) (lf 936849888971980842) (lf 16711950549) (lf 16711950549)) (lf 3408193) (lf 1117018059967332376))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (node (lf 4228341815) (lf 1026937270387376212) (lf 4228341815) (lf 4228341815)) (lf 129757943210148) (lf 3359103)) (node (node (lf 1712273) (lf 123159664394326) (lf 1712273) (lf 1712273)) (node (lf 126458200129730) (lf 7010429357724455305228) (lf 126458200129730) (lf 126458200129730)) (lf 7449747505) (lf 9328869430)) (node (node (lf 12953313437) (lf 900825483422728246) (lf 12953313437) (lf 12953313437)) (node (lf 1695947) (lf 1071957876451164182) (lf 1695947) (lf 1695947)) (lf 3162383) (lf 94561624227864)) (node (node (lf 1062946280693858444) (lf 125351439925306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287405265141786) (lf 882809992917844030) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178833) (lf 774704901438930972))) (node (node (node (lf 1269899) (lf 15435874358) (lf 1269899) (lf 1269899)) (node (lf 12953526449) (lf 1035951066443415642) (lf 12953526449) (lf 12953526449)) (lf 7047274569) (lf 85769020735499)) (node (node (lf 84022336846697872777953286) (lf 136354743648356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1646729) (lf 7010501415318493364236) (lf 1646729) (lf 1646729)) (lf 8121147495) (lf 963882479772155980)) (node (node (lf 1315106069256880132) (lf 112156226453558) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1008921229187940496) (lf 7674701303260138422298) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3490073) (lf 117653516009496)) (node (node (lf 11745452199) (lf 918844282260521032) (lf 11745452199) (lf 11745452199)) (node (lf 14832803997) (lf 1071978769453793374) (lf 14832803997) (lf 14832803997)) (lf 3490139) (lf 85769020948508)))) (node (node (node (node (lf 286739) (lf 9150485866255372320796) (lf 286739) (lf 286739)) (node (lf 1515669) (lf 9150611991234194735176) (lf 1515669) (lf 1515669)) (lf 193520556818524) (lf 3457387)) (node (node (lf 647179) (lf 125357211287616) (lf 647179) (lf 647179)) (node (lf 112713432342723) (lf 6272523563778688778248) (lf 112713432342723) (lf 112713432342723)) (lf 893035) (lf 15033524320)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 100344827939109294114947084) (lf 8560145011103226118156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2105581) (lf 136348770959450)) (node (node (lf 90068884532267569981440010) (lf 900825483422728250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1540295949585891350) (lf 936849888703545382) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3359031) (lf 116555346771992))) (node (node (node (lf 9463472261) (lf 1008892085552283676) (lf 9463472261) (lf 9463472261)) (node (lf 4362575931) (lf 1008918473831350348) (lf 4362575931) (lf 4362575931)) (lf 7181459523) (lf 3473785)) (node (node (lf 3288473613) (lf 123158993305676) (lf 3288473613) (lf 3288473613)) (node (lf 7822338331541218279556) (lf 8560145008904202862600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909415) (lf 918828891312324652)) (node (node (lf 4228112407) (lf 8412724198492798189612) (lf 4228112407) (lf 4228112407)) (node (lf 8707854107422429315212) (lf 828747003898052630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3482023) (lf 475160)) (node (node (lf 97318390292621) (lf 963882476215304250) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354475983060) (lf 8560172049193664806954) (lf 136354475983060) (lf 136354475983060)) (lf 3547567) (lf 10469457948))) (node (node (node (lf 9740205138888510980100) (lf 126455380754476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12886466718) (lf 1035945568885227606) (lf 12886466718) (lf 12886466718)) (lf 1892455) (lf 3473791)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (node (lf 57729796874309) (lf 8191020978444014092300) (lf 57729796874309) (lf 57729796874309)) (lf 1657384043480219696) (lf 112159514787898)) (node (node (lf 15101075613) (lf 105559156588598) (lf 15101075613) (lf 15101075613)) (node (lf 16040845519) (lf 8560145016600784257046) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 94565113888792)) (node (node (lf 4228259887) (lf 7527172407557188288576) (lf 4228259887) (lf 4228259887)) (node (lf 6241869901) (lf 1044939579503476798) (lf 6241869901) (lf 6241869901)) (lf 3391829) (lf 774704903854850076))) (node (node (node (lf 42334217805837) (lf 13422362682) (lf 42334217805837) (lf 42334217805837)) (node (lf 1153027620231119024) (lf 1117018059967332442) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8121032777) (lf 11543085067)) (node (node (lf 1294487) (lf 94561892745260) (lf 1294487) (lf 1294487)) (node (lf 15638012041) (lf 7453232280287582666764) (lf 15638012041) (lf 15638012041)) (lf 974935) (lf 1008918476045942860)) (node (node (lf 125355869642884) (lf 116554273030198) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151171) (lf 7010528450110397169700) (lf 5839151171) (lf 5839151171)) (lf 3490077) (lf 136347495383064)) (node (node (lf 16040452263) (lf 8265096218100487585864) (lf 16040452263) (lf 16040452263)) (node (lf 6510338139) (lf 8191291221909447508030) (lf 6510338139) (lf 6510338139)) (lf 3375457) (lf 918820090991296540)))) (node (node (node (node (lf 1597573) (lf 918820093004709916) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 8265096220299510841420) (lf 34638307581975) (lf 34638307581975)) (lf 1843423) (lf 3441009)) (node (node (lf 1302673) (lf 112163608428616) (lf 1302673) (lf 1302673)) (node (lf 125907840311491) (lf 8559982879317617229832) (lf 125907840311491) (lf 125907840311491)) (lf 893029) (lf 15435874315)) (node (node (lf 10478164998020038606860) (lf 7527172396562072010796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713566560397) (lf 8781559983183671934988) (lf 112713566560397) (lf 112713566560397)) (lf 210014640652382) (lf 136348770959466)) (node (node (lf 1417261) (lf 105559156588602) (lf 1417261) (lf 1417261)) (node (lf 14967038103) (lf 8560145025396877279270) (lf 14967038103) (lf 14967038103)) (lf 3359035) (lf 1026938369496236056))) (node (node (node (lf 10000375941) (lf 1035913683316555804) (lf 10000375941) (lf 10000375941)) (node (lf 4362575901) (lf 1035940071595622476) (lf 4362575901) (lf 4362575901)) (lf 107598678076773038304280644) (lf 3219847)) (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (node (lf 15503794371) (lf 8560289124092278980616) (lf 15503794371) (lf 15503794371)) (lf 16040902862) (lf 1008900883859898412)) (node (node (lf 1302679) (lf 1116987273641803820) (lf 1302679) (lf 1302679)) (node (lf 6376005711) (lf 828753600967917590) (lf 6376005711) (lf 6376005711)) (lf 3178761) (lf 14227767320)) (node (node (lf 97318390243469) (lf 116555346772026) (lf 97318390243469) (lf 97318390243469)) (node (lf 52233044189211) (lf 936849889374634032) (lf 52233044189211) (lf 52233044189211)) (lf 3490121) (lf 116558702215196))) (node (node (node (lf 13422895236) (lf 12885426230) (lf 13422895236) (lf 13422895236)) (node (lf 1581121) (lf 8486511197877514797142) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 112159514787864)) (node (node (lf 10182728842672787832836) (lf 868442) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1477237857751474244) (lf 828744804203675660) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 974947) (lf 9329000506)) (node (node (lf 123158188507292) (lf 918844280247222326) (lf 123158188507292) (lf 123158188507292)) (node (lf 5436448841) (lf 828753601236353050) (lf 5436448841) (lf 5436448841)) (lf 3227925) (lf 116553870131224)) (node (node (lf 7449468971) (lf 1008911876090445888) (lf 7449468971) (lf 7449468971)) (node (lf 6510321693) (lf 999906881764573252) (lf 6510321693) (lf 6510321693)) (lf 3539285) (lf 85765799723036))) (node (node (node (lf 112711552868493) (lf 737338) (lf 112711552868493) (lf 112711552868493)) (node (lf 13624713411) (lf 9150612004428334268512) (lf 13624713411) (lf 13624713411)) (lf 136904835899593) (lf 1138746)) (node (node (lf 13745439023113) (lf 1116987273641377836) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291179273090748661770) (lf 828759097855049740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 116557561413716)) (node (node (lf 88859811120685952352403462) (lf 1026938369496236086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 855785095276511268) (lf 51132995625029) (lf 51132995625029)) (lf 3211559) (lf 963880277192015896)) (node (node (lf 3288719405) (lf 963880277460566088) (lf 3288719405) (lf 3288719405)) (lf 6376087639) (lf 3490145) (lf 1116978477548388380)))) (node (node (node (node (lf 872488965) (lf 954848890023739420) (lf 872488965) (lf 872488965)) (node (lf 16711688377) (lf 8265105227498765598796) (lf 16711688377) (lf 16711688377)) (lf 15101305041) (lf 3359091)) (node (node (lf 1433739) (lf 123158724870216) (lf 1433739) (lf 1433739)) (node (lf 125908377215173) (lf 8560081958509419560968) (lf 125908377215173) (lf 125908377215173)) (lf 7315693613) (lf 16643981319)) (node (node (lf 10537312397) (lf 7822338316140471222316) (lf 10537312397) (lf 10537312397)) (node (lf 130306155323589) (lf 855785094202769428) (lf 130306155323589) (lf 130306155323589)) (lf 17249018049) (lf 864776894657298456)) (node (node (lf 33538124898341) (lf 1116998268757737530) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101255881) (lf 8560081977201117233194) (lf 15101255881) (lf 15101255881)) (lf 3506491) (lf 123151745499160))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 4362592315) (lf 1008922871206723668) (lf 4362592315) (lf 4362592315)) (lf 130307766132901) (lf 3441021)) (node (node (lf 1187977) (lf 126458065109076) (lf 1187977) (lf 1187977)) (node (lf 15503909059) (lf 6124985642184786214924) (lf 15503909059) (lf 15503909059)) (lf 131407076245678) (lf 105557411676171)) (node (node (lf 12819095707) (lf 117653516009526) (lf 12819095707) (lf 12819095707)) (node (lf 7449862223) (lf 909828289865531414) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 15301640216)) (node (node (lf 792728653582860428) (lf 1117010363385823290) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765570287955625001034) (lf 8191210149419573297200) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293515) (lf 125354795368476))) (node (node (node (lf 221195) (lf 14362001462) (lf 221195) (lf 221195)) (node (lf 175926223011888) (lf 9150611998930776129622) (lf 175926223011888) (lf 175926223011888)) (lf 1908841) (lf 954848888546885643)) (node (node (lf 14295408773) (lf 15033253984) (lf 14295408773) (lf 14295408773)) (node (lf 1712329) (lf 7010456379322219577356) (lf 1712329) (lf 1712329)) (lf 991349) (lf 105560230330379)) (node (node (lf 2885984291) (lf 1026930672914726966) (lf 2885984291) (lf 2885984291)) (node (lf 123709085556937) (lf 828759098794573850) (lf 123709085556937) (lf 123709085556937)) (lf 3227927) (lf 136347495350296)) (node (node (lf 11879702699) (lf 7822338331533634011208) (lf 11879702699) (lf 11879702699)) (node (lf 15101305045) (lf 999910180299456586) (lf 15101305045) (lf 15101305045)) (lf 3359067) (lf 954848888547098652))) (node (node (node (lf 6346382602072256233604) (lf 868410) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 46734412128323) (lf 1117019159479009382) (lf 46734412128323) (lf 46734412128323)) (lf 59930565173323) (lf 13690830859)) (node (node (lf 50031738724379) (lf 954857684640153644) (lf 50031738724379) (lf 50031738724379)) (node (lf 113263389532298) (lf 855785093665898508) (lf 113263389532298) (lf 113263389532298)) (lf 206716307161204) (lf 1117009265149542484)) (node (node (lf 15436464295) (lf 125351037190198) (lf 15436464295) (lf 15436464295)) (node (lf 12544308438262509764628) (lf 8560145024297365651492) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162411) (lf 954875276826345496)) (node (node (lf 106114751783085) (lf 1008916274136957000) (lf 106114751783085) (lf 106114751783085)) (lf 123160269340878) (lf 3424613) (lf 864776897476165660))))) (node (node (node (node (node (lf 286725) (lf 900805693421453340) (lf 286725) (lf 286725)) (node (lf 105564995960976) (lf 1008916274808094792) (lf 105564995960976) (lf 105564995960976)) (lf 1843297) (lf 3359083)) (node (node (lf 139275) (lf 117660629778496) (lf 139275) (lf 139275)) (node (lf 97926090784102505085681668) (lf 114361558278224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13355938164705535279146) (lf 737287)) (node (node (lf 86871888846986) (lf 1116987273641410604) (lf 86871888846986) (lf 86871888846986)) (node (lf 42336231399437) (lf 1071957875780075532) (lf 42336231399437) (lf 42336231399437)) (lf 892989) (lf 125353654517850)) (node (node (lf 90067113590792198824411146) (lf 125351439925302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120960574849172) (lf 855785095410728998) (lf 120960574849172) (lf 120960574849172)) (lf 3178801) (lf 112157300195352))) (node (node (node (lf 2483134469) (lf 1035913683048022044) (lf 2483134469) (lf 2483134469)) (node (lf 1414164371881811994) (lf 112157300310092) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 7181475939) (lf 3408249)) (node (node (lf 927837191354318986) (lf 116561923440716) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 125907840311429) (lf 1071957875511640072) (lf 125907840311429) (lf 125907840311429)) (lf 130307430383788) (lf 94561892663307)) (node (node (lf 2080595991) (lf 7896161321232462676012) (lf 2080595991) (lf 2080595991)) (node (lf 8117504253868195217548) (lf 7674755343157132083220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3318163) (lf 85769020735512)) (node (node (lf 33538124849165) (lf 109958276907066) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711852233) (lf 999900283755282474) (lf 16711852233) (lf 16711852233)) (lf 3440961) (lf 126450951569432))) (node (node (node (lf 40133852274697) (lf 11543461932) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228309039) (lf 9150611997831264501844) (lf 4228309039) (lf 4228309039)) (lf 127558718357668) (lf 3383707)) (node (node (lf 14027202705) (lf 125358687682646) (lf 14027202705) (lf 14027202705)) (node (lf 126458200178888) (lf 7231790286609372577804) (lf 126458200178888) (lf 126458200178888)) (lf 7047094321) (lf 123154631229494)) (node (node (lf 15100797085) (lf 918839882200645686) (lf 15100797085) (lf 15100797085)) (node (lf 16040714443) (lf 7231979443291280621590) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 918828887084204056)) (node (node (lf 1433647) (lf 1117018059967332410) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 909831590682116158) (lf 1810525) (lf 1810525)) (lf 3244369) (lf 774704901707366428))) (node (node (node (lf 1400971) (lf 868406) (lf 1400971) (lf 1400971)) (node (lf 141300197695665) (lf 123152416637018) (lf 141300197695665) (lf 141300197695665)) (lf 8121032805) (lf 85771235967004)) (node (node (lf 84023517438318590189256710) (lf 15435907174) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15638012101) (lf 7453223273088327909388) (lf 15638012101) (lf 15638012101)) (lf 8121147479) (lf 112156226453515)) (node (node (lf 11611185285) (lf 1008918473160097846) (lf 11611185285) (lf 11611185285)) (node (lf 5839167571) (lf 8191210137324945391642) (lf 5839167571) (lf 5839167571)) (lf 3162395) (lf 123151745237016)) (node (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (node (lf 14832738461) (lf 1071984267011932264) (lf 14832738461) (lf 14832738461)) (lf 3211615) (lf 1116978477548355612)))) (node (node (node (node (lf 548883) (lf 7822338307344378200092) (lf 548883) (lf 548883)) (node (lf 1351829) (lf 1035937872572366920) (lf 1351829) (lf 1351829)) (lf 193520556802128) (lf 3506539)) (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (node (lf 117111478853827) (lf 7453115184498247565320) (lf 117111478853827) (lf 117111478853827)) (lf 7315742821) (lf 15301640199)) (node (node (lf 15944730714125) (lf 7896071249239915102252) (lf 15944730714125) (lf 15944730714125)) (node (lf 100344827939109294114897932) (lf 7453367388276404027404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941725) (lf 123152416636939)) (node (node (lf 95669055742090) (lf 918839882200645690) (lf 95669055742090) (lf 95669055742090)) (node (lf 1827031) (lf 999900283486847014) (lf 1827031) (lf 1827031)) (lf 3408183) (lf 1117009263874179096))) (node (node (node (lf 10000343173) (lf 9150593952646429409308) (lf 10000343173) (lf 10000343173)) (node (lf 4094124077) (lf 9150593979034708475980) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3506553)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 8412634141899923931268) (lf 8560172030501967134728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449960551) (lf 954857688331354156)) (node (node (lf 6375596055) (lf 1026915280154820652) (lf 6375596055) (lf 6375596055)) (node (lf 8707854109071898083468) (lf 7010456384819777716246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3514795) (lf 12885426200)) (node (node (lf 130304007577771) (lf 112157300195386) (lf 130304007577771) (lf 130304007577771)) (node (lf 136353804878024) (lf 8560226092389193351210) (lf 136353804878024) (lf 136353804878024)) (lf 3195205) (lf 105563585773596))) (node (node (node (lf 9664798852) (lf 11543593004) (lf 9664798852) (lf 9664798852)) (node (lf 105565935485086) (lf 117654858448982) (lf 105565935485086) (lf 105565935485086)) (lf 61029942616103) (lf 3506559)) (node (node (lf 5570256915) (lf 15033172058) (lf 5570256915) (lf 5570256915)) (node (lf 44535120437257) (lf 8559955859918876213260) (lf 44535120437257) (lf 44535120437257)) (lf 974965) (lf 116557561364538)) (node (node (lf 15101075601) (lf 1008911876090232886) (lf 15101075601) (lf 15101075601)) (node (lf 1712209) (lf 8560172038198548529174) (lf 1712209) (lf 1712209)) (lf 3326223) (lf 3892756504)) (node (node (lf 7449485359) (lf 918839883140268096) (lf 7449485359) (lf 7449485359)) (node (lf 6241869853) (lf 1071961177267748926) (lf 6241869853) (lf 6241869853)) (lf 3424597) (lf 8412490002516081475612))) (node (node (node (lf 80999653353768227677749252) (lf 13690830906) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1597507) (lf 126450951569498) (lf 1597507) (lf 1597507)) (lf 136904835916005) (lf 11543863340)) (node (node (lf 14362591383) (lf 864785690750533676) (lf 14362591383) (lf 14362591383)) (node (lf 1663051) (lf 7010528436916257636364) (lf 1663051) (lf 1663051)) (lf 974903) (lf 112157300195339)) (node (node (lf 10846928735012479320070) (lf 116555346772022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839151123) (lf 8560054952304818077732) (lf 5839151123) (lf 5839151123)) (lf 3195173) (lf 105559156588568)) (node (node (lf 16040583343) (lf 8412670170690432434248) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034719) (lf 8560226103384309628990) (lf 53332690034719) (lf 53332690034719)) (lf 3408225) (lf 954848888547131420)))) (node (node (node (node (lf 1597579) (lf 9150503880653881835548) (lf 1597579) (lf 1597579)) (node (lf 1396180759832092710) (lf 8412670172889455689804) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 15101321425) (lf 3457393)) (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (node (lf 125908377182403) (lf 828753600028393480) (lf 125908377182403) (lf 125908377182403)) (lf 893005) (lf 15436177510)) (node (node (lf 10537361557) (lf 8412616112101741101100) (lf 10537361557) (lf 10537361557)) (node (lf 121509793849485) (lf 5682272796012252938260) (lf 121509793849485) (lf 121509793849485)) (lf 210014640652350) (lf 10469212184)) (node (node (lf 26941055131685) (lf 1008911876090232890) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101255893) (lf 8560172046994641551398) (lf 15101255893) (lf 15101255893)) (lf 3391803) (lf 1035945568885194776))) (node (node (node (lf 11074117765) (lf 1116978477548781596) (lf 11074117765) (lf 11074117765)) (node (lf 4094009373) (lf 1117004865827848268) (lf 4094009373) (lf 4094009373)) (lf 107598678076773038304280612) (lf 3375485)) (node (node (lf 9731940489) (lf 14227816532) (lf 9731940489) (lf 9731940489)) (node (lf 15503909065) (lf 5534689831825006821388) (lf 15503909065) (lf 15503909065)) (lf 16040902830) (lf 94567328989228)) (node (node (lf 1564831) (lf 105557411708982) (lf 1564831) (lf 1564831)) (node (lf 7449747535) (lf 828755799991205910) (lf 7449747535) (lf 7449747535)) (lf 3211529) (lf 14362001432)) (node (node (lf 130304007577765) (lf 1117009263874179130) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133398278171) (lf 999900284157935664) (lf 51133398278171) (lf 51133398278171)) (lf 3162443) (lf 117658213859356))) (node (node (node (lf 13422952585) (lf 13422362678) (lf 13422952585) (lf 13422952585)) (node (lf 1441187619047702576) (lf 1008923971389489238) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257831) (lf 10470121500)) (node (node (lf 10537312389) (lf 16643981402) (lf 10537312389) (lf 10537312389)) (node (lf 14027399365) (lf 7453160222693544607756) (lf 14027399365) (lf 14027399365)) (lf 974931) (lf 136348770959418)) (node (node (lf 123158188507280) (lf 954873077803057206) (lf 123158188507280) (lf 123158188507280)) (node (lf 6510223437) (lf 828755800259641370) (lf 6510223437) (lf 6510223437)) (lf 3277077) (lf 117653515976728)) (node (node (lf 4228243495) (lf 105560230543424) (lf 4228243495) (lf 4228243495)) (node (lf 6241820749) (lf 1044942878038360132) (lf 6241820749) (lf 6241820749)) (lf 3359063) (lf 864776894657511452))) (node (node (node (lf 95118293049477) (lf 15033172026) (lf 95118293049477) (lf 95118293049477)) (node (lf 1663171) (lf 1035951066711900256) (lf 1663171) (lf 1663171)) (lf 128108541542600) (lf 12885426183)) (node (node (lf 153933305790484) (lf 864785690750566444) (lf 153933305790484) (lf 153933305790484)) (node (lf 99740291233317385855918090) (lf 7010555458514021908492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2039929) (lf 1008922874092453972)) (node (node (lf 1425575) (lf 1035945568885194806) (lf 1425575) (lf 1425575)) (node (lf 12544308438262509879364) (lf 909828290805055524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227943) (lf 1008916274136809496)) (node (node (lf 4362477613) (lf 8265105225299742343240) (lf 4362477613) (lf 4362477613)) (lf 6376087631) (lf 3514795) (lf 7527136358968959959068)))) (node (node (node (node (lf 1409359877) (lf 9150539909450900865052) (lf 1409359877) (lf 1409359877)) (node (lf 16644571321) (lf 963882477557563468) (lf 16644571321) (lf 16644571321)) (lf 1843409) (lf 3391859)) (node (node (lf 1695883) (lf 125357748158536) (lf 1695883) (lf 1695883)) (node (lf 117111478853765) (lf 855785093397463048) (lf 117111478853765) (lf 117111478853765)) (lf 7315497005) (lf 16643981323)) (node (node (lf 14832345237) (lf 918828888023990316) (lf 14832345237) (lf 14832345237)) (node (lf 114912724033677) (lf 936849887495585812) (lf 114912724033677) (lf 114912724033677)) (lf 17248821441) (lf 918820090991050776)) (node (node (lf 24741897609229) (lf 918844280247222330) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950551) (lf 855785095679164458) (lf 16711950551) (lf 16711950551)) (lf 3522875) (lf 136347495645208))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 4362592311) (lf 116555346821204) (lf 4362592311) (lf 4362592311)) (lf 128108474179749) (lf 3473789)) (node (node (lf 11879456905) (lf 14227947604) (lf 11879456905) (lf 11879456905)) (node (lf 15503909071) (lf 6272559594774731063308) (lf 15503909071) (lf 15503909071)) (lf 131407076245678) (lf 105562444922934)) (node (node (lf 14966579355) (lf 123151745237046) (lf 14966579355) (lf 14966579355)) (node (lf 1712335) (lf 936849887629803542) (lf 1712335) (lf 1712335)) (lf 3178765) (lf 15435874328)) (node (node (lf 1062946280693907620) (lf 7114276922) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12765570287955625000986) (lf 8560145030894435418160) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3342667) (lf 126454307012636))) (node (node (node (lf 352267) (lf 737334) (lf 352267) (lf 352267)) (node (lf 106115691389105) (lf 1035945569153761366) (lf 106115691389105) (lf 106115691389105)) (lf 7047274597) (lf 963856087935844363)) (node (node (lf 116558702747780) (lf 136354475212896) (lf 116558702747780) (lf 116558702747780)) (node (lf 15638077641) (lf 7453178237092054122508) (lf 15638077641) (lf 15638077641)) (lf 958565) (lf 105562445267008)) (node (node (lf 2886000675) (lf 109958276907062) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229322191048) (lf 909828290133966874) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3277079) (lf 105557411708952)) (node (node (lf 11879702695) (lf 7896125307828606435400) (lf 11879702695) (lf 11879702695)) (node (lf 15101305037) (lf 999913478834339920) (lf 15101305037) (lf 15101305037)) (lf 3391835) (lf 963856087936057372))) (node (node (node (lf 7526974222789667537028) (lf 16643981370) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 46734412161093) (lf 101165137043478) (lf 46734412161093) (lf 46734412161093)) (lf 59930565173291) (lf 14227767307)) (node (node (lf 50031738740763) (lf 963864884029112364) (lf 50031738740763) (lf 50031738740763)) (node (lf 113263322349706) (lf 882806691430170636) (lf 113263322349706) (lf 113263322349706)) (lf 17249018041) (lf 1008923970718318603)) (node (node (lf 15436464295) (lf 136347495645238) (lf 15436464295) (lf 15436464295)) (node (lf 14832804037) (lf 8560172045895129923620) (lf 14832804037) (lf 14832804037)) (lf 3195179) (lf 963882476215304216)) (node (node (lf 106114751766673) (lf 1026930672914874440) (lf 106114751766673) (lf 106114751766673)) (lf 1008928926440472734) (lf 3457381) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 155659) (lf 8412616103305648078876) (lf 155659) (lf 155659)) (node (lf 105564995944592) (lf 9150593976835685220424) (lf 105564995944592) (lf 105564995944592)) (lf 53332690051153) (lf 3391851)) (node (node (lf 647185) (lf 12885639232) (lf 647185) (lf 647185)) (node (lf 97926681079912863791333380) (lf 936853183950094398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13355929156955920744490) (lf 1138778)) (node (node (lf 10470252682) (lf 7379562415175108132908) (lf 10470252682) (lf 10470252682)) (node (lf 59928820162629) (lf 7453340366678639755276) (lf 59928820162629) (lf 59928820162629)) (lf 761917) (lf 7114276875)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 882806693175001126) (lf 1761367) (lf 1761367)) (lf 3211569) (lf 1117004865827602456))) (node (node (node (lf 4630618117) (lf 85769021243420) (lf 4630618117) (lf 4630618117)) (node (lf 11584834534455803985946) (lf 1117004865827717196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6778806307) (lf 3424633)) (node (node (lf 1187857) (lf 117661435084876) (lf 1187857) (lf 1187857)) (node (lf 125908377182341) (lf 7231979435594699227144) (lf 125908377182341) (lf 125908377182341)) (lf 7449960551) (lf 864785690750451723)) (node (node (lf 4228112411) (lf 9150548925446248644652) (lf 4228112411) (lf 4228112411)) (node (lf 8707800064226900869260) (lf 8560226080294565445652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326211) (lf 11543085080)) (node (node (lf 90673421238059478307651596) (lf 1117002666804314170) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16711950537) (lf 1071957877793341482) (lf 16711950537) (lf 16711950537)) (lf 3506497) (lf 94568469331996))) (node (node (node (lf 9739988966106397196292) (lf 123156845821996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105565935485086) (lf 1117009263874359380) (lf 105565935485086) (lf 105565935485086)) (lf 129757741613220) (lf 3408255)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (node (lf 126458200178882) (lf 7453151215494289850380) (lf 126458200178882) (lf 126458200178882)) (lf 1657385143260479568) (lf 9329000502)) (node (node (lf 15101075615) (lf 954868679756480566) (lf 15101075615) (lf 15101075615)) (node (lf 1827023) (lf 7674701301061115166742) (lf 1827023) (lf 1827023)) (lf 3244303) (lf 954857684640038936)) (node (node (lf 3288719403) (lf 126450951569466) (lf 3288719403) (lf 3288719403)) (node (lf 6510321755) (lf 936853188446388286) (lf 6510321755) (lf 6510321755)) (lf 3342675) (lf 7084324429206577840156))) (node (node (node (lf 1663115) (lf 16643981366) (lf 1663115) (lf 1663115)) (node (lf 17248559289) (lf 1117015860944044122) (lf 17248559289) (lf 17248559289)) (lf 7047258185) (lf 1116978478823964700)) (node (node (lf 84023517546408279848181766) (lf 136354877866086) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13490495625) (lf 8560027917512914272268) (lf 13490495625) (lf 13490495625)) (lf 8121147447) (lf 112159514902604)) (node (node (lf 15369347237) (lf 1035940071326974006) (lf 15369347237) (lf 15369347237)) (node (lf 6107603027) (lf 828753601907441700) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 125351036928024)) (node (node (lf 16040452267) (lf 7896161336625625464904) (lf 16040452267) (lf 16040452267)) (node (lf 1008927826794610844) (lf 7674728344649111994430) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277151) (lf 864776894657544220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820091930968092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491669) (lf 1117002666804592712) (lf 12416491669) (lf 12416491669)) (lf 15101321425) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 12885770304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125907571876035) (lf 828744803935240200) (lf 125907571876035) (lf 125907571876035)) (lf 7315742797) (lf 15301640203)) (node (node (lf 51129237069845) (lf 8412580083304722071596) (lf 51129237069845) (lf 51129237069845)) (node (lf 114912724082885) (lf 8191264172823892541452) (lf 114912724082885) (lf 114912724082885)) (lf 17181802716) (lf 123154631311456)) (node (node (lf 11544125578) (lf 954868679756480570) (lf 11544125578) (lf 11544125578)) (node (lf 14967038103) (lf 1044936279760633894) (lf 14967038103) (lf 14967038103)) (lf 3424567) (lf 117653784674328))) (node (node (node (lf 11074084997) (lf 1026906484061798428) (lf 11074084997) (lf 11074084997)) (node (lf 4094124061) (lf 1026932872340865100) (lf 4094124061) (lf 4094124061)) (lf 59930162520133) (lf 3539321)) (node (node (lf 3288473609) (lf 13691076684) (lf 3288473609) (lf 3288473609)) (node (lf 8412670170696942895236) (lf 8560199052099731406856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61030076833871) (lf 963864887586111532)) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 1695823) (lf 8191048005539336503318) (lf 1695823) (lf 1695823)) (lf 3547567) (lf 13422362648)) (node (node (lf 95119232770189) (lf 963886874261880890) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354475983048) (lf 855785096081817648) (lf 136354475983048) (lf 136354475983048)) (lf 3227973) (lf 109961632350236))) (node (node (node (lf 109960827576452) (lf 136350985551916) (lf 109960827576452) (lf 109960827576452)) (node (lf 105565935485086) (lf 1117010363385856086) (lf 105565935485086) (lf 105565935485086)) (lf 13208400242012188368994) (lf 3539327)) (node (node (lf 1220629) (lf 15301640282) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 8781316788803793485836) (lf 57729259970569) (lf 57729259970569)) (lf 958563) (lf 9328869434)) (node (node (lf 105563720745104) (lf 1026926274868150326) (lf 105563720745104) (lf 105563720745104)) (node (lf 5436465225) (lf 8560226081394077073430) (lf 5436465225) (lf 5436465225)) (lf 3178773) (lf 105557411676184)) (node (node (lf 3154468903) (lf 954868681233039424) (lf 3154468903) (lf 3154468903)) (node (lf 6510321749) (lf 909834889216999492) (lf 6510321749) (lf 6510321749)) (lf 3473749) (lf 774704904928591900))) (node (node (node (lf 81000833945388945089052676) (lf 14227767354) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 5033730115) (lf 136347495776346) (lf 5033730115) (lf 5033730115)) (lf 128108608659657) (lf 442379)) (node (node (lf 1753239) (lf 900814488306368556) (lf 1753239) (lf 1753239)) (node (lf 58829979623499) (lf 7453250294686092181516) (lf 58829979623499) (lf 58829979623499)) (lf 7986798679) (lf 112159515033676)) (node (node (lf 10847144907794593103878) (lf 1117009263874179126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 7010555471708161441828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227941) (lf 918844280247222296)) (node (node (lf 8781505959783715651750) (lf 954873079279550536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510338135) (lf 8781695118660283990078) (lf 6510338135) (lf 6510338135)) (lf 3440993) (lf 1026906483658801180)))) (node (node (node (node (lf 13020250244) (lf 954848888949997596) (lf 13020250244) (lf 13020250244)) (node (lf 1396180759832092694) (lf 954875278302806092) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 17248821471) (lf 3482023)) (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (node (lf 117111747322053) (lf 828755799051681800) (lf 117111747322053) (lf 117111747322053)) (lf 892973) (lf 868363)) (node (node (lf 10537361549) (lf 900814490588217388) (lf 10537361549) (lf 10537361549)) (node (lf 130305886871693) (lf 7453160227091591118868) (lf 130305886871693) (lf 130305886871693)) (lf 210014640521278) (lf 85765531074584)) (node (node (lf 33538393350187) (lf 1026926274868150330) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150857) (lf 8560226090190170095654) (lf 14430150857) (lf 14430150857)) (lf 3440955) (lf 117654858416152))) (node (node (node (lf 13221601413) (lf 11543167020) (lf 13221601413) (lf 13221601413)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (lf 107598678076773038304034852) (lf 3391869)) (node (node (lf 1187981) (lf 123159530176596) (lf 1187981) (lf 1187981)) (node (lf 14430101699) (lf 5682263784414951669772) (lf 14430101699) (lf 14430101699)) (lf 131407076245678) (lf 1116987274916986924)) (node (node (lf 1826975) (lf 109955995090998) (lf 1826975) (lf 1826975)) (node (lf 6375989323) (lf 855785094336987158) (lf 6375989323) (lf 6375989323)) (lf 3227913) (lf 737304)) (node (node (lf 130304007577741) (lf 1026938369496236090) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909905947) (lf 1044936280431722544) (lf 52232909905947) (lf 52232909905947)) (lf 3195211) (lf 10469720092))) (node (node (node (lf 109960827576452) (lf 13690830902) (lf 109960827576452) (lf 109960827576452)) (node (lf 175926223028284) (lf 9150593984532266614870) (lf 175926223028284) (lf 175926223028284)) (lf 16040911015) (lf 774704907143184412)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (node (lf 1646789) (lf 6272586616372495335436) (lf 1646789) (lf 1646789)) (lf 811091) (lf 954868683447631936)) (node (node (lf 123158188490896) (lf 109957203165238) (lf 123158188490896) (lf 123158188490896)) (node (lf 6510223433) (lf 7010528444612839030810) (lf 6510223433) (lf 6510223433)) (lf 3162391) (lf 125351036895256)) (node (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 6241820701) (lf 1071964475802632260) (lf 6241820701) (lf 6241820701)) (lf 3424599) (lf 900805692213346332))) (node (node (node (lf 112711552835717) (lf 15301640250) (lf 112711552835717) (lf 112711552835717)) (node (lf 1613893) (lf 1117015860944126048) (lf 1613893) (lf 1613893)) (lf 136355080093896) (lf 12885426187)) (node (node (lf 153933305774088) (lf 900814488306401324) (lf 153933305774088) (lf 153933305774088)) (node (lf 927853687049044106) (lf 7453277316283856453644) (lf 927853687049044106) (lf 927853687049044106)) (lf 1693419988264583272) (lf 1026937272601968724)) (node (node (lf 15436464295) (lf 117654858416182) (lf 15436464295) (lf 15436464295)) (node (lf 12544308438262509879316) (lf 1071957877390688292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260711) (lf 1026930672914726936)) (node (node (lf 3288702993) (lf 8412679177889687191624) (lf 3288702993) (lf 3288702993)) (lf 6376087583) (lf 3375461) (lf 7822284264148849655836)))) (node (node (node (node (lf 2483101701) (lf 8412679153700431380508) (lf 2483101701) (lf 2483101701)) (node (lf 34638710399019) (lf 9150548943038434689100) (lf 34638710399019) (lf 34638710399019)) (lf 2105569) (lf 3424627)) (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (node (lf 125907571875973) (lf 882806691161735176) (lf 125907571875973) (lf 125907571875973)) (lf 15906676941) (lf 16644137080)) (node (node (lf 14832345229) (lf 8412634126500250615852) (lf 14832345229) (lf 14832345229)) (node (lf 121509793800333) (lf 1044936278552674324) (lf 121509793800333) (lf 121509793800333)) (lf 141303889002688) (lf 963856087935844376)) (node (node (lf 59926403964941) (lf 954873077803057210) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711868617) (lf 882806693443436586) (lf 16711868617) (lf 16711868617)) (lf 3350935) (lf 123152416636952))) (node (node (node (lf 73735) (lf 112161729380396) (lf 73735) (lf 73735)) (node (lf 34638576148527) (lf 8412724220483030745172) (lf 34638576148527) (lf 34638576148527)) (lf 130307497435301) (lf 3506557)) (node (node (lf 14026940553) (lf 136353669906516) (lf 14026940553) (lf 14026940553)) (node (lf 117661570236610) (lf 6493920523659648335884) (lf 117661570236610) (lf 117661570236610)) (lf 7449944145) (lf 112159514787894)) (node (node (lf 14966579351) (lf 125351036928054) (lf 14966579351) (lf 14966579351)) (node (lf 14966989007) (lf 999900282413105174) (lf 14966989007) (lf 14966989007)) (lf 3195149) (lf 868376)) (node (node (lf 1062946280693907596) (lf 123152416636986) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287955624935450) (lf 8560172052492199690288) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375437) (lf 10469851164))) (node (node (node (lf 614411) (lf 15033172022) (lf 614411) (lf 614411)) (node (lf 12953575609) (lf 1117010363385987158) (lf 12953575609) (lf 12953575609)) (lf 66527500755045) (lf 85767946993675)) (node (node (lf 30238650343447) (lf 126459138850916) (lf 30238650343447) (lf 30238650343447)) (node (lf 14027399305) (lf 8191048000041778364428) (lf 14027399305) (lf 14027399305)) (lf 958549) (lf 918844284475113544)) (node (node (lf 1351717) (lf 1117002666804314166) (lf 1351717) (lf 1351717)) (node (lf 941365585509941392) (lf 936849887898239002) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293463) (lf 109955995090968)) (node (node (lf 12819243183) (lf 918844281186779208) (lf 12819243183) (lf 12819243183)) (node (lf 15101304989) (lf 1044949475108126800) (lf 15101304989) (lf 15101304989)) (lf 3440987) (lf 85767947206684))) (node (node (node (lf 7527046280383705464964) (lf 109964048269376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55530505183301) (lf 765696606900404250) (lf 55530505183301) (lf 55530505183301)) (lf 61030076604459) (lf 14228217940)) (node (node (lf 85231410240267290920763402) (lf 1008900880973905964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1679437) (lf 909828289194442764) (lf 1679437) (lf 1679437)) (lf 16712016057) (lf 117654858416139)) (node (node (lf 1400875) (lf 1026943867054456886) (lf 1400875) (lf 1400875)) (node (lf 14832803989) (lf 8560226089090658467876) (lf 14832803989) (lf 14832803989)) (lf 3244331) (lf 112156226453528)) (node (node (lf 864788446912544912) (lf 109958277054536) (lf 864788446912544912) (lf 864788446912544912)) (lf 123160269340830) (lf 3506533) (lf 7527172387765978988572))))))
set_option maxRecDepth 524288 in
private def p20036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc602f82f085eb017c17a406f80b201ba1bdc4df06f50de626f837886ef137c1bb418b80ba062a1bac4df06e9062602e8188886f137421b443389ba10ca21ac4dd0869182e314861e8c0318a430045d78c52175a2c7c6290b1d158631485608bf718a42fd45f58c7218d22b7c6210add154e31085528b6b18c462c45218c6214822d5c6310b6916a62d585a88b3b16ac2ce45f38bea17ca2f1c5f50bc517462fa85d08b6717d42d9456b8bea15aa302c6170c15180e30b86028b83185c2e045fd8c2e17f226cc64509b1167e322860486df167c1b745e78c1e179a291c6330a4516b631985ac8adb18cc2b645098c82142231bc63f0a1118d631b85088c3718d428445c78c7a1422293c63b0a11136630d84d886df171c1b7400f8a4e003a291c523001d1486290800e98af010c62b4c6b819601046354c3980ca30e260dc0c31835020e030808280ff018403f42f980ce0be20c6c0650319063e032818e80fb018403e407b80c201ea040c061010104160318104820f018c0834c2984ea30a2610c031184132060578c80981314746044c6f826603aa2becc6f0af9336628e8c0a99af128c1914ca7824e010c1098ca699ab04dc209815087fb0d1c20983fc99a7030c1af4b3b9712084c59d40038256000a2dec59f0b791596318856499a303040ee8202897b079c25e454986920292047c549011d308e0178c22986700bc6194ccf818a0cf4052433f867e029202bc03100ad0136015804c999b078410245558c1e1552665c2ef113133262d585a904b5331e17f835e82e305c40474c57839e315a2dbc6330b6d331603281db01490bee03382fa8a870e440764005807e023c2a186310a66012c002885098c7023c63180e485fb019c17e4cc3859a0d62660c0970146080a303c6070c7232fe3238512997b025c1024cbb803601c22a3c547011d32e62258349097932de05b80a4832301940f381908a8f151c29b804a996b02840498cb385b632c620e83608a9b15340474caf813e080a632c5370b8931662a1808e90a331640b7461d81b20e122f4c6390c3a13622c4c23b10a115e611e893a8abf028404f84b8800700fc00185e90af205b4005800518c9000e01f853b0abe000a0b8c58902e132b612186c88aef003c04785770a4516062f48580995701940c845af8c4216ba2a2c545011d319e110808f18ce03fa654c5370a81329e06580e2830b08840c24ca5878e0da41f483bc994701740c24c9789b6325a2cac6390b2932860168c22993f03041024c7b80c202e40d98c7a993b189c2d244f989f2326e28486250c7218da27dc4db09f514b629685d0993307740ba4c9789c213e22eec6390bb9189e31486268a97152c04745d98bb217d43264c9589b6138427dc4fb06ce0f2431283770b9718e42e54c9389d60fbc28b4c9184860892629c0b718a515462a886330a69323e12880a10971323605d814e8af718c42bd4053805e014a645c40f080115d631085748a6f188429b4c8180863202026c0b500993226020808f18c603a22c9c6450b25321e061841d02a932160508250990700b40274c81803a011a29fc6330a7d304626c85091822186a63fc5170c871424608864298fb30042fb4c5f89b2317c2fb4c7b806a01ea639c05d0086057463981870ae631e6319857c8b1316242ba4c77808631ca63ac547011d31ce0ae816e98e3046c0a74003808e000c0714c6f8c66161a636c02d0099156e310855a98c7156c2c4c6210a8d1496292858898a7018408d8c528aaf18c42ab457198c615c2635c12501c531a631885708acf18cc2b34c678ace15de31985448abb1574307857698cb038c023855718c718c42994c618c66154262fc6450c353176292857898b718e43034c598af2023c292854a98af05740b64c55882610022c2c1f9011e1614318854298a700cc03d4c5188c2212a30ac09504a107a60f481748a5714ac30a4c0789c2145460184f68b230d34191410980c60422125c4e1180d0926125809f049114be29785908a5b14b43164c4f87a6102a088c0fb022114c631185310c86138428b4c419882164a626c5f30a5a169c12b4c4b89da145a624c5a10b1719142c54c478812172c31c85ec988b136c27d4c4381c2085a30fc61f09b115a62b485cd8c5217322b1c52d0ac5166e2f185f50b35176e32285da9883191431145298a52163c10b4c3f8b92175632285d4987b13cc61dc0e1071130e60f2818c86c7102431386290bdd0d761ae809706c530de26f836506e930d61a383fc986702f4026405385d6014a17bc27505ed0ff61c683fc9863019c1a1827505f930be04b80a102a1013e05d804e985b183c2ae4c2b8a1217ec314863a98530d0c15f4c2786960292612c3dd06510ff609b83fc984702ec0264c218176307e173804e82af0f74196415382ae024c0a94c1d8946143a60dc415067e0d82210c1e109750bde033834305ed106e210841b0a1d306619e82d507ff09c416043fb87fe02841fd4c178a12095431b86390b4530560b4801698270f942874c118c8a18d2607c4db09f210d4606c6250bf318e42fc4c0b894630261ee850e82fb115c0be4c0789f2301628a8c038c463006322864297ff136c27284fa97fb136c5fdc4e709f52fe611c822b044505f60f1817c97ef0f1c1f48bf586d20eea27bc4db09ed2fce1a983571459) (ReplayFast.packedGroup 6 0xca235fc6550d661ad604e809b0132019412884b904862ea433246b3845a136c6cf865916ae1b041e786370ba217cc1e7806700c2103435983e50d7e1b0c1b38db706e91ace1e7806100c604840678db30d851a46348847a8d5717d4350c625192d1a461e9822d09b61a442fa862517fa19c2348c4910d3111f611684db0c5a18dc5fe8d9e88f7195435086910d5a1aac32b83d7045e139c26d806700ca311431285f51b5617a435a847b08fa2e82355c4e702961acc6d583cf00ce01840318c450c4a18b42e585f306ee0dd4067840d02420f943558db786120c0457f46918d4219546cb869107c60f6c5b746918d62018c32886910cae03ec59580e10d5e0e545b7469180c2018c343465584361a7c32a86910cd936ae1b386b09a5314242ce8c908d23098c3484d2180c201942508daa8d23018403281bf03761224250815f0d321a44338842508ca139c60746558caa19ca5abc06100c62d461f1868781b20482125c4db0486092a33fcd210a4d19566cb821b0d3e097c32a867f03021a6233fc09b02ea01940318b2916a22d5c10986708cab19fc32a80fb0d0d2bd60ce819515e92dbe04c809102a12b8e571819916dd1a2e21284348cff052c116806100c636e46db83e50242099c06780d90a1e122433f868b079e34a26dcc22d09b612746dc8dbb8a4e189c6954d2989b618dc29385d11a51326e64d8bfa9b73018403183c507aa0f4409080d90de936de11684db00c2018c35f86eb17f6189c6da8527078a0f3c09080d90dc136d624886ee9b670d9c1bb4c4389e6310a61fc3d709e603840688389187e0dda53fc5c70a56131a114c06500c608a453f8cdc9b6318142cc4daf8b8e17f42194dad837e026c04882049b57059c0e04d279a4e120a6d4c6430a29364e1168d929b4f122c24b86b49b47139c6d14da58a5219226d1c217188a14bc317452182ba14826d0c0fb19ba08926cfc4910d8d36761b083289b37006c0248ca90c2d366629683769b2f02640754d2d9a5a149a6a1cd4306e913e626d84f89b2b22e4452827f1129364e24881810c36164c1114d918bba17b42054d8f80ba071c2a54d8d8826100a680c2711a01362e0ea812f18e9362627485149b0f04d40524d85818204dc0524d8386920b126c0c33d06bd35fe0ed81a9031935f623284371af7303427b4d7989b62ff41188c9a9aef34942414d75899235ce295862a8aa3034c2a880489ae3030c05b8ac89adf006c181806e9adb049406580fe9ad732a40364d698be618da6b3c0b10662318a6b2c06503ca0292631c04118c515f60e381f90afa328a6a6c3431a99358e2f1864d0bc21814254848109a6144a6b0c39507360aaa103c0b900fd0806103809504012ea60c084a9175112c608e850e87eb0fd425885129abf090c5fe8c030a2d357660085128fdb1fb4119898e9ab70d941bb4d5586ca35526acc40b1aaf17cc3264d5599260ddc2e686489aa7146c2874d5187b634726a7c4a90a2934ee1158d3a9a9b09d41604d4b886635262fd86088563350c1bd42a98552004c1584d478b8e351629584ca9a87174431b4d418a32143a69fc3eb078e102a68fc48d1a3d34f62e585f90866135c1ba43c387e60f0a242c48b090934ee11d82269a730a841c24d378542111a242c4a9090934d62e685969a67167c2df4d318bda1022697c3eb077d34b62e683769a571384622424d83ca0932694c62706ee1354622430b86aa12541854d2387a6348a693c59f0c3532de1e48cb6993b327412b41a783ea069a68fc05f00ba347a692c6270c11348e02d80590466044a690c6271889347e21284869a3b14742874cb786ce0f025b2c061196d2d2613882d7057d2cbe01b807c965b2cb40928b48965b2cbc596812d16c92cbe0958127025e2cba5a4c129024e2d2219fc13701860cfa68dc5570a79346601080af059e012a68bc4a30655345604b80950971038e095821301c5344e0988115020934460568027061201c2687c20301460d7a638c0c1036e31c2686c13502a9342616d8360836f0304629811b006606dc03e80dd07c23422685c0610241319e1f1850e978b01740e88c668ae315c40b74b3b96762f12684c2690a1d341e19e82c085bf0b7c02a4d0585b60b12132c2650a1d340e06282049a030b641604cff8486062a67ec01b059a0c240248cfb995201ba67cc1e1040515fe2bf855b194d33de04f814e99eb0984679c1df193d33c60e98c7499df03041af4ced87c2143a613c221024e03fa0a0c141184d33ae1ea8508984f07b46134cdb99b6034a674c30900dd339e27f821c99cb0abc24f8c248adf15bc2a04ce3867a0afa670c0950126093266fc1b90a1d33762c9861a99b7155c2a744bb83da12ea661c271058d32ee29b804a98e7108c6074c59892617d2428c1ed0499191613882d9055d19062e183588c7f0a6431ec49f088118ee2a0855301a518e613882ae8c6b1424319c5a904ad18c601a81b9064201fa314c1290b6915be2b781608c43010c4284171808605c20c2c05d0309187e0588cc28c2f016465d460f839e31ca025c03f0095011e01f8046809300fc02440ff80b603fa0b6c04302d901c602c8070830f01740c3410180b60402081c05b020501b602c806c85e7017c1794173808605ca0b7c04302dd03a602080e881cb010407240e78082039a071c04101c5)) (q (ReplayFast.packedGroup 6 0x28661e983d9142520461ea83cf07ae204240ec81d07b2286270ec23d04ad386e0f881bc9bb317441bd445f88be13da205c3ef0816376223dc3ef08f518ce319864e9c3310942468e17985610d270ac0fb100d384e27583f318fd38466ab840894930fbc5244e0f847a37d2706c09f1955381e2498e069c170d3464d4d2589da08f428a46b189c634943584df388c237f46f986488e07118438146f585321bd2704c0c306c1381e23286aa9c0b11b42204e0386ae35a2700cc5b1bff18442634dfd89d212ac2894a5387e6294a27dc0d109f534e604f81548c1712a42328d388c13182c30484869bf70a642234df98952301a6fbc6050c9614526facc9d17f937ce3138c969b1312ac6c44df1826202926f7c4930a1137b62128de89bd7352421a4de989c2303a6f3c1db0409379631284f69bc7119c37d4de186ae132a0f1c1e31955092e254824a816b02c405a45c187b217026afc4ed1abd2f160938bc495eb02ec02a4ae395ea2b8a6c5c0431b15044611781109b3f00946cf46078952181a37dc48d0df5358e2458d6299d302b46744ddf818a360261fc365187d363609b8d8c87870da41e14d2f878e34ba67ec0ad19f906160e8818485e30cc4178413d827a041264dc3e51935377609980ec8d63122c3584ddb847a312a6ecc3cf1ab5185e05486169baf078c0c64dd5868e0e345a446ff80be1bfc5fb87068a5b14b45ff4dd3892610ca692cd2518891fde2658d73192d1c460ae87108fdb1fb4115822f0fed373e1e48dce9ba3122c24a8493145d373e1eb83d5101d372e2338dca941b12ac2548a0c817b02f41024dcd913a372e23588e28abb0a0c1408892896b006c25a40e78aba039a088c3cd022134e62708d389b9309c467142f184de0c041784d6b88a62ca225ac0a91ad6011a175c0bb05d512ce25980a30969058e0ac816d02c615b42b9457780b6032c09285769b8f054468e814e9b8b12642194dc38932303a6e0c3c906ce0dd26dfc5ed081936f62898c03188936e60ac8b509ad335a42064d8f994616046c74bdb893e304a5d2cbe317b611fc5d24db783ea08c412d4db588360d826d9c3e1070936ae64b8d73098d367e0d180709b2f06045fc4d5d895608f46c44d5582ba188263bc1cf18ed14c62988c968b0f15b42c34d4b879236ca69cc4f71aba188a698c4d90c453396212848d086933461f08d38997713842894c9b894601e4196461d87c61872205c5cb0bda0f3c2054c498042012414385ad0a693046250850e97f705cc2ae80e8974309545cec5a90c9d17ae2f58c3c96b712840b3844696ab1be469845eb8baa17aa175c2eb00a92d460e486208b8b312412b41398272150a1acc15903ae05ba05ac35919761712015c02b016916be2d785b896530d241604b178142025c0aa4b1584e60be256cc0c9021a04022a5c041025a152a388c1cf02e51c3e09580e8816b02d402847098b9a1692381c4e309ed1bee14086c3884a10ca303c48b07d61b0c26b84d50c0e1202361c3eb0916358c36146f989260f3c23386ef850234f2371c3cf1aa9170611a849d00d60c362e385c106191b1624984a9084a352c24046c3878e0fac1dd46b1894e10a424046af894601e40df46ad851e0a7c00b4687806e020a332c26b03e2132232bc4750ae1194e5c08b8908fe2e42309c5fb0c251946339865501360264128809d013619c41218699097212a45e645718a3614020cfc19f0ce508a62b8804a833f365c33882290296067c1ce86530d5e195c033801100c60e8c06e86ad0ca20d9406880e1187e2c5458b83b90d61194e32a814b0136026403286530cca060412882431739194e32a839d1b2e1a1c07d806300c22b64035806507460e9c20c841d0d861bbc37186530302038459446c380ce018400a801119ca0c92343c65504861a1c0c087088d0f026c04c806504a22e7232cc3d701a2356a0cfc671033e027404d809900ca1adc12884b90d8a1c4a114c19f0cb2195436182290e161adc03080630d0e2d4433346878de20184031806b01f62b62114c7110e261c2c1e386b7092206041f0870b045a0184031822901f61a1c33346c3833e196435b87110ce21b0c37d46f588de1102363c4f108523042361c7130d7f0f3c26f86be8d6b1c3c1f587088cc30d4c26346598a36195404d809901220944101826a88fb090c5e4447b9ad2102a0cfc65508f611f4330819f0cb21b0c07d806500c62d540c086c6833f365c32a847b08fa198437a86b50df2067c6a88702833f136c04d806100ca018c1e680fb045a2d5456c8b2b033e14242ce8225042605d45a946f988f611f46cb86550cc21ad411684db00c2018c24486f9079a03ec284822915b22cac2ce8199044a2d6c1098cd116a51be623e86f5013a0054381839507420afa37ac47b0136026437a82510486027404d806509722ea237ac6f908f611f432a86610d6a08b41eb84e709b6369c33f46eb89b6326a362c24317511afe1218d928cc32d5c0a5806700ca19841f286eb0e061c3c0c082ef17411ace2e883748cc3052c37a86c509ce01840318121019e1982348c3d50cfd198627d870288fb11ec32a86910d6611f411684db16ae19841e38bfb0c4a17d4248866488fb195435986bf08fa0f3c1e386f288fb08b426d806700c211f42f9840d069a2ff431285f5091212746da86c187ca) (q (ReplayFast.packedGroup 6 0x3b94471845d11cd35ce6b984ca9dcb119423088de9dc7032c0724101819604026e4c4f508f10b5616a8dc89dc3006c024413f892e124c48a40f1827e03c276fc05d00b62b5a2bec15b032a15f276ec787143e03844b44c1f80ba071c0ca858485bf00c460f40bf817e0b7a76dc46d08850b1e1a18275058d3b66020804304313b5e26382f11bbd38761eb867e98e7138c6394e1789ba13e42698e168bcb08cc70e43f987f204042b385e49dab12a465d8e6513053b4e2548dff19c9199611b86110cc93a6e6a782371d353866199812f1c31091609782451c013b0e11785f48d57136c11783d90d55380605983330b0910d621285fd0c0a3b0c21a459b9c0212021dec59b07792fc619b833306762fc2768c495115d36962768da518953b3e25182008a8f00fc2a34ecd80ca01840dd866c9d97172c2d84ec989d636946494ec7973a3a9a762c3d10be935ce6b984f69b33366427b421584720852761cca502be05fc0de4e9b83e209aa746c4571d353a2e03c8e8c9bbf12347454ca5891a3292361c48d0d8534de24f8d369b3f02ac6cf432785ba377a192c3270a1a0c92760c2cd00420122719c4dd1c65145e2048d570a2d3afe1e585269d7b00ec06e402d805a0142712c3d51c4932760af84368ad3327427b4111879a0d9c06883770ad204426c2c1e11b093aee0e181c103f632aa75cc3eb18953ade030806706553ad611c82549d3f0a5422046e787920f54373474d84761d3274cc2a71d3d34e604a8d389c7f04c40844a679c7e3a645334a5f9b26297a5ccc29507092dae5e18bd30a222f5a571cae317322bb40d18b6a9d67024404c81549d5f019c7574eb181820552697c031009d33a61188ba0804f009c67445db8bb634ba757c273002d3ab606380e483cb07946554eab88fe061a1dbc5950bd20edc1124ea989b61aaa753c22b0476095a752c3cf1b253a8e1158c909d2308b464849519d222542750c23b126d3a7613880168b133a742c488529d2f3a5c5ee4e9f852a005a74ec23d048621a274dc1eb02ed30162708c049b7b13846de49519336090c4a84e9987de293a74bcbe10a222f1a6fac239045637d274ac0d904211e6e10e82108f23059c0e146c180f21b022bcc23b0af11e3e3c7879b07e61e42749c3ef07d6230208fc11f0a1d3a4611e823b128126c64d783f313613a3e1ef8d409d0b13847424e8d87ca345a723c4ff17a1351e1a98d469c270f2c7094d47892a351a348c4db0d212dd61b383c90a250eee279836905de0f2c1f98c3b1c8e0eea243c17f05da121a5b4cb6916ee11fc5ba42c384e20b0a745c425090130ee1f98c3a9d130d944604e8789ba381a61dc369187539fe1418e7e96ab0f245aa4e6f894e113a6ffc5f91bfd144e737861a871313ac1c485129d0b13ac27689789d07141c11e86331a493a0611e86431b1139fe14089e49cfb2ce427f8b4c9cf7117425381969cf30f1c4674e1f85220e122ecc4eb01c2376c1c4c5d90711066e254819a9c33072c0598584981b0f3c45a468b891a30320cdc465032f126c26e81970bea186c70c86110b3e13240ca8ca4832f065c30885f918b61a2c0cd8ca49b1f071c6c74c0d89ee303434545e7847a12a470f408f811e179c1fc4e31891a119c7184d918b6617fa6accd590a2d2fde1e38d9117ed37ae2758e7883430d546b44197884a13240cb81a11bd63292496c48b125939e66ac85129c5313ac27689728f1f0fac1f7878e9bef37dc652c425090530ae61586c296ab0a04714491f86ae2d5240cc819123d177e1b483e90bbe329273bc4dd1c3139d6384837a9ce704d41274c05980a3112735ce6b081138ee26f8e3a8bd717ac204459185da1642738c1f5110d394e2548e529cdf176c1de4c4784fa0d446238dc09cdb0fbc6fe4e6b8be6186261ec36907d230f2734c27d1a85399e2548d24853f0a7c2224e65895213b42894cbf8bea32fa712c27d186d28ee7128a3a86c70d8c6224d77824202dc03f4a3b94760f441e38a109477284c1e58a3a9a6335dc27b470389b6138c2148d310e05398e27685149b3b01840338091013a3672001c1d5042603cc05780029cc310a425384828cff136c33f4e5f87c60e12685c0631a15359e02f8d669cbb139c27289489cb7076c0c64e59895232ea72bc2ef0c0d248624589209cab122c24b89289267122c4994ba197421452729cd75192d394622c8e4f86920afa37ac49f0de90f0607c83c09c9b12a424084d30a2924ce24b8932947b0f3c1e38a3c9c970fbc6274e4987a60f4440945df8bbe175c61e4921892a125c4904e478bae177a496c497092624b203dc03300f539161e983c7104d29261f58a489c8708f46494e41806602e403d4e3f87e60fac52b4e3d9c7a299c1e6882c9c7b0f1c1e988289c7708c46b44e39878e1eda528c3f314a1275e4eb83d30ff936ee26d8dba945b28b440a83d1105928b61ec83d3145938de1ec87b89c6b0d8c64b4d7b891a35ec3614e33893617d2718c2810d861ace35985fe9c5f0a0c14089e29c5b0f241e78a649c5700f41574e2986ce350a713c2831a7938961e483d5079e2882711c0b700f537666ec85fe9c430fbc2894e1f974234926a1c4df1a85117e271845e943300d40414819891a206248fc91f09361264490491f925a127451748198922123c48f48119022286440683d11031) (ReplayFast.packedGroup 6 0x2afc00280ed159a0cf40ee8abb03a6331455e815d05ba0d841c982e9159e0c9c0bb82011d9e064c102857318f201443694205840224f455c8d4102ce11e20eec1dd1911074e0768acd067a0b7412e82e9159e00146628abd03a60e4c19382ff02ee057410181df040a2b0c188831b158e2b1419c847f04de0bcc2dc85bb0aea160467f871084bb0d7c1c9836109463472102c265158105de22580ed159a05dc12e8d4d040a2b241938c19067a08041c98d16840b05dc6f380ed159a05dc6668acf089609746a68ac715c62a2455e8287158a34040518204850f11fc1a6833900420b3436c8287085a11d20bbc44b01da2b340bb8cf904062b3c0518d01158a097423a8d4d0a922b241938393093e0caa2a4cae315120b34506425d81da366a0bbc0ed159a0b840fd844b000a05dc1a386f71596097458d4177814a005416040ed81da112c2a48abb03ba05da2a4c0ed013600142268549159d03b65d48acf01362b8c5448005199e2aec0eb8ea1198a029455e8c8703be017463b8ac30aea362c0768ab50256084c60d8cb49b172b8c54482cf158a375460d8d8b1595333e5d48acf03ba026c0028cce9d43026c00280a3199f333c25f8ac89753026c002854983c215221a0c1db175108a61a68d0b04510ba656680c306820ba2373c2710dcd0e4e1af83dd06c103b6002839301d9321e6858abf082a2b240028ac104c6321a746c109156d369e5618d651579366e1708acc9b1b130c5674ce3898a2afa65ac00102e13256109816c9883130456646f786922b3a379c2dd19c5076619a81d918e912de561812b18de2ad2028c1d31d5500160288005196a2b2405082cd05a22b145668d0108a61bca002ccb51592001419986f680a32a241718d9a800b32d4564841500a2310455d812315c604c409a8a89156e2b0c02d81d5000910560588c9480a3112c20a8a8905c602840498051058110562258123014212dc20a82c11a9a09c45638ac500be00842a344b79882363455d44158896310455d81230142027c1708acd082a12dc5674d9b812601526c6c1d51b1910560eb84149b1b04d45614d5585b63532685c0af192b2b8c5444c8988aa05da620ce8d0de71bcc5674c2585a202c4199854698370cec19a833915962b2456382db1cdd1bce09a8ac3026e1bca174c2e91961304e21888c497f7078c02e8abc975306a41014b51813602940ef84c1157d2c960588546963714445614ae381760b8c02a4ad7959e14444cac38d1595001e09580410426001c63a8c890aea002c0b94007800e00245fd494d80ba05745a8493d82b6073c0b7474f81d62ad23a6c05d03a231d2043c087011a0cc41998335158e2b2c5678067058e0d2c19f8abe84bb0974560404b8162012a382c05d1aa91bde09b8aca8da730c45634415889a000436942299592112c0e48001000a0cd41998acf067e2b2a000c001001208a219fc44b026e0d1c22b845315762b340e4809b082a0cfc0528ac901762a241688705158e1bdc737470580be0cc400246f7856a0d1c6c6441588a62b3422b8abb0392112c0f38abd00ba0574310841518362b241988e6f158d105609b8347056a100c20a84c515910e4e1c986f38a222b2a373c2d91ad51b864a6824313291b6636c8b25060a2b2236cc30906022b1a36bc0a91b351b4e0eb80048d9f08cc5d446cd8e9a1d3a35ac23b047a24f2354c23d1d411a46272869083430f440d0467986aa10320aac49f02a90dde1b380d106ed19ce5fe8c4117f11946033806100ca018c0358aef15ae0bbc07d86d282ab0f841508eb68137194404c809102aa053c1ef8d0b019e036404d867308ca1c1464a86f68ce702640488651029e05541ef8d0b01b21b3433c8d211b4e033c339809b09b61ad436c86d70d520d9c1168d2c8d9b019c030849f0836309235ac651013202440aa814f07be342c06780d90ce6348404d8da70456136c34fc5090b523a9a339c673013519e637386f307961b82339c6cd192a1b3a338c4a31825093e0798b1a81371a7c328824f01360264048814e813719c433c809b01320244336820f048e19cc11c820515c63b32336c099012205541ef8d0a849f026404d865108b6093c280809d01360264048806100ca142c28c84b9080208140df80910136081433c86730d6a19b25ddc49f1b3a0a6475b4ba987a635a2571c06100ca2b8a35ac23b00ca07d45d486b517753bee1c082ae9df3127c2214ef7891e0f642fa4e45865a0ca413b82ed0d8902e605c807c9b7f391441583cd14c91696245867e8a5308d41e985f484ab13ac070823d04aa14a42d246f98df20f3c6df4ef589523baa779c49309f135f6063812d01c90dbe2498d7c801f0dbc0074c5f98be10ca778c1c902dd3bbe0958eac9d8302c47604c2b891a30aa2b4c4e70ad13bb622c82b508f13bae2768243045e36a263ecd4f18fa3392698c429094e11846984e1b845608e45fc825502fe386a60bc22b182d10d60f884349cdf0e346144d859a7a379265dc4a102ce110a321c4a108850d2e1a58d848b0f118c7374161815e071c0ad801f032a07e42c381608b5f0fac65d428784de0bcc2d782868adb12a424145158ae615b40b04449893e1122267c0a90095133624584cd0c0a120472684cf0c85133632585c7099a1452774c33d05893b9e26f83d70be9014600980509dcb)))) (q (q (ReplayFast.packedGroup 6 0x28861ab835314411c1624c870486ef0f241bb4abd83aa325255dc4eb1c4119b610d866c8adb122c2b64ab987c2387a55bc0a91dc1133e00d84ce8807046c2014ab580b23b7a54cc48d1bed2a262458e4c8aef01042bb4a7b89d630ea525c3cf188d0c2e1e8830a93f709c41c249f393e60fbc4fd40398072005a4cac1251dc5253609d8d6483cf079c0c6435b87ba127c1ad8299064525261e882831b092416482840c927b0fbc28b491f8472310a482cd450be1237e1f7824318fd1f1607087c48fcf0fac28b47c781a203da114c4710ae104de09b82288f8b090c764432f892a0cba3a7c3cf123d1c4626f8d2c8a270f3407d85128e1f35d427b47099852335a382c3d51c4d0b7626f82dc8def03446cc46f3846a125c29346d98466149a369c7091d4d14b61eb80d10a5a356a366cddb173a1792360c48b1ca51a665d38b0503322ee234ac4a9095629ea28ac1590346009428a461389ba137c4f645bb82ce1e6a2dcc493095237fc36141c9895607222dbc03b1df5074e1e581d28b0309245d7457f887211d22bac23b19250e3e1ea8c7e81e30e3c0784449853211222b4c5690f8e08ac3e24569846208b43f3454b846a08bc48242b189be0ac205bc0b70a9622b22aec09519ed152e6ca80b704fa227205bc55d1b29020605b808085fb0bf41924549895232922a1c1d5164912de01c8035024106160ae857f030905de0c08176882b120c6d88222880702dc03ec03300f90efe0b383758a1a3a6422343598af225221a0c34108ba118c44e4341913e119c46f404f95322ecc1668bb0805f00bc027433f845e19fa197c355098d0c9e4698425119d0c4611c856885eb0a0c6e242a3854636ca14fc46f053d0bce24a8e6885bb0f5c16e42e987ae201216ec0d11a590a1e1f48bf6800b001457c8ae7032a2bc20abc35b02ad09d659e8b1d01e62a82132ca4b07de298a114cc2f08050816098815083bb128c1af41d385de358c1df41c98926117421184c70c2610ca0c5c1cf0e0905f6153801682ef122c73041718942111a0b6c27705da3a2a0a0c24301c2368a07ec181048608b411140ed84ee3272046c36505060f541ba408789be2dd2028c4a30d81012e199812f0b69011e0f68d8680171b3411e82430eb900160028b9b033a2dc2002c1a303322db2000c00101822afc00281c7157a073456781c902fa2aea002c001000a35c40438333132900160028ac104be338400040058002029c5718a89007e0a1c55a8ac30256001463a85750ab616d42998097008e2b140258abb042605c464a844b00161c3c1c38cc28097000404a8174808f00045718a89009635c2002c287156a2b0c5fd8abb042619ba000c001008e2b240288287156a04ac092812d15862adc565806302823632000c0471592023402880ed157607245718a891a1600140bb8abd00022b1401082cd0096151c299805f001231a4563816d068635940e9400182ee2af4032808d00a203b455d81c915c62a24685803f000a09c407e8c7500be2b1c1a18d65014a2b0c0f38acf0316112c56b8001059230a20c5c05f158e0d0c0768abb1a021a4c2268acc81fb05dc55e8065000a03f40c58d65014a0afc56181e715ad062e028804715920d246c64177808e2b24046805101da2aec0e48ae31512342c01f805d0e0a31d4225853700962b1413880fd1652363207ecae31512011c564853700960b5c562404b80420b340254047811a01440768abb03922b8c5448d0b007e001419e804705d2026c05281e7157a017407e8c750e0a14dc2258d1918322b1207ec047067a0014174809b014a07b41024047867a2b8c544805101da2aec685800502ee08146b28abd01fa112c60c8ac50042062c2dc85370aea011c1328c5683170b6c19e80fd08960b041368229158e2b3c0028177040a359455e847f011a331c17940fd84522b1c567833d000a0b6c0bb82051aca2af423f80ed157605740468051039231dc2b98c790b6e062c1af82ff05ea03f4746417784522b1c02f833d011a01440768abb0392342c00281dd0e0a05dc6d341dd80a203b455d81c91a1608a4563805f15c62a2401f808d0a9a16f4567833d05b6112c160826d03b905de046805101da2aec0e48d0b000a05dc0b8420595860cf400282048453355422582db01da014456782291586023455d81c91a1630a41c3800707222ad2114c275067a023402880ed1576342c0028d6516a22af456682dd0de63534225894d072239bc55a812d15950236197808d15960ccc6598ac8811b306c567808d00a2342c6ea838d158a08a456482db067e360a114cae31512023402880ed15760cc41668ac704520b1a143c0050a85099600280df0e9d08160978c8b159503b607681eb159e0144620845502f103b60768ac9000a0cf4052801501362b3422a82dd1a0d077620e84a706ba0bfc17940ed80a207c46448ce31599014655f80ed159a01440ee8aba83a72b0c0bbc2130e9d01460288ac9082a2afc0bb8005040a33140e9832f068e0d0c1a48ab915962b1c567805f06b2075c62e8286840b01445648415157e05dc0768acd000a2af402e81cf18ee15d462e8265040a0294197834715960a1e637854b1569081655e80670d2a08145634265957a017420a8ae3151200fc0f081df159e2b0c25b81d8840b114c567847f0d31074e1a08abe80a3) (ReplayFast.packedGroup 6 0x184c11283b713d2357c1d98e06876f139c27b86231802184c6af83b71a9e27fa1dbc4f70c4a172c6e083c9076e10bc75443c1933e2ea44d0413f8c4a17742e589ed13fa0f241b38d4b1b823aa44f080cf04ee0f0409f48f78c26256c6238e0691df23bc4af89a71402090c116891912ae23dc323495789da353c50748f793e20d9c50585070a0a172c2ee8d3d1a9609dc5cd80cf078123be64b86250c463004630895711de090c2ee85cb0a0e14144cf89a11a7a1c141b38d4b04ee267406783c111ee066c4d24957992e188c6008c610c4a23bc27389571132139c64b8623180231346a789ee989b184c64b862509ce08b42e585070a0a34f41b38d4b04ee17a40678425016e18942ee891707830f941e049579a9e2692477c5dd0b96141c2828955126e255c6268d3d045a0d9c6a583e504ee23bc06783c098c3268c4ad84e10486353c504498b9c2a27f2174c2e91316200262ec61313e2282c4d38a0110160ba42498da098af124c7544c4792aa0f244ab49e18c4e189430989e10bea311c4f48ebf13b531364aa84d512a5262e1eb83cd13d1250e35489430d52090c4c54c3b89ba36ba304c1810c112cc61e683d913bd1ffe1e587fe95ff025c050814e93c3125461d89e095a72b4c598819d16690c161828afd95fe0c0c1808afc95ff2f3c1848afe860b2c045ec830517a1171671f8120847308e42e28c42920f241c4c5823111ed312e66588a0988f0f241ea89de988308b433f4c3b893212344f14c3383021052359c23904ad135623285070506306426984d50d66374a615cd4309aa19fa613c4a31aa5306e1ea8283103a134c26a86b31b8930663828de4980709dc705840c878301e4745812105da0f02174c3c905d12fee07d83771a6a08925fbc4a300f2070221ac52b092610d42644bb188ca257a5d4c3c91c0d2e7627384f893d70d544f546a18e0a1a82483c22d0456241a5cdc9f11cfe282a5bac1f510792dc6626840c96db04c408a814e96bf035400b4b518182379a597c22f05b9161e214858696530bbc3584b1d893e302258dc3650bd12bce27682431ab12b761178ee6957b0f3c71d470f88c21c3a1dac4a118cd003e1da800e8e1f138c24584a70e1d291603c84a3038525262508e8e8d8f1244363481d893225223e8c34d1ae5198624584a7098d18a61e68ec28afb108c22e84328af708b411787d08aab00f40b54251814609420c4c189098d154624a86608a9f0c0c30b45459a92377a29dc1e3037514960318df0815702ac58080b315e502ae05580ad1765148629084651b9914866e588a2899b016402f8adc890712a4266448189ba137c522445f8946055a183c23d046618d213cc84f03ea22420cac4f70c4a316c38781950905093e27184a708be07ac639870f0c5615f429580b3098d07e618f8b2e83d7138c69841c787a238da0d7c24f1539039e095821301ce2af20d4c05b0c5102d600f80b483130c1c1808480830f2ff46018d24830b02dc5ea410f903a0f5c1ea881481c731bc13c8b1d167a010406380e303522ecc1088521032606bc0838ba316be01740e38125009a2a8413a801d015e043c0c28221171605d40f58be1030e14d42ac85450092039419c82c9070e30a45ec418798f2062423f8c3117b1043e057801d038e2a145e381e91716057464085330a6a14ec2bd8c610a4a328c0c380d303f208bc245810f0c6906a6071827918f60842071c211163a2c040118b3d018e09e40718193020e2d7c08681a9176602ac2a741a984f2038c0838b5f03262cf40d48c990aaa2e8c5c58cf5030a2f1a071cb1d1602008c59e80c704f215445d98c991716155467a8bc701c615646308b1b01a5155661982748aa32c745808023167a09e40f885511bae063461c8b8b012a027c5e3821316522d7c0868b510aaa054428e826a96a3031c66d8c6a965309e4082455196022c7413c8ba30aa22c6e086810716bd155664682748aa306640558b1d00462cf4063854f80da15042a980d3184609d2290c279006a388a13ccb7118de2c74550801d02162cf413a80c704f215440698b5f0a9e15542ab85650a7214845c58ca719022f1c6798bb28a4307a40f18bc7184e2e8a13ccb1d003a042c06380d30aaa14e42a985410a9e00fc1088063022e2c0402c80a9156e01b4037819316362ca45d98bd11afe326413c8ba30a422e2a2a8c21102162c740a5814301d62cf40638b6d16be018c08b8b010046034c2a785550aae14e45b88aa10aa22d445e38eef16520e1c72f83a896e3308c1084b6d84222db46118aa096db2c74063810b003a034c2a785550aae159429c8b51178e329c6138b8b03c62e8a5a8c261176632040f48b8a965300f474e455196022a840548b1d0046042c1648c6f15422c7459e8275018e154258dc0c70156008c069854f0aa6155c2a0806d03322e8c6eb8c391716038c5e34af9818a0d82497c3d50506376417a46338c66362224dc49b14621274497449b893612644914af1893220fa573cc371d960b4a1a2c3451629292e1f58a4a95c713742498ec295af13746154acf8b2a0892367c3570d9d0ef61de82248c8b00f421e8644959b016c1dc8337011d2b2e5e38baf09862f32564c48b142d2b1e249848b0f4107460ea81d117012b16232846b134608bc4034ac383c6064422c4ac18486324a55fc2431895)) (q (ReplayFast.packedGroup 6 0x14140d089bf0fea306c69e8c0313591c6e38d822f0eb91fb65ab8e988f631fb427b86230b1618943d8856909b635ec21282770c3a23f4485822d131e13644c8490b89b615cc58d890c91fb15a43f68d7b04ee187421284f70c46162c3d884db046208ac2b988fd09b30d9426c4901846208ac48148fb91f6244411a87fa91f708c411987ce8fdb13942738e5d045624ea3f4c7e918321fb23fac9b30456273a3f4c7e9131a08bc3fa47ef8fde266411787fa917308ac0c389388fdf08cc11587f08fd308cc11587ea8fa306844098c1910350cb625180770076070c19681f10fa11f7e10586ea801703cc00542a18542204a076c0ed0c390dce26d84251af60dcc26c47db96ae0a323e6ca4107a6206a3dec4a915311d1e3a383d707921f7a3a3c96b079a1f6a375cab905450db63f083cd12f505be2f4836d02dd148e7168522854723dc15180168ae7242c47d8925123e1d1a291ca3d148111861218c42889312a430886471d361322150c3cd07b22892103ce4912c20f6451541a1840e214415081a118a208b4230887885430a84103829f14a108664f987ab046a20e2103c46504320a8443084e70e760e8445c8c450c4617541cd820711890eee1dd87ef046a24021ddc22d045e1f3210cc4650fd1068610c846110c60a8410c83bb08c211240d083a10dea216442b83d5073628ca0d0c3bb05421184224821909b6217c43186f50342215a1ddc21908ca218210cc219077611943758e7911ad10ae2548aba86d7235c1e987ba84330a841d087bc82df162c0708c43043205640ea816f0ae6148c215836b09b11ef63de83bb08ca1bac45c8465079e235a3dec3bb0f7a1baa45dc78907ae1c8a0c3c4a9030d1ef623288b911c20f5c3dd84a9030e052c44546eb8776139c23285a511c10eee37582a10f7a0e5c14d86f508c211241dd861d038e28ca375c2a10f7a1bd41dd8a3b0542118422486ea8f7b118415084490776236427389310cfe0a6c1e9861d0f79112624588e50dea27c21ddc44905420e8415086eb11761bd41cd891911661ccc45e88a5077622d245dc46111760f24468438b852e0e12103c4e706ca03841c541b38366081a498c95f0cfd1126150845b14c2265c49881670891298637a8cbb1241144e1b483f30a25294e2448ced1ba1294604d8a149467136c293862717fe19fc273885a853f05a414f4a158566005a507c8411b6e220a505c3d50e3928061e68a1093ff27fc40d83d5102527fe1eb83d9142d27c62458ed093d708bc0a0497582ea11624abca4912ad23d64f588f4853b138c4ba426584ca0fac529428d8c3a0a74146801691db0f544a248eb96be08423d8c7b1046208ac47547b1926a08b447647538ea60f5c38b41c7838e22ac1e987b092c3392441547d98fb225841ec87da8fb30f5c1ea87d89317373c4c5497589ca139c4ba491384fa0ac2150c4f508b611ac1508cbb027d1856051817485430a84489846b09ea185409f49e182960eba30ac0d901363a6472f42a188b6244c23584f5027e0a8430a846b13e2278427389fd0cfd27c641e82350f5d2786235885493970a5447b491388b627c465d891308d62252489c9f108d62784489887f13fa272c41e885511260f546bc49cb8136116c31e8c14922711ac4f089fd13e2116c222844304ee127c4838c2b07aa272c48989e312a627a44ce49e193c2052c27a83b093c311ac4fe883d10aa1ebc27389e093fb122c24b891693ef08b40c08d4309ae349a4fac8db10f61efc21788d293e708bc11687a693e313d429049eb845608c448049e9830219ca4f0c2351c39276e15d80168c7b0a4c31e493188c224c24d3c49515912686118822b1071265e230899685430a8431e499f83022e9a498c48b092e24c24cbc48b092a28ca3dec4610f7922ee23088ba931722941ec87b28f2312843c8495f88c223641e788ba921f0c14449485188b632ea09dc13b10a123d6487822d132d23be24c8ec48ad315a4477822f046a23d24adc01302d5255e5288a6092330f241ea88a891ef036c00b48ef846615a2405cef71d7e205a402c4e1078e0fac1b142dd86ca0b72296c52d074222e23f4c8d70fd2233a3ffc3d1079e28523f4c3c709c20fac6de84bf06c51d7e1198ee68c2b2cc43ff88048a6327ac4ed443580ea0ab2197c4a9065d10be11782431d7203ec5678646878304d430a8150876f08b471943b393e60fac1f989f486ef038476442e981c20fcc6d2413f827e228a0a0c0fb079a34a209fc52110aa04fc43582e909ce050424984f709f218942ca82430a6237e464883b313fd0506290895b04861ddc0a08c9713ee188c1ca8c0114063ae44fe42e9827e0ba41bb886b0486119464b85311bf2188c60089ff1d720fcc502839513f10dde4d18243180a12a450442e9827e256c5d883c109c20f8c06c838504ee35ec4ae4225895210d209fc13f044a257c4d3880b048608bc62e42258a420ddc09f82e9076e139c21784f9192e090c3128595044a124c4c5442f9de6268a1bbc13f158a04fc1e08377048608bc60384a910110dde09f83c109ce13dc31285cb133e1fa44d083770ebd0f0649b822f0fad04fe290861311de04fc4f88a0b12be2804276849306ce0f2430d84d9084a283a09fc8ef027d0ede4ad8c4718ad04fe30988f709ce13dc09f83c10486139c27b86250b2a) (q (ReplayFast.packedGroup 6 0x146c10d84750a01075e1d188bd043615c4236863d1ba2238410d857108da0e8c31e82a913fe116c1ce80ef1c5e39f4717846d07460aa41ce841d08260bac7238bd3153e0ccc05881d7143a0d4c4fc41d7825a116c2258c370b9e17f4614845508a610cc5e78b8717ae109c02f81d70c4118f610d857108da238424983dd09be0e7428d8c1d0e3618f433989b912ee0504526467386ca18f41eb82dd1a860a043bc463d90122d54413462f86ba038a2ddc27d15cd0a9628382a5140220322d2c5a507b20f2c3e545a58f920f3448e45738f6e0f243d94569946e0f5c40f44af8f720f34466448f8f9a0f3c1eb882a877f090c6c4437380ca01846d6432d89223aa2152c48f10150a4e223828f85260a9400b417d973205f41c242419a421ab45ad4187877e34845ad8b9902f9055e31e8c151df103360668ef7079a1dfa066c7211d7e1c72021c29b16b5003e0078865001e1cfc0078043019a23ec7078186819b003c02180cd0342139c27b862f0b5217943df40cd8086068427384f70c4a172c00787fb0fde266406689cf07ae03441bd827716b63a1c4ec40cd8dba13d4066828f13b103360d084e709ee18943fd84db092618a44ea4043801e061c02189010342139c27b862f0b52213443d81f51d69010e0c381a109ce13dc31785a90c4a172c2ca800f09ea087402184a11a4200a40b385bb16b61fd470d80cf04ee0a4c4d989ad07aa0dea021c00f019a010c45e8157092623820abc4e7034213e41e488d28087003c0d084e709ee18942fc84f5043a2d5c0768dd10085033600781870342139c27b86250bf213d410e850500860904470800f117a01e4251822b0a0e141431685f30c4a068469e86ef04ee24440ab80cc848313d410e800f0342139c27b86250bf2141402188e10342003c27384f704821892021c1a100862382120c8bd0e0a22ba0c3c00f111d03b606c86ea808703b474a400f8086003c0d08187001e214a0c3c83703ea1b02021c4f50086061c2dd8b5b1a4209020c3c1a1030e010c00784af0fe23aa43d483cd10b9061e021800f0342136c3ea8c970916189449a86291295010e00784f5043a06840218c970c4a172c0c380291a4216ec5ad87f5019e09dc149832d0a060dec4d3432d96b609dc64b862510ae0cb41ea8df9047624e2196c5cb09b60dec45c85f4830f06840078c970c4a316c2fc84f5043a218424684251bd21b0c0af82770f363a5424380cf10b224bc42b4043801e13d410e81a10d7a325c0218625129e172c01485bb16b61fd44a380cf04ee0a4c476837a8087109424684f5043a325c6f4862502be17e462d879b1d2a1b0c067894704ee24bc339400f830e010c0d0800f09ce13dc31384db0f5a20ec37983cd110d003e021800f09ea0dcc27a832c86e716ec75e8b5a865b3484147c5bb13962d6a120c03b002e0a5406e4043830e010c12084e7110620ec4348887045a0f242d24241801e068427384f70c5614ac27a821d1a422d6c3fa8293051e37e42548243128615444c6416f948a2d445fb4043801e13d410e80298c3a2d5c14a87f4801f003c0c3888a801f00a40d084e709ee18942fc8ce502be1234120800f00860cb42d283c509ce13dc31785a90c4a262c0b783730ebe283a1b9c7ab13d21e9a021c0290342139c27b8625091a0904021416f89ea05bc3cd432d89ea15a43f4879b07ba05be19680dc80871eb44348add110500a60d0824100521cb438c84e709ee18bc2d486b30e5500a600781a1030e0e5427384f70c4a17e43618ce50052316c68f84250c46136c33a8885008605ba120c1871116068427384f70c4a17e4672815f09ea087474a84f70c4a17e4361827719ca057c212848d18b6188c387888310d2121c1b98782801f054c0d084e709ee18942fc84f5043a1ec40078ac704821ce4399890b062308ac39542419d2a057c672873a801f13d40d0800f043a3a5406c87db005e31bc23c8aa3168203cc58f400f8f6213d40d084e709ee189462d85f90c460874120892d062226842128ce50d86347c5ce815f00523acc475857306e609b41c3800f10dd090627382411bea21da120c4f70c4a316c2468241147619fc115886f183221b23d8c4f50342139c10e84f70c4a316c2fc888b111233940af8e9511061c3c43483cf04821e0e1db883a8623068447a831110ed014664d8eaf00a11d7674a85550c3906f665581bc8ae72ff4311858b0c4a1654273848d0f622e741b985731b2e21ba387c88318322202345c48b09521b046fc8e591c32131a339c4871289113e3e8882e8307270c60c89ac819b1d744e1400f97fa188c2c586250b2a139c26d8ea30ce6060c2f48ed9019a003a120c48d0481093e71280e10b0e1e0a120c68b084a35ec0af8277090d07ae1eb8a0a808713dc31586030852129c22880430a56198438780b303d6122c22786230b161a2c1278c1f0482310a257c23304561f4a227c429095e113a488c4f5027d08e6115823883d7122c0f547ed8fda18722bec4930af9133602d84cc8903136c240490d89263b5a2a1c01f0a85242e1e784f88b37122c2cd43f982520fe2003c1d5000d23f62498ed2877f34841df458789de161a3facc1511d51fc6249848b1309121e5fb84871d151c6e38d8235045a1fc238dc903045e1f3a38cc71b046608ac38c44d9884a13623aec22b0a0e) (ReplayFast.packedGroup 6 0x2c942a380a9160111f64a9899d08fa277c1f989dc8b83170439345cd80760aba2e0c849109a1e9c33a884085fb30bc17e83e68b7727d44324597853a13e219dc31f067626221d6c1a111d10c7e38d8ea8815f125c3a540818102094c05783ac83f30c1445741e9993207a413540b982e2128405c8d1c837b086475440b99d7600dc18f81f9017202540de4587812a027c0a84585843213e215cc459057212e22bfc0c10aef32bc0a8411191f224743e4891b02221d122afc1ed191d15162a28ce4891f00ec01e821087670f0413542a786ae123a062c0c51a1d020e0408045075e0f6c041855f07660a9a2b4cd2f0709157e0418479075e062c279c3db054f082c1c2418b852a0a9c0c54083875e10740298083076611262c2844905a20b2c54f444995460b345ea43b3858609ee13882bf1c9e028c4ba4083875e14741ed850f08ee11e458e8c11087210ec1088c2908a603bc0c780db026e020c57e8a1f0f0e248c13d8968869f296c1f98a6a84f70384569424f826e2a941668bd683d70a44151418b8caa005a09bcbe117b211fc5d14053990600bc1084045874601141d180531a2a157c0a840538746086c28d83c104d604dc0608151013e32ac61483b31749011628d821b008a0f041358c2f026e030457c8151013e157c1018c291692014c1bf81b7183a0c1450d815d86ae3a5a029cdb302b9011610d85fd0ae2014c28d83c104d630bc09b80c115f2054404f855f026604c41018cab18522d245d2878f008a03840c5837f036e307418283ef12c9062e6d980e307e628820aec0e306a60d5c50d4081875202041d6410590ce038446540b591620bbc46a4081843615c40c588970a3a086c0c5808108da22541b2845b0c2602d424581050fae2cbc49b41058a3a086c0c5808108da225422d8613016a122c27984490b76188205ac48b0ee61ddc27585e88103062c10d80ef080a12cc5068b4303d611d40298673163a2a940bc8b91031e051c20c841d082602045d381051aa62f845f18b0502ba073c5b0857f08760ccc058801b0aee2f5c5bb827b016907ae3b8895501c2279a0c5c21b0ae2086c28e860303d611b412784df08b6122c077818b09520d3c22485f91bc626dc2b489731dd6207a1a7c4ed1c5219d43ee418b80a6122c28e83650316302c35e80e10fb238c449f8b2f0fc1062e1b2848b083a104c0c78107008a03843a38e310b9d01162258a8f166a2cac59e8b3f008a0d3c094818b08aa2cca127c45b0a3a122c127871f0eaa1d8c276822f1dce1122127c365049e1d5c3a98e30849f0d9426f848b09e61b7445d87231dea1d9a0f5c51d0c06116c10d80ef096611d4339818f029a2c740f5824f10b6173411b826b0406028c67784a904862f841a989aa849f093c07085870fa61f0c254899e849f12a45a141eb89be122c0f585c1049e1c7c77a8762849f07ac12785968b83137c38b87510b821d0a127c243049d180e10d873301de104c459860301c22162301cb3f07e622d22e7c7e107760b722e6c8710432122c463867f1085161e32c85cf0c06161c43145bb8b961962127c24f0e29165e2dd8760849f08bc393818104462cd42cb85cd0c02093a33ac3d701a219d236ec4df091610941408c5e8d7b0aa405b8b388cff10a42538c328ceb0a046ec86fa80a7320c02982108c431f5c40188010c26201c27685e986ca10942f484488997028c642448f9cd6132a1c4c88f0cfe23a410d822909660e7c1d280ef074e188424787e30e4a208440d883301c20d941f784ab0711123e10d8229073e0e9c1d280ef0966188424784730ae118863cf8a5514ea18844c0448f917a137c24786dd0dd619d406887970eb21da427786bc8dbb124c56387f114b2292461f467590f619d436e46eb8f4a29744e3822f05b91b761eb822f0e2117061a9827d0b811af611788de84a309441b046b3860a278a33fc88f015e23a21dfc18708f10cee41a8a4709be19cc499871b1392050453741d7985e3822057c0af077e20240eb8a0507a61de410d851b073227e4077895d01c229f419d8c2f1c122cf41aa89e307c2309c48b823508f502be05785f1843615c22c2cbdf15420b3c5e8433b94a6061c33f42eb8f7e08bc43d40af8a360efc0eb86b314a636fc35981d7077e0e64057882b137e08bc36e40af877e1af40c9821b073203bc0eb835708b604dc61782eb081a38242f685f117ba2cf455085dd0a56010409684c709960cec05781cd0dfe161235ec6b304360efc1cc81d70e361b746178e090d791b76538882b137e295426e851314c91af61ab8a851c051ace1df839903ae11b42fe467f891233b4490418796b60e040c345fd985e0b121dfc8bd09be075c28d821b0a02123c2fe846d0ce60efc4d2895d101228344fe8eea8ce72d6c0b3863d9d7a08421dfc4df091e1c6c1df84970f9e1d2c481811112510efe30d8c011c06260453a83bf137d17f645081d70a36086c280845b11c2123c24984330c7a08bc41585fd104d18f64df89bd0bfb0fac3a7443389be171c2fe82810866135c6a1462181c212ac5a141d7874622f410d851b0a02075c10d839d0c420e8c4ff863d0ce6146c20c8c110a1e248438d843b0422033c388867586ce0d94526467394f228bc52c8a0908c616ee1a985ba8c7b10b4717847505520d045ea462187ba109c24f8d1c884f))))) (q (q (q (ReplayFast.packedGroup 6 0x7a44ad82c1029a0e7426580471dd901de0cf8003000a01cc0228c7b19320e74060820303c202946188077163a05a4062809193b611dc224890e80ef3bb4055401985520612002c00500060844039851d00323044339838316b5006603980030a3a0114108800518160e7423c8521072a3af40c2400580060844039851d008a0e740cf801904d608dc61c8c53029a02941ca8005163a111c22282f70912116c265835f00e601141ca839d00ee08644c58ea90169001623c8521000a078a00cc261000608447208e5b193233040398045073a030410181e1072a0374009801905823bb422c8b1d08b60314216800300e601146378c31033e02941ca8077121e194c09b8b6915fa04440488b9f059a2a5a048c1cf02c62cec0ce847f160901de192892100060114039839d13fe0cea039c00300e6146c03b8045073219cc0dc4077800601cc32b80b900e6000c0de84a30122059403b8eba812301140de84a30ae211b41cc89db002a0abc04841bd8a3606e62bf83b2812301846ce8067012202741c9832482af15ec2a587f2828f20c453589c513d6261a066ccc115f101ce1d880b9000601141f080cd028e11dc6a681bd00e602946d94073808a051c6a6815700e630bc160407387c20a444ad82b70372345c039825c837b0f840668211014a075c0dcc323064a128c629414785760a8a066c19f0946367205cc003008a02e41cc8571028e0334022851b0ae20e641ae846d05760aa41e0826b18f615fc0da82fd1aa5051e02280030ae20e6410880dd002630bc160846d008a000c1cc8211019e18f42b8881101ce02dc44e889510d61ebc249822f0561039e1ae80b703ca391a066c47508760f9c6a940ab998202aa05cc3b1185e0d7400180b9042203340b3813f03ca038a066c0030422067c06684770156305474f850d173103360018211008a0d7406682bb014a30542e740cd8422011423c816913b502e65b7820d06ba000c02288f7057611dc13884450b9d02962478e9c800702940a581eb04c6000a03ac61d0761000e052814b0006029410d87ed0761000e05286550436011405c80cd055203641ca835d01ce097c1338c6f0a1e000c0dc85c4800704fc154839501b2000c29d80751d39039e05280b9055212941338c668173029410d861d02960ec2052c26304120292055c95b0581029605580e7163a039c055821b008a02941ca8445017224840c78687037a0eb40d0810f016b086405a886710fa090c24140a581ce02ac32a821b008a11dc05c818f04be05340a3845308aa0af405241e38e4e211442087a704322fec41c40e781561474202821b008a0e1c12984790a42039c6048c0b072a04fc0c7825f082631bc20e8107186207e40f181ef064200142e041f9965a2a6c5498aaf15562ac45488ab30166072c0fc41e3859a2dfc5e081611759039e10d84790a4202ac022838704a60e54154820b04be31bc07381e3016e07ba0fcc0411599039e15480b7155a2df45a68b9516462fa40ac80f301cd07be5568b7d177e05845d540a583de0292055c0ab03d7195410d87df076102ae32a821b04160ec40be813f04be30bc6378cd30156000e23c852103ca2ac45f68bc1164e2d3c0018b9682fb0dd40be41e586ae0d4c45541bd800a213c2d281bc836f07f439f40ed96ae03b2022c045029601140db851b04360ea41f180d90c3a3a5428781490c6217120dbc9e10089062e1f7889a820b0cf41b040df93ca0d5450340cd87c60f9415440ab8b0e05d2041c1050e8102063b783550ee901160408045010602ac06680130586394430a8b48819b195474e40ab8436062c23c4083808a086c04084f3075d014e12182e8808b014c022404f86ae0d4c3c0404583d6084404081e5033e013c4e5804507b6347406d801705221292027c045010207ac20e81e50422314c1ed831f010201140f5851d036e084420e81e518a609ac1d184791a6e132c17d890f03d6011428e81b704d6020420981e5074611dc23c8d370422344c26582fb0abe112c22d8c53031e2ad411b841d052a0f6c68e84890156013c04184db09c208640fc81fb09ee13e46d18b690ca62e943128627019a037c5f88db8836f079402281eb0102107410883db036e0a8418fc44506550a860f2804503d6053410181e101460204209821104c206dc20e83a3031e11e469b82fb05421acc23e8afd026d0a860f2804503d602041d184791a6e116c0f883db1a3a122404187f706a6394c150831e852b011428e81e883d702040f28045071200f41ed819f002e07ac68e829509490e26040804507b60df2195cd1d094a30a419242b98f320fcc3ce41fb860a215a0f2c08103ca08440fd82b90a3a0f6c60884750be204fc1c0841d08910ae60c38427075d07ee04081e50422011428e8c0b07460efc56181fb0377100c0dd41fb83f6326415c8e50808b0ebc27a808104a601141c441fd8e721cc472b873683cb30a40fe816502ce0cac0f284a304e20ab20f2c0811aa20792195c081065614341be45cf889204fa1bec20d07090cae0408d5103fa07961d7851b04d6161c617813516ca07940df41fd810206d40fe85711aa20eba0fec1b502ce020423c81fd06fa354a0fecc7b010206d40fe816708f20e8c19583251b920fec130830508fa020e129808307110cae1ae836107c20cac04e81ea8a8f) (ReplayFast.packedGroup 6 0x211407e887282832164420886f01fa22f2087c73f0e4e1cf40bb872a808b033427a8045001e000c37a81ee819b067c007408d89c2325c27c862503fa38cc5784045808a003c0fd8083872e000a022c14d028e020c0ab84810936043c31b85d10282055c240849b021e18dc2e885090a5e3a1410c819d0486085c0668edd011a01120a0c7f3136a26ec32c876a8107051c0a6808300060e8424d81570282020626e8080828328b431b85f302821fcc4dd8e4b1381020e0a68951049203bc10e8082846f090c6d44147829a08dc0a341fd90921274456414d8482053412081fd001d0906007823780061ab4170844484331e3451c846112dd05364c58819043236ea0a3c249043a080413c8951175d05060eb8141106220a43f28823102a13741218e1282833a140a384dd0c36162c0a089790a2625f20a0c2430282053410b4147828e261c535834f09a2090c07d83bc83fb000c10c88191b760e840e3408381062cda0fdc92109c206844c5858483d7208c4dd842f12f102be24580ae80ff07ac2e2803500fd07be24f81ef088501ae3e088b100d6213a0fcc3550e6107be6fd847683d712dc6bb41e98742000a0f0ca3b124207840d081e91096218c1168b9c83d307a44208845109a0d9c38141e989c631020f0c1a110f621e4436887510e610a40f041698342136c0f481ef03d6215c452883f115e05a411686c683df212c116859683d70a7426d81eb02d207e411681ee83f31c0c42641ef8342165a0f5c8bd108222d4459842905de0da430441e990f621e44368b2910e507964378875103a21b20f1c24108ee32ea0f0c4a705de0d542cd41d783ae20a41e5881483af0f641e68a26839f068427b862309b6135426c89ac837b26bc26a89aa837311bc65d41b7853e28520d9c84d11b614a43df419d92f21f9432c875a830b296432c87a0830706840c189b282d30d9c7444081810229ac4e280fb1061058e2b983cd07ae22d20aec4670865050e0a187fd045e266a075c49301d5053652780e10f39038e1a980e2829308ac5b84143846608ac3f9408194e629ac52d87a30bbe261a027c04f010104fe26d84f909ee27fc6e786250c4e0a9209bc6610b221ac207cc42308a103ae24b892a81cf1ad437040df9dce168a06ac22b0bea14242d1859d1c3503363d189871886296a062c0790516117a05ccaab17d20b345f640b5895228d2055c49709261d22052c2cf05a22f9a03fc5c500fe024c084409196162fb41848be880ef0d641218579132101d635b81810da901164dd8a5f124d00665f980de802b124c7404013892a124c518401183ea0952002c69517c5000e57a8005029600140018013002200a40b384a104220ec408e8d528023000c0228011000a004c28d867106ba0e64154801500ea00642b8407580ce018418286de80330aa40734015800a01140088013000615c403982bb08e900460028019002200545ab82af00e90066001800500260064039c8eb02ca005a00cc00507620f8c06c89fa802700640cf800500061fd400980a50a3615c42368bdb06ba050c0a480eb00fe01cc108843d1a9a06dc48781e504e901ce0cf8005000600643fa8013014a146c5ed8077029201fc1358c39046e01141ae857108da00a408e8d530872132c25d80ab016a0e3417b8a3b00e6079409b407380e60fac04840b5941a1a6441e40ab86ba0bdc05a4077800a0064052851b17b60d74001857108b6067c3fa8013005207c466080ab042210f40d9814301d6098449082fb016a02e403b40ab8032029466080050006396c28d8bdb06ba01142b8846d02f20834210814301d631c4130811509622ad421c838d05ee2cb40558a0d0d662e943298b69026e2f345528bf10a8502ae1ae815d015502e651d8305054e0fac45440ab815612a412740b5860a22aa055c305145502960028003003200a41d8409197ba35641a884ed09d2259a039c305144900660018091003215c41d84019812201cc0cf80050006011422d847908ea146c1358143029203ac11b82510996276c00980d5091e23ac0af8035125a006430980b5014a280c50489ed13463a9448a40a582be02ac05240b585f2243a055c03502be0f9419284b705da03e40b1891713de0f3c0b440a5940a25642768c7c8033006405a835704ea1be447e878a8033235c4968019064a0bb40528281017102960b18a408033006421b8d91015501de182814c80e701dc0488003008a08340b5895b019a155401a8c31064a2064039813f0ae20e341c88d6b04c20312039c091019a08342aa816b006a0c940af81f1000601141d885710722116c05280ab0b6216cc2fc8619086e378403940c5818a2daa0b4c9a512ba08b466e8e9082c712a42a240c5818a05341418a030eee0d5413a414d933a254c3b78243022306bc59b40c58a6209d43b840b9886e17fc2d982d306ae1b1446d40b586ae09d43d087490f121d5c35f87668157079416940a5814a02ac3ff8357120902ae51f827d1451029600c827f05020d5c13a877a81230014001875c80ef000c002821101aa067c74a8045076215c44ed847480e70c941828a28803309fc1408a12800b01cc28e8003008a0e7400280771816059c23c8521072a006203bc00500e614740018045073a067c03b826b029a02942658c3101562c740b48a1906be0242055c51d0996)) (q (ReplayFast.packedGroup 6 0x2e2c2618b90853f02ec54a41e783ce2e0214eca9517160b346808b8682db109403c8e45069a05b214ac4f1047a12ac5d042238952140c2838223082a1674269864f1a9d033628184a9019a3962114c21b0452000a148c4250a06141c20a416f8942059c2238299000605ba146ca81182d09fe1e387e684f70e7c001427587de384455d426b80ba33c2131c0c907720fe212fcec70ae909760b3804484ab090c20a425189160684729424f802214020e1c003043907060ac85151de102f628681c10386076c05e424b891a137456b8e770b8e09dc0af8605090d09060dc8002844b137c1c741bd86ca06f2103c3ef079e37aa0e7c29b0c3906ee6148ee905860c8a0dac4531b05035e001887e81730cc4180861e8023000c10e81cf0022082423682068023082c001821d043219b4008861d04e2005c01b80d6814b06d41004011839e089413d801100062bd411283a90492162420e80b9014a2aa41658aa680230864001821d09fa09240dd8671120e1cbc42a887f112e004441e41bb8006250c07781ba844b000c673421f8006054a10cc1cf0006087427f800315fe157410bc4b912e9081e13d844483fb028c65e41bb8e5e215444b80b701c22d12090c1bb0241073e0e7847500060d0412482c51b063ba40518c9f0b122fbc5de84c317d907ee43f8633113d07be38a83d70e65079642f80e11185073e16181ce83c3000c1d18152839f000c10e84ff04121112002c4b307f6299c002407580ea1c4a0e5c46d0a0106fe39381f50e5906f61ea82f2837704c475841b78dea0b1c1ad413789ee18ac295813683670b0c220419f8812355c6fe419d9d5e0ca20cdc7c1045e21f20c2c4dd11dd05de0bb88b7079223320bbc3c7181905b62dc816d0b35059627484eb118d058639882830e650576249815c82b713bc25583ef197d051e38a83cd0e6d01860328061037d03f6028800e811b32a42674051834202cc0a58051011a057c05980fd07c603641c2827709c20dba07ec051011a057c64b86250bf233940bb4051816603f464b862d0be618942fc814b000605043388269148a057c0b28ce500a20d34291840d11b505061f280d9071503f6059814b0166000c3ed842d125a325c312859505fe000c16482530282189407e8147076e066c43d4147879e0f240ce88da81fb188c600862b0a56213433586690d1502ce00781a1028e325c31580b3094608940a380b319b216ea059cc970c463004312814705fe1374216892d01fa000c1648161030a056c25480b30c5216bc47f40b38c16325c315852b0952131c19984e10c4630046a7812f1ca6072c059862518b6347c6bd84dd033a24341e985bd1d861a8c2a6415b992e18942fc818519ca10940b0800301fa10b44968623180218ac2958c5b09c213740cf862907ea12a43058e530ada131c1fb80b30d46056c6c7419f828e1014164842d125a0bfc0cec4e11af6325c315852b0c4a316c254860b1ca6131c48680b3066616ac3204185909a058664b86250bf20614212816119c9061664b8625085a24b426e81b301fa10b449680030742325c31282351dce22f20b0c4e10952058207ecc970c4a16543d581850f7e03f43d441858f9e092c3e14169895e0f4c71c414788ca06140af819f0a0a10b40ce814709ba138464b8c0f0c4a10940b4419f885a06140af8147036e067c70b41b7885a37420cfc18502be37b4103419d834206140af8499028e138464b8dc30c5a10942f982070f7e1aac33c89be828f11940078003074206740c2815f1ba2138460784d7084a285c40981470f09067600781a1033a139c0018499030a057c6e184f7084a18942fc84370506067c70b83a1103608bc4d9419f874227fa0cec003030a057c24c84e1192e370c31284250bf210dc1d0828312d906561ca815283130a0c1bc4185811a003a0c1c4df13ed05862488194829b137462f414787ae1bda09fc4eb127902360d08003028e011404687db029604fc64b86250bf21b0c2128dd10c463004315852b18b6138451d8ea90a92353c0a6821f10d904fe0a3808d0296000c3ed8176811b01140a38dd1192e189462d85f90c560234129813f02c2060c36182251ca6152413b850d03e205fc0dd8384830701146e8813f040e0bac75441619ba2325c31685630c463004315852b0c4a316c2fc84e110223aa40c184250d8633946a78e530a9205340b0821f13521fac3e38760830720442708183067e113a0bbc8db115e306c45e413f80060e840228dd1192e188c600862518b6000c270813f073605dc6a7860b0a92087c4d881cf037905de4ff844f15c6060a0a6c4a90311051e0d08045115a053464b8623180218ac295804510ee05dc197814682ef25fc1258a70828f29c44c289c3028e29a20a6c0030742052c0468045192e18942e58003029a188c600862b0a56064c129868d0d1e1a2a0a6ca43105e0e6c0c2408d8342000c046819f051a0532046c177036e28ec02284e1011a067411681e4836f05dc51d8045109202341168876833b20fc350884082ef052c0cf814c82e3125c24a890882d3081c4098ec31359035e1f180d70b89051e1218eb8819b101c2634045808a190c0b8800f05ca000a022c0cd008a003c0db8002808b13d40f780450fda068464b86250b2a0504490800f0006051c1e48169073607820a3c85d11a6) (q (ReplayFast.packedGroup 6 0x15a033cc21004f2e2c5c380270a82154c019800d1632008c069800d1632018e06380c900c5015e16b8c288083003458c8033070e0e446be8b3280730b5c1c3800d163200cc01c8e6f07222e34599812d1d5a30b429c8ab7054d00e602082c900e22e3403380570071019e17b82c918520e1c1a1830f06262e2c57480ad0666013c02ac3911665013e02c800d163200cc03880c7025a318c0e2852480732a541648c29070e003458c801d00662d4c17b82ff061e0c4c5c5839115d202b4599810d007201ba020c2c91cdd00ee1dc8ad880430bfc18182ab006e2ba200dcec118ca02e2006c02100aa003400d8040805b00cc397401b803601c46368a95005a0ccc1988b8d1cde2e2200dc04f00e231b454a803b15d2006c054803305920b6c17082d700922e2c5c78b870a6e029c25f8b8319f22e42027c03b15d201c46368a950066064c0278b8b00ce0b2416b86d706122e1a033c0671712013c5c58071001a00846368a95185239bc1ca8b8d066600b475e8b8680cf013c5c58071004231b454a8331005a01560498b86809f01c4006833d05b6077420d403b80e20034010807b00fa128c01d841b171500ee0068071004201f41ee807b069a00ec1d0839507021c2201dc00d00e2008403e83dd00f631b454a803b170e00b41998b8d0822307201dc0211d7900b6010800d080a00cc0168ec118ca187a010c02102362ba2010c055009e2e1c01d810b001a04540a2814b16a6068c20e80cb024a2a54054803f00b200cc5c58021171e03742ab806701ca0cc41c38b8905b230a206ecb8b152a006c05480330a7a14cc6b7806f156e2e2417f82c904e635846144067824a00cc2ab85650b6a31ac6b681c5047e091c5c24021803600cc168802105fe0c0c5c4834500c9015602782b1170d013e006807118da042c0198a9519fa0102010cab7015233ea006c02105b6003201ccd1b132900b603882ff061201f457440219716003402a802119422a52010c03300e200fc0588ec10a66155c2b2802119aa05445c68123026604c409a833316662d4c5c28995019631ac0d4823f0eca0fa408140218066042c08d8038801b0034019807100422e1c0168a9507520e1c0278b8b1d8214cc2ab8391166626545a981150409013e0388104807333f45744021801a3af4006803b04e20aac31c83e51776003401d863904e21fd2006c0c117160dc40388381170e003402782ff01ba04a401980211d8214d42d68285051209b413782e117122e3c033843100722d9a006c0c11716003417f8126801b03045c58381170e04a41b8803300e21dd40168a9500423b0429985350aae16b4142800d04de2e246148e6f070e0e445c683f101ca2cca094c071059a03766368a94809f03045c580dd009d049e1c08b870612100c57440dd874a0b241c08b8706e200cc17182e1152a2e3c0108ec10a6a16b406e830105450376019878708ca0a22027c0c1171600cc027404b80660fec02540c185b6023619e8e0880971e3c5c6403380662e2c20e8071020a00cc16d8b8a808310745c5403380820134020834d152a012c0468b190806046c62984a30066026418a850f083e087a019c041011a2c64019811b00e2030409980dd07420542060c041011a2c642018c530946046c54a804b170e00841a68071166633541708b8d171e04b404c83151b8e04c409a8b53170a016c06080c3898a2e0a060c1ab01770744612409998a600cc08d840319ae0dfc06e408d841a2a52032c4bf1721012e020804b041a2c62025c11b012501060258b8718de2ccc020809900ca2a540798b1900763a72032c04b170e01c416f404180962e1c0328c6f1666010457480ad00e2308454a80f3163233d45c280bb029e3ac45b6810b023a104c20f8b530a1e2e34065808c8177012c5c38c6f1666308454a80f316320e0401d80bb0296037205dc06504d231bc599807100962e1c6108a9501e62c6467a8b8500822ba40568151021604542588b53019637545c6808d86662f145c081db035a0632032c04b170e2e0c26184c517221b9c5c7406396a604e4599405585ae2e1a025c07100960b2416680551529012e574830904ee0d3404a80bb009633d4031404b952a012c0c9808d1a21012e67a8b85012e2a5401f80ad00b201c4025810b004e14f410181c50b6a04ac0d1404b99ea2e1404b8a95007e0c24056805900e201942e18203038a16d40258127171a04f45a940658c3e10142bb4063970a018c032806716a62e0419282210d9502ee04a8a9517062ba414f80a78612150430b84c3032606640f38b90812b0b8c04a4097866a0ccc5c8834b17190256038805481270e0475e4071812e024c04a8b6501822ba45c182af025215040498095012e2d9457480bb152a006c0618b8b014e34442a78071170e2e2417f8b14825304a458c8093012a025c5b28ae901762a5414e8537156e083607981a398de2cca094c2a5171a344c5a98129041a024c04a809716ca2ba402c80bb152a006c0608b8301862e2c1528b8d06660a740538b67099e151c0d18535039a14fc5c8854f00e20a845c442b185ce320a157c193033206345c042a798422a52152c09701263152151c2f717110a8617f8309068a2e1a14fc537099d0a760618b8b053a2e3c168829e853b030c04b82a108a602ec14e42a1854203045c142a18186) (ReplayFast.packedGroup 6 0x1f604a807d006e1cca03ec0390e7601f4049874106221cb4114845d0e7901f603e809b8e82024e01c80fd0e7501f604983710a0a00e439d827b0a3608a439a873d02ca0d94211872b045a08bc3938715029a19c40b0403980fa00e404ac00301270c44396407d8072024c03e874104ba1c9c11a82310e2a052c396407d874e024a01cc09b00721cd404a8741012601f439884950d220e84399407d80721cd404a874109ca024c04d849f07ba1bd414c873d034201f204dc0950e82097400181bf04a21cfa04ac0950e62127c04983dd074e00e404d846d0375026e04983a70a32026c02581ca8137127c0d94095812600e439a80950e6606f404bc3a7009102561d180928073024c1ca809b0e6600e439883d5012a1d0426f825d012e06fc02481a11a8d026e00180978736024a01cc73f012a1d040d0809300723aa412881ef02de052c0df403980721d0204ac39d01271ce404a809b08e601241ab846d0e7a025c22d81770e7e198430c85f30126102204dc73f013602b40b78727014e127c04b873309be05dc04a872b045a171c302810f1c0a09dc05740ad815a122c39f40ad8e2a025c39984df02ee025439c80ad0e5a1b3c119804908f60e7c39a40ad8be2025204dc73903f2025c0bb80ad01361cd2057c4a9030502b639880970e6602541cf80490e72292c39b40a7892a125c398816f0e4d025e04a809707321cd204bc739012e1c541e98095074a012439c8357013700fc39f4097812a00a61d28028812b1d0439c809503f2201439b40958e821ce404b80490dea025439e409788d60d5c011873e812b37cc049c3eb0e6d01f609b873e80f7127c149407187aa0622033c23100cd01be092810080cf125c0d34057874e000a00ec22d0039013e280804b874e0e74008404980ae0124008839d00ae0124008839910aa13b4001887f0d52013a024c00310fe1aa4025806700ae1cbc0178049112a03641cc8249035e377459b404990aa13b4001887f0d520dc4024804f913605dc6ac83eb1131012602b804b02be012444e800310fe1aa442a84ed0a32140422d8c7d1141012e02588930092227442a800310fe228473384a90c8e316c6258dde8097012c41e804900ce2154276800310fe1aa444e8bf702fe1ef4450404b90aa000c43f823103ea179c4504049800621fc02b8855009e227c025883d0092019611882948097015c033804b10aa00a444a800310fe01940b784a111260f5424a80d510d50196033805709ba137c44e889500530194014406790aa015c037889500ce0e6444b40678f5e019c001887f03161b32037c00310fe1ebc033889b07a6137c183800310fe08f43d7823300ae07ec249804f1139019e397805700ce0e8c44a40678f5e000c43f8057073a225c32c85d30b523a9c43540658732004202bc8a300ab000c007404f88da012c76d864313fa127c41e8893009e0e741cc889b112a0d5455e80d6809f11b40258edb0a16093a025c85509da012c001816710fe012441e823d19d1012e25488a0804f090c013404996ea21fa019c2350065011e2368cba808b0d7407140418afa17e430885f71802124c2558d89039237f46ae8245099100fe25482748077191c2154037806e0e943a04039808a059c057403787421ce42708037034213dc3118c01007200ec2158e6d0f0a1bd43d2403b85360e5c3be879707c2127c37a81370f2900e607e84e1034213dc3118c01072e1e4c21587a0806f0d541e88397034238d401183ef0f2d00ce1ec849d0a4d00b625483e5094605b2013c1810446364a011c48b095236aa010c1810521007621484ad0922060412a401b895612a4472400d80420b240068b19012a2a5400e8c311712017c019807105b60b8416b8b8b171e2e1c0588ec100360c0404d826f189214cc21885ab16ce0bc426284bf17062e446bf83fd0692011c5c68b8507da02ea010c095152a01c40108b87005a0b345c5833d196100861388021070e0afc7278347171a2e4428884cb170900860068b19012a2a5401f8c311712017c0198071004e1b9c5c8833900722e2c05880211baa0e445c68b330082031c09685590ab6359c0ec826b0a7e07140e68b8517022e0c13081ff032606ac2a78ae88043012c01386e704e230c40198021057e028c3cb8cab0ca5008601c800d163200845748023021604340838b52804300341ca802107ba10146188b89004e1b9c5c88339163200dc19086390076042c08f8117082e2d4c1318b8c8077388c20f8c108043008401c8b8b004e1b9c5c88049112e0d4c01d4049872a0e7415e86450552011434a403b80661df2010c0391716009c3738b9104e230c45c482bf072a0e7401086450552011405a403980e20cf41af8071067a0c6c6da4027812a2a546188b89001a2c64038802717160cf416a80571666012457480a900722e3419b812d0082013c2ac8b530ace00ea024c31d1b01009e5c78095152a0b4444b80550066025454a8b8f05a2003458c801d0162012429985570a6e0d3404d80711d5a26540968b53171a0d1c013852480c7112c259405787220b5201cc347081e3422013c09f17162a54058803f00e2009c5c2812b0072025c662874d170100e65c780c31715009e5c78b8b03da0192011c00d1632018c5c580ad001a2c64011803300ce2a540138b890c7635ba013c0270072)))) (q (q (ReplayFast.packedGroup 6 0x221c42e801511a100de03c88d503c2000c02480090f6e233c44388b502c62174010828101a239d42f2402f9d262332015c003005600bc64180bd0ad100260048d21006e3a645ad40378012059c690807b0012022404280490006214404588b509be01d42fa86470012023c02380371446258c6ae89cc806f137c1a9827d006e0c340f880690f21023e03c88d4810b01e4042839f11a9021604580851169022e24584951449021600481b9011201e403a84df0bea191c65d84731052239c5278dfd05ba0ae2004c07911aa021403a83a5073e002437a81b71caa05dc04584df1169022e46085f50c8e022c531842b14d9022e0ad88cc8013021400484730be1002604283a5073e01d400481710ff2220c4e882dd0ed900260218085074a01d4004891d101e284424b80df04b50026021808500ea12541d288b519920022044cdcf14220f6440b408580ea01fe001885d110e010c2f388d280f301fc03c8075108a125c6dd407f82d2058c1d0805480f3097405988ce80eb1edc117887280d70684116832c80bb12ac27485271b5200ec53f8cbf0c02184409780f90992075402e40678fc2024c1b686f280bf14641ce801103950006000808e80bb0004700405b87d60fcc4b8405991520a0c45a40439ce22112020c021006b218c463837711b1005e00b8bb9098a2f8200bc4bf09822eca002c043039e00140aa86b70cce1c2c37880750ca10016002817d0412073c021829b07420e5c1fd8a671b6628640358b02800b0e5c06d801707420acc105800480170004020400989be33aa000c0010012311427080008013189462d805f00ba121434b4001816219dc00082330d3a016c02c800b1a46044c34483d70011002e2b585a70cde17940004009874619f2000c00100be017400485e10c0a121433140098d3a000432f805b00be32dc1e1865b07321972003c4dd1bdd000634e80b10002001c02d805d00121a9c3528d3b0b2a168c75340098012017c02c805d00161b2403385831802167c54486d08017002402d805d045a089c2ca85a30b32181402f805d04ae121436d4009801208f465640098d7608ec35c400780fe00d400584cd00b2017c02e8aef000e2c1c670894c800f017c0058059006a001c03c8b12800f01fc01a800b099a017c02c813b160e00241c3805f00b2133409c8ad500ba2bbc25e80850116017c02c844b08ae001c5754009806a016402f800b099a04ec583807f02722b5461a8b0f16922c34044800912ae1284702408980b2017c02e84bd15dd002602c805f00ba2bbc00480890896115c2298aeb1622084c218817315ca31a46bf853315ee34646118a8c80f330d403c407f806a002c26680a10211002e01a800b156a01fc17b8c9f0d5d01fe04f810880170644706824d001630d401a805b00b22b7c570851115b501e62888b0e806b01e402d805f00ba00d4380870d016a12141f9807f0c1900d602f803500b6017c02c830b015e16fc2ed8706816b016c374870d03a61c0203fc5e30dfa32dc1cc88b6806b1bb430386e48003016c02f805d0a320f7c0008e8f00fe337c0d8803516b204641d3839d0022084203fc5190ce2252402f8059006a0e9c1d182a9016e2c3201ac5190ce20bda005ce0d0211000628c80b1016a0e9c03f8bdb0492016402e839d15ea00446ee821102d6063c01a8a8b15a22bb4005800080ff02d41ef839d002201fc10840b581b2033c7478489074e02d4024866b0cf619f433b823107aa244a05ac3a71d1e016c02f839d0022045405a831716b902d661484cc816302c402b869c81631a74001827b04520e9434986890cfa029c34140af80be016402e830b1a661212056cbf90c1e0852053c4ab040d02562558094806303641cb800318de02b400783e307320e544a880a7006201e40908d3919561aba053c399072a147c1da403184920e6410e8e5f02160e5c0c982ad014e00c457d8111096a2a72056c2711cbd029e21a8e5e81371124024409786360d7204acda90bea1992049c8f100a223ca03ec42b0c9a17cc725403b89ba316201cc473197500de1ea8d46805b090c731402180721cec01b803b0042024c3a0802d0a3608a439f873d0ce202d2016c0370e520084016803b00721cec249807d09ba1cb439f842504961424393859d1b2e1caa010c0210e720f1c39b402d804200e439d846708ca01243a0802d074a05da016c0390e7611943a0845d0e7a08a439684670092008439c849300fa13742fa8647073e1cd47218728804300e439d809b015a026c02b872d007600e439d80370e561cfc254802d04761c9c010819680771cc4053873f00761ce404a83a300fa00e439d849309ba149c2fd87331bc6025a01dc07d00721cec39883d1014e00ec39a83990e660e7c057403b80fa00e439d87310e7e061401d4095812a029e01c873b092601f426e874108ca325c3138ebf0e6d02561ea83a30e6500de01b81ef00fa00e439d84dd092602540538739016209ec23d8734816b39ec39340b1814e054a04ac0390e76124c01b81ef00fa02543a040a780721cec01b81ef0e6601f40538741074e02be0ae8048815b119c04b40a780721cec249807d012b119475440378e2a00e439d84dd006e0124001872d012a11a464b86270926051c36c40958e8200dc001872d0e2a00e439d84930092137436783a30e71) (ReplayFast.packedGroup 6 0x90c003801d002a023c0108003056a3a14017807f006600c40168da90c92137c2c7846100d5008e003801d002a023c0108003056a00bc03f80310046016416e8068802b12ac00a402f801e12a401e80070006005415a808e802b13a40228033003a00c401c8015005e08b426f8236807b0eac0a580068067001c0bb814b00e9007600e8007000600cc1cd80548067011c0218355005e0114121802f09da09fc004401d808e010c0298007007a00740008033016601541aa803f001d007600a80070482007404780a700a900ce00a8365005e011c02180530066001c01880710b9217446008637011601140a58ac100a9011e004800719b2011c018804500ca005407d822f00aa0fac04340478946001c001814b0ce2099c023807300120a2c74582ed001e181c02a404784d20182015c02300561f14023401d84820072003c015000e019401b80310ebe168c03c823304ad001e0228007006d00ee254800e800f00bc003803b00a7010c1ea8014807708ac1248079006208745418634800f092403c803100a6001c03d82010519001e1158031032605bc000848109da00ec0038da91d0216342ce84a90159014e124807902ee014c251816f06e6087403980c508f214845e5405380f608ac2f3800e8063122c0074019873200640008397012a020c1ca80530062054a029c019072e0e64001847900f608040e18bb680330e641cb81c3072e0e64029839519a200643174053810603640ca403389be005200ec1e300663364047800f005e00e400e80448067004c0008ee50066052c029807503261374047825301160172019cee5011e000421184dd0006010c01c803305ea0e8400a40338bf600cc0a580648167000c1d381e9002a000c1d3814b0042034403240b1847a0dda024c2cd009102be168804881570b3c02440a186ae012204ac4670091022619e8d04800b0e94002407580ea0222040c23d0b46095a03ac0810016000c03a8021008a00f401b8239005d01d6040839500e9020603283d7002901d600784a900ea05dc005800301023a0c02783d30045024e1f58af280030004471400580020012047c00111cd022e000819a811300040eb40858002050a00cc0010031004e0008012810300044eb407f8002055a03dc00104f101e6000895080eb0004516406b800228e2034c00112f1019e00089ba80cb00043e0405f800220b202cc00112dd015600088dc80a7000434d404f8002260a023c0010fe50116000887c80870004458403d8002232a01cc001109d00de0008890805f0004433402b8002208a011c0010fc9005600088be801f23a4000c0011a5618b42f98d3f00110006007805501fa000446b825d108e125c01580150f72071c11a8dba802b000407e88d704ba211c24b8015004500ae42384970016008e0bb8dbb045a21d2000c02100aa03f4000825d02961eec015852d1189000602a839b00aa0e840d08021005e210c459885b11921a042708c970c46300473280230d8237e4097814b066607dc0f987b509f60002017cc970c461754010802f14f60022017cc970c4a172c01088590cb2052c3d4402b87360152014c2a9007a0f74251819c802b073c02a400b874a0e8400a80fd0282002414b83e1072e1384015836b0052311431286230bba300401784a3006e0d8c1a6832305da2fd40058972806f21d455f897e805f138462286230baa189c312800f06d6136c00483bb00ce17d400580ab187a03aa015c29707c20df469b401587420504004829707c20e5c71e8021000a299c01581eb005e1224251815701020052017c369050e0bb4191834d081217ac2f689870fca2b8c4a0402b90ea260c0298a568053299c07e8956802b149c2fa85d70bda191c00a8c4f0fca29ec41140159daa29da005cd5f136d00260048887000600dc1cf8037074e0024005876d0012002c4e889d30012252c3e28992801700dc10d8021118221741fd80e1005e0052004c00b0012233a013c519009d00260048037004e011c422823100fd002600480370052217411e84ed004e00ac2368047073e18fc422802f116a22a44908231044900ae1d3805e804f2174013825311a23574255864b0a5600ac0218065108900ae01b800902de32ec01c88a908b615440244027919e002e42e800b09ba2114439802711a5002e0058493047a13b426e88d3095236a411588728017002401b823d04a601141cc800b07f603641d2802b002237741248bc902221e3a005c0370012002c28c8671115101161e2800b006e05dc28c8c1d1151002e01b800900160f5445a839905fe03641d2804900220e8c022400b85fe00dc11e84ed00160164034846700920e9c466802f06aa145a02cc00904ee187402c4069893210b4439822b064e30ea005c68509320bfc004819309da00c402c8069001621cc26e822b0bea186c56b858d0b2602b2034c03708ce0e7c024405188c6012201bc8d5001e235402888cf10e600240a588d311aa068464b8623180218ac2958037119a2114066806a806f097446a40159bba2cfa004c08f006e0e940048493011e00541148037074e13740bb87b7110e0c1c42e40158012023c01b8075002a086c13d851b074a0e9c0bb803b0bda01a44128a6304ca313a034c49309ba13a422e8094802b023c004803700ea00541d3816880130024467401589ba)) (q (ReplayFast.packedGroup 5 0x2d1c07986d306f5005e000839d002100560008019074a00460088002801f001c429400d81422dc2005c3eb0011001e00780008007000c00b800b002a001c0108e73000209ec114803480070004001839f000e003400b8015008100360008003002a11c40058bcb0452327c5d784c505b62f1a001c00d0046005400e8bc305aa000a00ec023002a2bd454e8007009202345e34003802a2bd454e8003178e02bc5e581b5169207f4565400d80020074011801515ea2a7400c8029178600345e380af17960e4423682bb166e17340d78020801b002c00e8015004600a45e18175001a000c00b80071a060d7404b8319063a3674015828f00320aec715402b802a2bec5d781c116e500a600e8023002a2bd454e800700922f1c15e8e08803b008c00a8af5153a000c00b8007003a00640bb802917860124446887902922362014c003000e2c5c1ff401d85863ba400e8bc2802f005c011800b0896005465c801b1799005e000839f00c6002c225817b0896003400a82e10112005c5e6844d1795005e0068017089a2f7c67a84c3176d005e5f28cf5002d002e00580088047000c124401d80922f1a005c01d000e008c005401d8002007404f80a3000e100469c858704f6000c6ee87db167e05dc01080e103ca024c438401d8002001c00e827b1a71008e000827b000e34e200ec09f0146001c200805b000200545e481ed17c6077c5da80071a72161c00182290fb605dc431885f0986067a00ac58900060b8400085710b11004e0008589001f000c17085f0800f001c0078588800f001c007c0570001001e1248001001e001c28c8419014a143a003c001001e146400383a715ea107420c850f087610fc04d40078002003c1ce8021000e03bc00a40078002004c007851907460e9c20e8c0b080600a400340138002003c1ce80ef002600540df8bae802b308c08840138002003c4ad83a70b6e00041ce83a715ea107404d81b51595003e00083a700061624000839d01de000c1248af5004210740888c29001e09c404c8305064a229c42b8881047221b2007c003057e02744758afe80170fcc1f588c2800f02dc5e14005873e00060038001030e001403d8201043a00542c040018016000400387db000a092423c8521002a001c00c800e8017007400980070016006400a852108f208645e5401d800a0922009c0ed000d000600e8045000a0214009800109ba01d434f401d800a00da00ac00500f1003e0088bca800b001c001800b000a004c00a800109ba00843ed800f00ea007443a805f1dea013a00ec075001e001c00c802b003a019c77a8068803b01f4007401583d2001e01d80450046) (q (ReplayFast.packedGroup 4 0x5e2006c0250ade367a002c001000a000c00e80230026003425584b317dd003600a81770019007600a817700a2004c006c879003a2364115800c800b000c00a80050052007c00986e3004d00160158875000a005411588b702ee217c4618d5b0b960202015c02b000a00540168939016226ba016c01504be22ca015c005081600c4438822b0c6600044634027800a00aa001c0330005006600c80028003000c00c8000800f107406040018002001c0168216802f00bc00b4001804e0002003c0071a7100ce02580008063001c03b402f800e3382016c007162d00ae00388848053001c4414023800e092200fc00711110076003888c803313fc0004011800e21a2005c0110016008400080070006083c0678019080a05dc20685ef0ac203d407b8013150e04fc5bc84fd003e054c689810b023a046c5b1850f161204940658489015235a40d2806d0a8214f42ad856501d203fc049806e801700440058af5003210140bb8013027e3084611800117ce000c27f8bed073e2de42228c128017001c00c858916422aa401080f3168e03c40058bea8033001c2028ce1002f001c68640118002001c0108011073e0e9c46188b710be22241b285d907e60022008c0070002000c008802315ea005c0bb88b701ce21d45548021111213fc5f680ab0722) (ReplayFast.packedGroup 2 0x640108001002200040078003002a05dc00f80930011000600a801d000207d4002804d184630840118013017e002c2628b0b17262dec0488159001900166378001000a005c2628015000e002a00bc003002e004c55580f316950006000801304b216846008d8910c6006c692401d8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20036 : (runProg 6 (evenMask 217) (s20036,get4 s20036 0) p20036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h76 h80 h84 h89 h90 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4992,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5685 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2451 u109 109) u127 127),Z3787⟩,⟨⟨Z297,(R (R Z5116 u20 20) u84 84),Z297,Z297⟩,⟨Z1726,Z6497,Z1726,Z1726⟩,(R Z2740 u61 61),(R (R Z4153 u20 20) u84 84)⟩,⟨⟨Z621,(R Z5229 u93 93),Z621,Z621⟩,⟨Z1925,(R Z6996 u28 28),Z1925,Z1925⟩,(R (R Z3119 u122 122) u123 123),(R Z4623 u109 109)⟩,⟨⟨Z1032,(R (R Z5490 u91 91) u117 117),Z1032,Z1032⟩,⟨(R u108 Z2177 108),(R Z7568 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3524,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5025 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1461,(R Z5725 u109 109),Z1461,Z1461⟩,(R u80 Z2500 80),Z3854⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1755,(R Z6843 u28 28),Z1755,Z1755⟩,(R u126 Z2816 126),(R Z4196 u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z5264 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1969,Z7140,Z1969,Z1969⟩,Z3317,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨Z1087,(R (R Z5524 u93 93) u109 109),Z1087,Z1087⟩,⟨(R u108 Z2279 108),(R Z7646 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3614,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5063 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1565,(R Z5770 u117 117),Z1565,Z1565⟩,(R (R Z2607 u113 113) u122 122),Z3879⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6891 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u56 Z2885 56),(R Z4332 u91 91)⟩,⟨⟨(R u71 Z751 71),(R (R Z5429 u91 91) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2013 71),(R Z7255 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1127 u94 94),(R Z5570 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2320 u61 61),Z7725,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3675,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u80 Z1640 80),(R Z5817 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u56 Z2671 56),(R Z4092 u109 109)⟩,⟨⟨Z503,(R (R (R Z5179 u20 20) u84 84) u117 117),Z503,Z503⟩,⟨(R u108 (R u99 Z1852 99) 108),Z6931,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R u63 (R u57 Z3019 57) 63),Z4516⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5454 u91 91),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2081 u120 120),(R Z7361 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3434,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z5657,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2391 126),(R Z7762 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738,(R Z4960 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4998 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u89 Z1316 89) 90),(R Z5694 u117 117),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,(R (R Z2475 u44 44) u64 64),Z3805⟩,⟨⟨(R u7 Z309 7),(R (R Z5120 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1738,Z6713,Z1738,Z1738⟩,Z2772,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R (R (R Z651 u73 73) u93 93) u109 109),Z5236,(R (R (R Z651 u73 73) u93 93) u109 109),(R (R (R Z651 u73 73) u93 93) u109 109)⟩,⟨Z1937,Z7004,Z1937,Z1937⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z1047,(R (R Z5504 u91 91) u117 117),Z1047,Z1047⟩,⟨(R Z2212 u44 44),(R Z7591 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3550,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5034 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1472 u25 25) u61 61),Z5732,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1759,Z6851,Z1759,Z1759⟩,(R u63 (R u56 Z2827 56) 63),Z4204⟩,⟨⟨(R u7 Z720 7),(R (R Z5288 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1974,Z7176,Z1974,Z1974⟩,Z3333,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩,⟨⟨Z1103,(R Z5532 u93 93),Z1103,Z1103⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7659,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3619,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z163,(R (R Z5067 u20 20) u84 84),Z163,Z163⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5790 u109 109),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,(R Z2612 u122 122),Z3883⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1818,Z6896,Z1818,Z1818⟩,(R (R u56 Z2900 56) u64 64),(R Z4371 u93 93)⟩,⟨⟨(R u80 Z798 80),(R Z5434 u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7262,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3386,(R Z4778 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2354 62),(R Z7738 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3707,Z4926⟩⟩,⟨⟨⟨Z247,(R (R (R Z5102 u20 20) u84 84) u93 93),Z247,Z247⟩,⟨(R u80 Z1652 80),(R (R Z5824 u109 109) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2680,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z519,(R (R (R Z5188 u20 20) u84 84) u117 117),Z519,Z519⟩,⟨(R u108 Z1861 108),(R Z6961 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u63 (R u57 Z3029 57) 63),Z4527⟩,⟨⟨(R u90 Z910 90),(R Z5462 u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2095 57),(R Z7502 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3454,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R Z5664 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,Z7774,Z2402,Z2402⟩,Z3756,(R Z4967 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5005,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5709 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u108 Z2486 108),Z3827⟩,⟨⟨(R u71 Z318 71),(R (R Z5125 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1743,Z6762,Z1743,Z1743⟩,(R u62 Z2781 62),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z675 u16 16),(R Z5243 u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1953,Z7025,Z1953,Z1953⟩,(R u63 Z3231 63),Z4668⟩,⟨⟨(R (R (R Z1075 u81 81) u93 93) u117 117),(R Z5512 u93 93),(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z7596 u28 28),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3579,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5045,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1515 62),Z5741,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2576,Z3866⟩,⟨⟨(R u7 Z341 7),(R (R Z5146 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1764,Z6876,Z1764,Z1764⟩,(R u63 Z2839 63),(R Z4224 u109 109)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5303 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u7 Z1981 7),(R Z7205 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3341,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z1112,(R (R Z5543 u93 93) u109 109),Z1112,Z1112⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7689 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3653,(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z5796,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2635,(R Z3984 u76 76)⟩,⟨⟨Z453,(R (R (R Z5167 u20 20) u84 84) u109 109),Z453,Z453⟩,⟨Z1837,Z6905,Z1837,Z1837⟩,(R u57 Z2936 57),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5441 u91 91),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z2041,Z7320,Z2041,Z2041⟩,Z3413,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R u7 Z1143 7),(R Z5617 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2362 62),(R Z7743 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3713,Z4935⟩⟩,⟨⟨⟨Z270,(R (R (R Z5106 u20 20) u84 84) u93 93),Z270,Z270⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5839 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2700,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z5216 u91 91),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1893,Z6980,Z1893,Z1893⟩,(R u57 Z3033 57),Z4548⟩,⟨⟨(R Z942 u20 20),(R Z5474 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2136,Z7520,Z2136,Z2136⟩,Z3498,(R Z4839 u76 76)⟩,⟨⟨Z1182,Z5670,Z1182,Z1182⟩,⟨(R u63 Z2411 63),Z7836,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3761,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5014,Z35,Z35⟩,⟨(R (R Z1365 u25 25) u28 28),Z5715,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u108 (R u80 Z2493 80) 108),Z3831⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1750,(R Z6829 u28 28),Z1750,Z1750⟩,(R u62 Z2789 62),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z683,Z5256,Z683,Z683⟩,⟨Z1961,(R Z7097 u28 28),Z1961,Z1961⟩,(R u126 Z3302 126),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z1079,(R (R Z5517 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u108 Z2271 108),Z7634,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3594,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1554,Z5759,Z1554,Z1554⟩,Z2598,Z3875⟩,⟨⟨(R u71 Z363 71),(R (R Z5151 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u99 Z1803 99),Z6887,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z5421 u91 91) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),(R Z7249 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨Z1121,(R (R Z5555 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2310,(R Z7696 u28 28),Z2310,Z2310⟩,Z3665,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5803 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R (R Z2661 u113 113) u123 123),(R Z4064 u91 91)⟩,⟨⟨(R u90 Z485 90),(R (R Z5173 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 Z1847 99),(R Z6922 u28 28),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z4440 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5447 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2052,Z7337,Z2052,Z2052⟩,Z3424,(R (R (R Z4809 u76 76) u91 91) u117 117)⟩,⟨⟨(R u7 Z1149 7),(R Z5639 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2368 62),(R Z7754 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3722,(R Z4955 u91 91)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5110 u20 20) u84 84) u93 93),Z293,Z293⟩,⟨Z1713,(R Z5853 u117 117),Z1713,Z1713⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z599,(R Z5224 u93 93),Z599,Z599⟩,⟨(R Z1920 u117 117),Z6990,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3093 u28 28) u64 64),(R Z4576 u117 117)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R Z5479 u91 91),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z2161,Z7534,Z2161,Z2161⟩,Z3505,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R Z1203 u20 20),(R Z5676 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2423,Z3776,(R Z4983 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4993,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5687,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2452 u127 127),Z3789⟩,⟨⟨Z298,(R (R Z5117 u20 20) u84 84),Z298,Z298⟩,⟨Z1729,(R Z6533 u28 28),Z1729,Z1729⟩,(R Z2741 u61 61),(R (R Z4155 u20 20) u84 84)⟩,⟨⟨Z625,(R (R Z5231 u93 93) u117 117),Z625,Z625⟩,⟨Z1928,(R Z6998 u28 28),Z1928,Z1928⟩,(R u62 Z3191 62),(R Z4624 u109 109)⟩,⟨⟨Z1041,(R Z5492 u91 91),Z1041,Z1041⟩,⟨Z2180,(R Z7578 u28 28),Z2180,Z2180⟩,Z3527,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5027,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z5727 u109 109),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u71 Z332 71),(R (R Z5136 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1756,(R Z6846 u28 28),Z1756,Z1756⟩,(R u126 Z2818 126),(R Z4197 u93 93)⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1971,Z7150,Z1971,Z1971⟩,Z3319,(R Z4745 u76 76)⟩,⟨⟨Z1088,(R Z5526 u93 93),Z1088,Z1088⟩,⟨(R u108 Z2280 108),(R Z7647 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3615,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5064 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u63 Z1566 63),(R Z5775 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2608 u113 113) u122 122),Z3880⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5158 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6892,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u56 Z2888 56),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R u80 Z787 80),(R Z5431 u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7256 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3382,(R (R Z4769 u76 76) u91 91)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5573 u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2321 u61 61),(R Z7733 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3689,(R Z4922 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u80 Z1649 80),(R Z5818 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u56 Z2672 56),(R Z4107 u117 117)⟩,⟨⟨Z514,(R (R Z5181 u20 20) u84 84),Z514,Z514⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6950,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u57 Z3020 57),Z4520⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5456 u91 91) u109 109),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2082 u120 120),Z7365,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3437,(R (R Z4817 u76 76) u93 93)⟩,⟨⟨(R u71 Z1167 71),(R Z5659 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2393 126),(R Z7767 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739,(R (R Z4962 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5000,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u89 Z1317 89) 90),Z5696,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3806⟩,⟨⟨(R u7 Z310 7),(R (R Z5121 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1739,Z6719,Z1739,Z1739⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4164 u20 20) u84 84)⟩,⟨⟨Z652,Z5237,Z652,Z652⟩,⟨Z1948,Z7007,Z1948,Z1948⟩,(R u126 Z3201 126),(R Z4644 u109 109)⟩,⟨⟨Z1049,(R Z5509 u93 93),Z1049,Z1049⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z7592 u28 28),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3572,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5038 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 Z1504 62),(R Z5734 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u57 Z2524 57),Z3862⟩,⟨⟨(R u7 Z337 7),(R (R Z5141 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1760,Z6854,Z1760,Z1760⟩,(R u63 (R u56 Z2830 56) 63),Z4212⟩,⟨⟨(R u7 Z722 7),Z5292,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1975,(R Z7178 u28 28),Z1975,Z1975⟩,Z3335,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨Z1105,(R Z5533 u93 93),Z1105,Z1105⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7665,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3620,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5068 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5791 u109 109),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,Z2613,Z3884⟩,⟨⟨(R u1 Z398 1),(R (R Z5163 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1830,Z6898,Z1830,Z1830⟩,(R (R u56 Z2904 56) u64 64),(R Z4380 u93 93)⟩,⟨⟨(R u80 Z800 80),(R (R Z5435 u91 91) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2023 71),Z7263,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u7 Z1137 7),Z5587,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2356 62),(R Z7739 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3708,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5103 u20 20) u84 84) u93 93),Z267,Z267⟩,⟨(R Z1654 u94 94),(R Z5826 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u56 Z2683 56),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R (R Z5208 u91 91) u93 93),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R u108 Z1864 108),Z6965,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u63 (R u57 Z3030 57) 63),Z4528⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R (R Z5465 u91 91) u109 109),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R u57 Z2097 57),Z7503,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3456,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u71 Z1174 71),Z5665,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2404 63),Z7788,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3758,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5008 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z5710,Z1358,Z1358⟩,(R u108 (R u80 Z2487 80) 108),Z3828⟩,⟨⟨(R u71 Z320 71),(R (R Z5127 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1744,Z6777,Z1744,Z1744⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R Z676 u16 16),Z5247,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1957,Z7026,Z1957,Z1957⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4716 u117 117)⟩,⟨⟨Z1076,(R (R Z5513 u93 93) u109 109),Z1076,Z1076⟩,⟨(R u99 Z2233 99),Z7603,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3589,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5047 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1516 62),(R Z5743 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2581,Z3868⟩,⟨⟨(R u7 Z344 7),(R (R Z5148 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u99 Z1794 99),Z6881,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4228⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5308 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u7 Z1986 7),(R Z7217 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z1114,(R (R Z5547 u93 93) u117 117),Z1114,Z1114⟩,⟨Z2299,(R Z7692 u28 28),Z2299,Z2299⟩,Z3658,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1606,Z5797,Z1606,Z1606⟩,(R u99 Z2645 99),(R Z4008 u76 76)⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z6907 u28 28),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u57 Z2939 57),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5443 u91 91),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u56 Z2042 56),(R Z7322 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3415,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨(R u7 Z1145 7),(R Z5625 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2364 62),(R Z7745 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3715,(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z289,Z289⟩,⟨(R u65 Z1692 65),Z5841,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2706,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨Z548,(R Z5220 u91 91),Z548,Z548⟩,⟨Z1894,(R Z6982 u28 28),Z1894,Z1894⟩,(R u57 Z3034 57),(R Z4560 u109 109)⟩,⟨⟨Z943,(R Z5475 u91 91),Z943,Z943⟩,⟨Z2141,(R Z7522 u28 28),Z2141,Z2141⟩,Z3500,(R Z4840 u76 76)⟩,⟨⟨(R u56 Z1186 56),(R Z5672 u109 109),(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R u63 Z2413 63),Z3762,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5017 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1433 90),Z5718,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u80 Z2495 80),Z3833⟩,⟨⟨(R u71 Z325 71),(R (R Z5131 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1752,Z6837,Z1752,Z1752⟩,(R u62 Z2790 62),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),Z5258,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1962,(R Z7128 u28 28),Z1962,Z1962⟩,(R u126 Z3303 126),(R Z4738 u76 76)⟩,⟨⟨Z1081,(R Z5519 u93 93),Z1081,Z1081⟩,⟨(R u108 Z2273 108),Z7641,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3595,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5060 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u63 Z1557 63),(R Z5761 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2599,Z3876⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5152 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u99 Z1805 99),Z6888,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R Z2876 u120 120) u127 127),(R Z4319 u91 91)⟩,⟨⟨(R u71 Z745 71),(R (R Z5422 u91 91) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1997 7),(R Z7251 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1123 u94 94),(R Z5557 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2316 u61 61),Z7702,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3668,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5805,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2666,Z4083⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6923,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4455 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5448 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2067,(R Z7343 u28 28),Z2067,Z2067⟩,Z3425,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨(R u71 Z1158 71),Z5653,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2386 126),(R Z7756 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3733,(R Z4956 u91 91)⟩⟩,⟨⟨⟨Z294,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z294,Z294⟩,⟨Z1717,(R Z5864 u117 117),Z1717,Z1717⟩,Z2725,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z609,(R Z5225 u93 93),Z609,Z609⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6992 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4584⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5482 u91 91) u109 109),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z2162 u44 44),Z7537,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3517,(R Z4849 u76 76)⟩,⟨⟨Z1210,(R Z5680 u109 109),Z1210,Z1210⟩,(R (R Z2448 u109 109) u127 127),Z3778,(R Z4987 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4994 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5689 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2454,Z3801⟩,⟨⟨(R u7 Z302 7),(R (R Z5118 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1734,(R Z6549 u28 28),Z1734,Z1734⟩,(R Z2743 u61 61),(R (R (R Z4157 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z5233 u93 93),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1931,(R Z7000 u28 28),Z1931,Z1931⟩,(R u62 Z3192 62),(R Z4628 u109 109)⟩,⟨⟨Z1044,(R (R Z5495 u91 91) u117 117),Z1044,Z1044⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7588 u28 28),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3545,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5031 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1470 u25 25) u61 61),(R (R Z5728 u109 109) u117 117),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5138 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1757,(R Z6847 u28 28),Z1757,Z1757⟩,(R (R Z2821 u117 117) u120 120),(R Z4199 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5268,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1972,Z7158,Z1972,Z1972⟩,Z3326,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z1093,(R (R Z5528 u93 93) u117 117),Z1093,Z1093⟩,⟨(R u108 Z2282 108),(R Z7649 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3616,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5065 u20 20) u84 84) u109 109),Z159,Z159⟩,⟨(R u63 Z1571 63),Z5777,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2610 u113 113) u122 122),Z3881⟩,⟨⟨(R u71 Z370 71),(R (R Z5159 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6893,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u56 Z2897 56),(R Z4344 u91 91)⟩,⟨⟨(R u80 Z788 80),(R Z5432 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u71 Z2019 71),Z7257,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,(R Z4773 u76 76)⟩,⟨⟨Z1129,(R Z5575 u93 93),Z1129,Z1129⟩,⟨Z2348,(R Z7735 u28 28),Z2348,Z2348⟩,Z3691,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1650,(R (R Z5819 u109 109) u117 117),Z1650,Z1650⟩,(R u56 Z2677 56),(R Z4108 u117 117)⟩,⟨⟨Z515,(R (R (R Z5183 u20 20) u84 84) u117 117),Z515,Z515⟩,⟨(R u108 Z1858 108),Z6953,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z3021 57),(R Z4523 u109 109)⟩,⟨⟨(R u90 Z907 90),(R Z5457 u91 91),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2086 57),Z7367,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2394 126),(R Z7768 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3752,(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u89 Z1322 89) 90),(R Z5698 u117 117),(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3808⟩,⟨⟨(R u7 Z315 7),(R (R Z5122 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1740,Z6725,Z1740,Z1740⟩,(R u62 Z2777 62),(R (R Z4165 u20 20) u84 84)⟩,⟨⟨Z657,Z5238,Z657,Z657⟩,⟨Z1950,Z7010,Z1950,Z1950⟩,(R u126 Z3207 126),(R Z4659 u117 117)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z5510 u93 93),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z7594 u28 28),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3574,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5040,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 Z1509 62),Z5736,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2560,Z3863⟩,⟨⟨(R u7 Z338 7),(R (R Z5142 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1761,Z6861,Z1761,Z1761⟩,(R u63 Z2836 63),Z4216⟩,⟨⟨(R u7 Z723 7),(R Z5299 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1976,Z7179,Z1976,Z1976⟩,Z3337,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z1106,(R (R Z5538 u93 93) u117 117),Z1106,Z1106⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7680,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3633,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5792 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2620,Z3885⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1831,Z6899,Z1831,Z1831⟩,(R u57 Z2933 57),(R Z4384 u93 93)⟩,⟨⟨(R u80 Z804 80),(R Z5436 u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z2030,Z7270,Z2030,Z2030⟩,Z3390,(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨(R u7 Z1139 7),(R Z5600 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2358 62),(R Z7740 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3710,Z4931⟩⟩,⟨⟨⟨Z268,(R (R (R Z5104 u20 20) u84 84) u93 93),Z268,Z268⟩,⟨Z1659,(R (R Z5828 u109 109) u117 117),Z1659,Z1659⟩,Z2694,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R Z5209 u91 91),(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z1871,Z6973,Z1871,Z1871⟩,(R u63 (R u57 Z3031 57) 63),(R Z4539 u117 117)⟩,⟨⟨(R Z938 u20 20),(R (R Z5469 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2099 57),Z7510,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3489,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R u71 Z1175 71),Z5666,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2405,Z7789,Z2405,Z2405⟩,Z3759,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5010,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5711,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u80 Z2489 80),Z3829⟩,⟨⟨(R u71 Z321 71),(R (R Z5128 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1746,(R Z6808 u28 28),Z1746,Z1746⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),Z5252,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1959,Z7037,Z1959,Z1959⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨Z1077,(R Z5514 u93 93),Z1077,Z1077⟩,⟨(R u108 Z2269 108),Z7610,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3591,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5052 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 Z1520 62),(R Z5748 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2582,Z3873⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u99 Z1799 99),Z6884,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4240 u117 117)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5418 u91 91) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u7 Z1987 7),(R Z7228 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨Z1115,(R Z5549 u93 93),Z1115,Z1115⟩,⟨Z2302,(R Z7694 u28 28),Z2302,Z2302⟩,Z3661,(R (R Z4912 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5798 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u99 Z2649 99),(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u99 Z1845 99),Z6911,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u57 Z2940 57),(R Z4416 u93 93)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5444 u91 91),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u56 Z2044 56),(R Z7333 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3417,(R (R Z4804 u76 76) u91 91)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2365 62),(R Z7746 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3716,(R Z4953 u91 91)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5108 u20 20) u84 84) u93 93),Z290,Z290⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5843 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4137 u20 20) u84 84)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5222 u93 93),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1895,Z6983,Z1895,Z1895⟩,Z3071,Z4564⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R Z5476 u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91)⟩,⟨(R Z2157 u44 44),(R Z7525 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3501,(R Z4842 u76 76)⟩,⟨⟨(R u56 Z1197 56),Z5673,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u63 Z2415 63),Z3763,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5019,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5721 u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u108 (R u80 Z2498 80) 108),Z3835⟩,⟨⟨(R u71 Z326 71),(R (R Z5132 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1753,(R Z6839 u28 28),Z1753,Z1753⟩,(R u62 Z2792 62),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u80 Z691 80),(R Z5260 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1963,(R Z7132 u28 28),Z1963,Z1963⟩,(R u126 Z3306 126),(R Z4740 u76 76)⟩,⟨⟨Z1082,(R Z5521 u93 93),Z1082,Z1082⟩,⟨(R u108 Z2274 108),(R Z7643 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3596,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5061 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u63 Z1560 63),(R (R Z5764 u109 109) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2602,Z3877⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u99 Z1808 99),Z6889,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R Z2877 u117 117) u127 127),(R Z4320 u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z5424 u91 91) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7252 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3372,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2318 u61 61),Z7703,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3670,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1637,(R Z5807 u117 117),Z1637,Z1637⟩,(R u56 Z2667 56),Z4087⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R Z5176 u20 20) u84 84),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨(R u99 Z1850 99),Z6926,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4456 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5450 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2077 u120 120),(R Z7356 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3427,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u71 Z1161 71),Z5654,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2388 126),(R Z7760 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3735,(R Z4957 u91 91)⟩⟩,⟨⟨⟨Z295,(R (R (R Z5113 u20 20) u84 84) u93 93),Z295,Z295⟩,⟨Z1723,(R Z6193 u28 28),Z1723,Z1723⟩,Z2726,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨Z615,(R Z5226 u93 93),Z615,Z615⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6993 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u108 Z3116 108),Z4595⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R Z5486 u91 91) u109 109),(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z969 u67 67) u81 81) u91 91)⟩,⟨(R u108 Z2173 108),Z7544,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3519,(R Z4850 u76 76)⟩,⟨⟨Z1222,(R Z5681 u109 109),Z1222,Z1222⟩,(R Z2449 u109 109),Z3780,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4996,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5691,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2456,Z3803⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1735,Z6581,Z1735,Z1735⟩,(R Z2744 u61 61),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R (R Z650 u73 73) u93 93) u109 109),Z5235,(R (R (R Z650 u73 73) u93 93) u109 109),(R (R (R Z650 u73 73) u93 93) u109 109)⟩,⟨Z1936,Z7003,Z1936,Z1936⟩,(R u62 Z3193 62),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z1046,(R Z5497 u91 91),Z1046,Z1046⟩,⟨Z2189,(R Z7589 u28 28),Z2189,Z2189⟩,Z3546,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5032 u109 109) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1471 u61 61),(R Z5730 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u57 Z2516 57),Z3860⟩,⟨⟨Z334,(R (R Z5139 u20 20) u84 84),Z334,Z334⟩,⟨Z1758,Z6848,Z1758,Z1758⟩,(R u56 Z2826 56),Z4203⟩,⟨⟨(R u7 Z719 7),Z5283,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1973,Z7165,Z1973,Z1973⟩,Z3327,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z1100,(R Z5530 u93 93),Z1100,Z1100⟩,⟨(R u108 Z2285 108),(R Z7651 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3618,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5066 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5784 u117 117),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,(R (R Z2611 u113 113) u122 122),Z3882⟩,⟨⟨(R u1 Z389 1),(R (R Z5160 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6895,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R u56 Z2899 56) u64 64),(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u80 Z794 80),(R Z5433 u91 91),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7260,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3385,(R Z4774 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2351 62),(R Z7736 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3706,Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u80 Z1651 80),(R Z5821 u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2678 56),Z4116⟩,⟨⟨Z518,(R (R Z5185 u20 20) u84 84),Z518,Z518⟩,⟨(R u108 Z1859 108),Z6957,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3022 57),(R Z4524 u109 109)⟩,⟨⟨(R u90 Z908 90),(R Z5459 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2089 57),(R Z7491 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u71 Z1171 71),Z5663,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2396 u109 109),Z7771,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3754,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5004 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1328 90),(R Z5703 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u108 Z2485 108),Z3823⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1741,(R Z6754 u28 28),Z1741,Z1741⟩,(R u62 Z2780 62),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z659,Z5241,Z659,Z659⟩,⟨Z1951,Z7024,Z1951,Z1951⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4660 u117 117)⟩,⟨⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R Z5511 u93 93),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u108 Z2222 108),(R Z7595 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3575,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5043 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 Z1510 62),(R Z5739 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2566,Z3864⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1762,Z6872,Z1762,Z1762⟩,Z2837,Z4220⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1977,Z7185,Z1977,Z1977⟩,Z3339,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1108,(R Z5542 u93 93),Z1108,Z1108⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z7688 u28 28),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3635,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5071 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5794 u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R Z2634 u35 35),Z3886⟩,⟨⟨Z440,(R (R (R Z5166 u20 20) u84 84) u109 109),Z440,Z440⟩,⟨Z1834,Z6900,Z1834,Z1834⟩,(R u57 Z2935 57),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5437 u91 91),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u56 Z2036 56),Z7285,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3412,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨(R u7 Z1141 7),(R Z5613 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2360 62),(R Z7742 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3712,(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5105 u20 20) u84 84) u93 93),Z269,Z269⟩,⟨(R u1 Z1666 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2695,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R Z5210 u91 91),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91)⟩,⟨Z1879,Z6976,Z1879,Z1879⟩,(R u57 Z3032 57),(R Z4540 u117 117)⟩,⟨⟨(R Z940 u20 20),(R Z5471 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z7513,Z2105,Z2105⟩,Z3491,(R Z4838 u76 76)⟩,⟨⟨Z1177,(R Z5668 u117 117),Z1177,Z1177⟩,⟨(R u63 Z2407 63),Z7796,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3760,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R Z5013 u109 109),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5713 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u80 Z2490 80),Z3830⟩,⟨⟨(R u71 Z322 71),(R (R Z5129 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1749,(R Z6819 u28 28),Z1749,Z1749⟩,(R u62 (R u56 Z2787 56) 62),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R u80 Z680 80),(R Z5254 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1960,Z7047,Z1960,Z1960⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4736 u76 76) u91 91)⟩,⟨⟨Z1078,(R Z5515 u93 93),Z1078,Z1078⟩,⟨(R u108 Z2270 108),Z7625,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3593,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,Z2586,Z3874⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5150 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u99 Z1802 99),Z6885,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R (R Z2874 u117 117) u120 120),Z4248⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5419 u91 91) u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u7 Z1992 7),(R Z7248 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨Z1118,(R Z5553 u93 93),Z1118,Z1118⟩,⟨Z2308,(R Z7695 u28 28),Z2308,Z2308⟩,Z3663,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5800,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u99 Z2658 99),Z4056⟩,⟨⟨Z484,(R (R Z5172 u20 20) u84 84),Z484,Z484⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6920,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u57 Z2945 57),Z4432⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5446 u91 91) u109 109),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u56 Z2047 56),Z7334,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3422,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2367 62),(R Z7747 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3719,(R Z4954 u91 91)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5109 u20 20) u84 84) u93 93),Z292,Z292⟩,⟨Z1712,(R Z5848 u117 117),Z1712,Z1712⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5223 u93 93),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1919 u109 109),Z6986,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R Z3092 u44 44) u64 64),Z4568⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5477 u91 91) u117 117),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R Z2159 u44 44),(R Z7530 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3503,(R Z4843 u76 76)⟩,⟨⟨(R u56 Z1198 56),Z5674,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R u63 Z2417 63),Z3775,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5023,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1449,Z5723,Z1449,Z1449⟩,(R u108 (R u80 Z2499 80) 108),Z3837⟩,⟨⟨(R u71 Z330 71),(R (R Z5133 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1754,(R Z6840 u28 28),Z1754,Z1754⟩,(R u126 Z2815 126),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u80 Z693 80),Z5262,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1968,(R Z7135 u28 28),Z1968,Z1968⟩,(R (R Z3315 u120 120) u127 127),(R Z4742 u76 76)⟩,⟨⟨Z1086,(R Z5522 u93 93),Z1086,Z1086⟩,⟨(R u108 Z2276 108),(R Z7644 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3613,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5062 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1564,Z5768,Z1564,Z1564⟩,Z2605,Z3878⟩,⟨⟨(R u71 Z367 71),(R (R Z5155 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6890,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u56 Z2884 56),(R Z4328 u91 91)⟩,⟨⟨(R u71 Z749 71),(R (R Z5425 u91 91) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2012 71),(R Z7254 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5568 u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2319 u61 61),Z7710,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3671,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u80 Z1638 80),(R Z5812 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2668,(R Z4091 u109 109)⟩,⟨⟨Z499,(R (R Z5178 u20 20) u84 84),Z499,Z499⟩,⟨(R u99 Z1851 99),Z6929,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 (R u57 Z2971 57) 62),Z4472⟩,⟨⟨Z864,(R Z5452 u91 91),Z864,Z864⟩,⟨(R Z2079 u120 120),(R Z7357 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3428,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R u71 Z1163 71),(R Z5655 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2390 126),(R Z7761 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3737,(R (R Z4958 u91 91) u109 109)⟩⟩,⟨⟨⟨Z296,(R (R Z5115 u20 20) u84 84),Z296,Z296⟩,⟨Z1724,Z6245,Z1724,Z1724⟩,Z2735,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z620,(R Z5228 u93 93),Z620,Z620⟩,⟨Z1924,(R Z6995 u28 28),Z1924,Z1924⟩,(R u108 Z3117 108),(R Z4607 u117 117)⟩,⟨⟨Z1023,(R Z5488 u91 91),Z1023,Z1023⟩,⟨(R u108 Z2175 108),Z7559,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3521,(R (R Z4851 u76 76) u109 109)⟩,⟨⟨(R Z1229 u84 84),(R (R Z5683 u109 109) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2450 u109 109) u127 127),Z3782,Z4991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20036 ok20036)
