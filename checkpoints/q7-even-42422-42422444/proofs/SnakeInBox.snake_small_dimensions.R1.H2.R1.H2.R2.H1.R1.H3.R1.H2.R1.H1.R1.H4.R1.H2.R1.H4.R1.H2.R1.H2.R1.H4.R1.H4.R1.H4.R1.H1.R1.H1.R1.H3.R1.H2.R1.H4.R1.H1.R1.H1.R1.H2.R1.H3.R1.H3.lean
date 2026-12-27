import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502524000) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 8486529194683838267446) (lf 1400875) (lf 1400875)) (node (lf 69825364451415) (lf 1130514568150859812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539291) (lf 855785094336987158) (lf 3539291) (lf 3539291))) (node (node (lf 94568470126730) (lf 1026906483658948636) (lf 94568470126730) (lf 94568470126730)) (node (lf 1581233) (lf 8412670166292385923136) (lf 1581233) (lf 1581233)) (node (lf 876645) (lf 720652908340805640) (lf 876645) (lf 876645)) (node (lf 85768349646859) (lf 101166479114282) (lf 85768349646859) (lf 85768349646859))) (node (node (lf 2214780937) (lf 8412670155297269645356) (lf 2214780937) (lf 2214780937)) (node (lf 12684992669) (lf 981902374967394390) (lf 12684992669) (lf 12684992669)) (node (lf 206716307161192) (lf 4698177544) (lf 206716307161192) (lf 206716307161192)) (lf 98965107228724)) (node (node (lf 6510092321) (lf 8412670159695316156468) (lf 6510092321) (lf 6510092321)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 3195173) (lf 8781559983183671934988) (lf 3195173) (lf 3195173)) (lf 105559559241739))) (node (node (node (lf 1138823) (lf 126452293746699) (lf 1138823) (lf 1138823)) (node (lf 3288703019) (lf 105560230330426) (lf 3288703019) (lf 3288703019)) (node (lf 6913040483) (lf 138000118366250) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 6272631660065350516762) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 1026906484061798428) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 8486529200181396406336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17248936113) (lf 765694402843820040) (lf 17248936113) (lf 17248936113)) (node (lf 819749699509993516) (lf 909831583300108350) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 119857237680266) (lf 9150611975841031946284) (lf 119857237680266) (lf 119857237680266)) (node (lf 105565935550638) (lf 1117012562409242714) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153058959936684220) (lf 7453151215494289850380) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 100062001020939)) (node (node (lf 11476983971) (lf 98963160825908) (lf 11476983971) (lf 11476983971)) (node (lf 186922681647172) (lf 134700107366420) (lf 186922681647172) (lf 186922681647172)) (node (lf 3375413) (lf 6493947549655459119124) (lf 3375413) (lf 3375413)) (lf 9329000524))) (node (node (node (lf 2483134469) (lf 6715425576528734748700) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1026938369496236090) (lf 3288719399) (lf 3288719399)) (node (lf 57731139018789) (lf 134702926594110) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359103) (lf 8191102054232423186464) (lf 3359103) (lf 3359103))) (node (node (lf 1220629) (lf 7084369473998944649260) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1026940568519524428) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023635) (lf 747685501624123400) (lf 2023635) (lf 2023635)) (lf 1116987274916986924)) (node (node (lf 103914386186381) (lf 819754095341912116) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 136347898544234) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 3514795) (lf 8191048000041778364428) (lf 3514795) (lf 3514795)) (lf 5100748811)) (node (node (lf 12148121765) (lf 1035927976698921014) (lf 12148121765) (lf 12148121765)) (node (lf 16577650839) (lf 1130491477735243802) (lf 16577650839) (lf 16577650839)) (node (lf 3244351) (lf 747678908983590932) (lf 3244351) (lf 3244351)) (lf 981902372551442443))) (node (node (node (lf 352267) (lf 819740902544556060) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1117018059967332410) (lf 12819226791) (lf 12819226791)) (node (lf 135805726941351) (lf 1130534361105285182) (lf 135805726941351) (lf 135805726941351)) (node (lf 85770967138332) (lf 7010555471708161441828) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 7822230220957683957892) (lf 864785691555921964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 8043744303011894837332) (lf 12953526453) (lf 12953526453)) (node (lf 8121147479) (lf 792726996127137800) (lf 8121147479) (lf 8121147479)) (lf 954862082686615563)) (node (node (lf 4228128799) (lf 864790090944610356) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 16442228744) (lf 50032947060803) (lf 50032947060803)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223)) (lf 136348502523962)) (node (node (lf 10847144912193109417990) (lf 8043735279319965663286) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410684874907) (lf 1130496975696117792) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 720658408449245206) (lf 3244363) (lf 3244363)) (lf 119853881704459)))) (node (node (node (node (lf 155659) (lf 8456503307) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 1035927976967716918) (lf 58827831861283) (lf 58827831861283)) (node (lf 105784551419033653416149022) (lf 1130500274633703462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408225) (lf 855766397270605846) (lf 3408225) (lf 3408225))) (node (node (lf 253963) (lf 8043735265026314502172) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 8043744292016778559552) (lf 3557187603) (lf 3557187603)) (node (lf 827437) (lf 909804095508938760) (lf 827437) (lf 827437)) (node (lf 85769020735499) (lf 909820590197129258) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 153933775552520) (lf 963864885371519020) (lf 153933775552520) (lf 153933775552520)) (node (lf 35738356211759) (lf 1026938371241181270) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712130745) (lf 999910174259494920) (lf 16712130745) (lf 16712130745)) (lf 100059450884107)) (node (node (lf 12886220956) (lf 8043744285419708792884) (lf 12886220956) (lf 12886220956)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711)) (lf 105560230330379))) (node (node (node (lf 1204363) (lf 9060728938) (lf 1204363) (lf 1204363)) (node (lf 3288703013) (lf 119852807847994) (lf 3288703013) (lf 3288703013)) (node (lf 7181459523) (lf 134702523875376) (lf 7181459523) (lf 7181459523)) (node (lf 3391859) (lf 7010528444612839030810) (lf 3391859) (lf 3391859))) (node (node (lf 1204243) (lf 1116978477548781596) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1035933475868033088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 974931) (lf 82467935666184) (lf 974931) (lf 974931)) (node (lf 864785690750451723) (lf 111055641034820) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 18143888236565) (lf 1035922480751755308) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 1117018059967332448) (lf 175926223028272) (lf 175926223028272)) (node (lf 1720444884563509310) (lf 5903633720499123699724) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1035927979182309430)) (node (node (lf 15235113123) (lf 1026919678201331764) (lf 15235113123) (lf 15235113123)) (node (lf 14832803989) (lf 1130491477466808342) (lf 14832803989) (lf 14832803989)) (node (lf 3522869) (lf 6051252713483388846100) (lf 3522869) (lf 3522869)) (lf 963886877550231636))) (node (node (node (lf 11074183301) (lf 7822230220953321111580) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1026940568519524410) (lf 4228243499) (lf 4228243499)) (node (lf 134155788370084) (lf 134705074077790) (lf 134155788370084) (lf 134155788370084)) (node (lf 3506559) (lf 792721502327144480) (lf 3506559) (lf 3506559))) (node (node (lf 5704687637) (lf 8486322023603420708908) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 7114326092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056371) (lf 87965628104712) (lf 2056371) (lf 2056371)) (lf 94567329153068)) (node (node (lf 103914654638221) (lf 954862082686664756) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 137999044263944) (lf 1597507) (lf 1597507)) (node (lf 3211529) (lf 828750301761896460) (lf 3211529) (lf 3211529)) (lf 117653516009483)) (node (node (lf 15369412773) (lf 7896071254737473241142) (lf 15369412773) (lf 15369412773)) (node (lf 2040023) (lf 1103478676064174106) (lf 2040023) (lf 2040023)) (node (lf 3408193) (lf 101165002719252) (lf 3408193) (lf 3408193)) (lf 1035945571099918422))) (node (node (node (lf 1400971) (lf 85768349892636) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 136347495776314) (lf 35737416622125) (lf 35737416622125)) (node (lf 135255434215590) (lf 138002265882694) (lf 135255434215590) (lf 135255434215590)) (node (lf 864776894657298443) (lf 1071946878650204196) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 5838659603) (lf 8486367059599694495788) (lf 5838659603) (lf 5838659603)) (node (lf 1116998273120780468) (lf 8412697198885266473044) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523800631) (lf 909820588183601160) (lf 8523800631) (lf 8523800631)) (lf 963869285632622644)) (node (node (lf 6375596059) (lf 9150449850652492824628) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 134705073340424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3375385) (lf 7010555458514021908492) (lf 3375385) (lf 3375385)) (lf 8456192011)) (node (node (lf 15503646887) (lf 8043744286519220420662) (lf 15503646887) (lf 15503646887)) (node (lf 9224362949183415074970) (lf 138001058627616) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375445) (lf 738672809240461334) (lf 3375445) (lf 3375445)) (lf 1117012563684425818)))) (node (node (node (node (lf 548883) (lf 1117018061242564708) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 1116992771602710582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827034) (lf 1130514568285077542) (lf 1827034) (lf 1827034)) (node (lf 3539297) (lf 82470351978518) (lf 3539297) (lf 3539297))) (node (node (lf 647199) (lf 963856089278496796) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 963875881829974080) (lf 12282405043) (lf 12282405043)) (node (lf 69826438324327) (lf 792714901499052040) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116978478823964700) (lf 909823886718713904) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 50031738724379) (lf 8486484153190006341676) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 119853881753690) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (lf 864791193341919286)) (node (node (lf 2885984291) (lf 963869284760207412) (lf 2885984291) (lf 2885984291)) (node (lf 5839151123) (lf 1130494775867523092) (lf 5839151123) (lf 5839151123)) (node (lf 3195179) (lf 7010438369321756573716) (lf 3195179) (lf 3195179)) (lf 105562176995392))) (node (node (node (lf 1597587) (lf 136347898544139) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 7114162234) (lf 97318390243469) (lf 97318390243469)) (node (lf 15504007363) (lf 134701986119728) (lf 15504007363) (lf 15504007363)) (node (lf 3424633) (lf 7453340374375221149722) (lf 3424633) (lf 3424633))) (node (node (lf 10403094675) (lf 810742496027377708) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 116554675683404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1666396739890462770) (lf 82470351585288) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567328743468) (lf 122052770775110) (lf 94567328743468) (lf 94567328743468))) (node (node (lf 10477894764999764770828) (lf 819754092120686644) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 8456585312) (lf 106115691389105) (lf 106115691389105)) (node (lf 3162371) (lf 8781325796003048243212) (lf 3162371) (lf 3162371)) (lf 1116992772206690358)) (node (node (lf 55528894275589) (lf 98964503085108) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834326425623) (lf 1130496975025029142) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522871) (lf 828750302298767380) (lf 3522871) (lf 3522871)) (lf 116557293027412))) (node (node (node (lf 319495) (lf 810733701947621404) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 119855223881786) (lf 7449600047) (lf 7449600047)) (node (lf 61029942616135) (lf 134702925643838) (lf 61029942616135) (lf 61029942616135)) (node (lf 774704906874748956) (lf 101165808025632) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 117110136283283) (lf 864785690750566444) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 125351439925324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224480056518695862450) (lf 90164651393032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 98965106671668)) (node (node (lf 6936696433977169445004) (lf 1035926877187293236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 124258908455107) (lf 134701314785288) (lf 124258908455107) (lf 124258908455107)) (node (lf 3178765) (lf 7010501415318493364236) (lf 3178765) (lf 3178765)) (lf 119856096297018)) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232909905947) (lf 137999044608026) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567)) (lf 117656804900950))) (node (node (node (lf 42333143965709) (lf 7822284264148849655836) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369129474381430800) (lf 981890277923455040) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 197919140266084) (lf 138002266128458) (lf 197919140266084) (lf 197919140266084)) (node (lf 954848892238331932) (lf 999900283486847014) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 84023517546408279781031942) (lf 963864884029259820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 116555346870356) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16712130791) (lf 104465953177608) (lf 16712130791) (lf 16712130791)) (lf 1026919677798285319)) (node (node (lf 1318945) (lf 981883680853688372) (lf 1318945) (lf 1318945)) (node (lf 14631395466) (lf 1130484879725854732) (lf 14631395466) (lf 14631395466)) (node (lf 3244315) (lf 855760899712466956) (lf 3244315) (lf 3244315)) (lf 954868679756480523)) (node (node (lf 12416508069) (lf 963870384271835190) (lf 12416508069) (lf 12416508069)) (node (lf 14832803997) (lf 1103503965234642976) (lf 14832803997) (lf 14832803997)) (node (lf 3539285) (lf 747680006079299606) (lf 3539285) (lf 3539285)) (lf 125351037239303)))) (node (node (node (node (lf 1138821) (lf 126453166194790) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 981890277923356730) (lf 95668988559498) (lf 95668988559498)) (node (lf 193520556818464) (lf 1130500274902138922) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342697) (lf 828750302701420570) (lf 3342697) (lf 3342697))) (node (node (lf 1433735) (lf 981870489130188828) (lf 1433735) (lf 1433735)) (node (lf 819754100241744018) (lf 1026926274868412480) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 13503516619794991923246) (lf 81370839941128) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810742494416699403) (lf 111063023042630) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 85232590957989897477251082) (lf 1026915279752134700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 9150612001129799385178) (lf 106115691372719) (lf 106115691372719)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533)) (lf 963870384875814966)) (node (node (lf 11208532131) (lf 9150566944242804670516) (lf 11208532131) (lf 11208532131)) (node (lf 14698602707) (lf 138001058529300) (lf 14698602707) (lf 14698602707)) (node (lf 3178801) (lf 5903651739295679725588) (lf 3178801) (lf 3178801)) (lf 119852807847947))) (node (node (node (lf 1409359877) (lf 774704902915325980) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 1035944469373550650) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57731139264549) (lf 1103503966308384816) (lf 57731139264549) (lf 57731139264549)) (node (lf 3539321) (lf 6494001599448057430048) (lf 3539321) (lf 3539321))) (node (node (lf 12013723795) (lf 8412526040109193527340) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 116556688949324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2007251) (lf 855768595756695560) (lf 2007251) (lf 2007251)) (lf 94564442800139)) (node (node (lf 1279039888305586188) (lf 7896026217641687826484) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 1117018059967381604) (lf 106115288670369) (lf 106115288670369)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619)) (lf 100064887291958)) (node (node (lf 15369281699) (lf 963870381587251254) (lf 15369281699) (lf 15369281699)) (node (lf 12618104422856248573974) (lf 137998776188950) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3473723) (lf 8191075026037589147668) (lf 3473723) (lf 3473723)) (lf 1117009265149542484))) (node (node (node (lf 1188959098322862084) (lf 819740899189112860) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 136347495694394) (lf 16040468655) (lf 16040468655)) (node (lf 56631493189671) (lf 1103503967247908926) (lf 56631493189671) (lf 56631493189671)) (node (lf 810733698323546123) (lf 999887084515262496) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 810733704834072708) (lf 1026915279751823404) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 126452293746764) (lf 136901614297269) (lf 136901614297269)) (node (lf 2007221) (lf 101166210138120) (lf 2007221) (lf 2007221)) (lf 864790088797028363)) (node (node (lf 8117414155484147122316) (lf 864790089602433076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 138000520839176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3211535) (lf 6494019602851450667020) (lf 3211535) (lf 3211535)) (lf 7114014727)) (node (node (lf 56628540137507) (lf 981884780365316150) (lf 56628540137507) (lf 56628540137507)) (node (lf 1558297154224209946) (lf 137999044902938) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260743) (lf 6125039690877872898070) (lf 3260743) (lf 3260743)) (lf 119855827910746))) (node (node (node (lf 81000834017446539126980612) (lf 864776897476165660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 105560230428736) (lf 12953460911) (lf 12953460911)) (node (lf 7449960491) (lf 138004682096744) (lf 7449960491) (lf 7449960491)) (node (lf 981870486713761803) (lf 7010555475006696325162) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 963870385950048390) (lf 1035922479140929580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 1035944470984310868) (lf 12953559213) (lf 12953559213)) (node (lf 16577781943) (lf 104458302767112) (lf 16577781943) (lf 16577781943)) (lf 98965375500340)) (node (node (lf 6509830173) (lf 1116991671688069172) (lf 6509830173) (lf 6509830173)) (node (lf 5167996941) (lf 1130496974353940492) (lf 5167996941) (lf 5167996941)) (node (lf 3391773) (lf 909804095509413900) (lf 3391773) (lf 3391773)) (lf 963875882702389312)) (node (node (lf 11812520100) (lf 981884782781349942) (lf 11812520100) (lf 11812520100)) (node (lf 53332690001999) (lf 1130496975964553252) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359067) (lf 765694404723032086) (lf 3359067) (lf 3359067)) (lf 126452897726560))))) (node (node (node (node (node (lf 155653) (lf 136347495694347) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 1026920777712959542) (lf 32438747504683) (lf 32438747504683)) (node (lf 69825364451407) (lf 1130525563267301412) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277151) (lf 101165136658454) (lf 3277151) (lf 3277151))) (node (node (lf 253969) (lf 85769021128732) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 8486457142587358347328) (lf 1466419) (lf 1466419)) (node (lf 876621) (lf 765688905285599240) (lf 876621) (lf 876621)) (node (lf 1026906486007955484) (lf 855777392386883626) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 2214764553) (lf 954857686116761644) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 1026938369496318038) (lf 1564735) (lf 1564735)) (node (lf 206716307161192) (lf 111055641034760) (lf 206716307161192) (lf 206716307161192)) (lf 98964502642699)) (node (node (lf 53330676293649) (lf 954862084163272756) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449731143) (lf 134699570216972) (lf 7449731143) (lf 7449731143)) (node (lf 3162407) (lf 8781650055176219508748) (lf 3162407) (lf 3162407)) (lf 1026926274868150283))) (node (node (node (lf 1204359) (lf 136348502524010) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1116998268757737530) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 6493992588950267789338) (lf 3309935) (lf 3309935))) (node (node (lf 2214731785) (lf 9150611967044938924060) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 1026926275271098432) (lf 169328347742228) (lf 169328347742228)) (node (lf 1958065) (lf 792716001010696200) (lf 1958065) (lf 1958065)) (node (lf 94561892663307) (lf 104460584534078) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 981870491076804746) (lf 1026915281496997932) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819284142) (lf 119855224012890) (lf 12819284142) (lf 12819284142)) (node (lf 69826438225983) (lf 8191020978444014092300) (lf 69826438225983) (lf 69826438225983)) (lf 1026920779659116598)) (node (node (lf 12013854883) (lf 1116991671688233012) (lf 12013854883) (lf 12013854883)) (node (lf 186922681647124) (lf 137998642249748) (lf 186922681647124) (lf 186922681647124)) (node (lf 3391797) (lf 7010456383720266088468) (lf 3391797) (lf 3391797)) (lf 136347495530507))) (node (node (node (lf 2483200005) (lf 810733698726395932) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 117654858416186) (lf 4228259887) (lf 4228259887)) (node (lf 6778560549) (lf 138001461477438) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 747685506053357600) (lf 3383707) (lf 3383707))) (node (node (lf 3556941843) (lf 819749695282135084) (lf 3556941843) (lf 3556941843)) (node (lf 101717107859607) (lf 1117012562409111628) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023603) (lf 765699900402040840) (lf 2023603) (lf 2023603)) (lf 94566456066055)) (node (node (lf 121506572230797) (lf 819754096684089396) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595480224) (lf 137998104625160) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567)) (lf 116553870163979)) (node (node (lf 11611185285) (lf 100062672142390) (lf 11611185285) (lf 11611185285)) (node (lf 1108007568553951382) (lf 1130493676758532122) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3309887) (lf 828755799856988180) (lf 3309887) (lf 3309887)) (lf 117656804655190))) (node (node (node (lf 614411) (lf 864776894657544220) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 125352782102586) (lf 16040452263) (lf 16040452263)) (node (lf 135255904018658) (lf 16442245188) (lf 135255904018658) (lf 135255904018658)) (node (lf 85765799510027) (lf 101166076182564) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 954862087519248516) (lf 7896071249239915102252) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 963886874932985940) (lf 136902151184565) (lf 136902151184565)) (node (lf 8121147447) (lf 855777391849848840) (lf 8121147447) (lf 8121147447)) (lf 954862086377865268)) (node (node (lf 6375612447) (lf 8412580087702768582708) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 16442245128) (lf 58829979623499) (lf 58829979623499)) (node (lf 3227927) (lf 8191120057635816423436) (lf 3227927) (lf 3227927)) (lf 136347495383051)) (node (node (lf 88859811120685952352403462) (lf 954863183003811894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9224371956933029675210) (lf 1103478676466827296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260747) (lf 8191075027137100775446) (lf 3260747) (lf 3260747)) (lf 119856096428122)))) (node (node (node (node (lf 286731) (lf 1035953267949748324) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1035927978309894198) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105785658223678075989245982) (lf 1103486373450989606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440993) (lf 8191210135125922136086) (lf 3440993) (lf 3440993))) (node (node (lf 385035) (lf 8412670146501176623132) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 8412679173491640680512) (lf 3959873587) (lf 3959873587)) (node (lf 630829) (lf 999876089398525960) (lf 630829) (lf 630829)) (node (lf 85771235967004) (lf 855785096081817648) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 153933775536136) (lf 963864886713696300) (lf 153933775536136) (lf 153933775536136)) (node (lf 69823350956087) (lf 1035945570495938646) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153058410315284664) (lf 5534689831825006821388) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 100064886734902)) (node (node (lf 1573025) (lf 963869282746941492) (lf 1573025) (lf 1573025)) (node (lf 6107603027) (lf 1130485979774369812) (lf 6107603027) (lf 6107603027)) (node (lf 3309863) (lf 6272568606372032331796) (lf 3309863) (lf 3309863)) (lf 105562445267008))) (node (node (node (lf 1335435) (lf 8456585227) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 6443073594) (lf 3020201997) (lf 3020201997)) (node (lf 15504023779) (lf 138001058758704) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 792718201510559770) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 85770363551772) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1116998268758081600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974899) (lf 82468069883912) (lf 974899) (lf 974899)) (node (lf 864785695783780396) (lf 130849266253892) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 18143888236557) (lf 1116987273641803820) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 125352782102624) (lf 175926223028256) (lf 175926223028256)) (node (lf 2105593) (lf 6272568601973985820684) (lf 2105593) (lf 2105593)) (lf 100064618692662)) (node (node (lf 1351717) (lf 1026919679543509044) (lf 1351717) (lf 1351717)) (node (lf 1098999269653364884) (lf 1130493676490096662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3359031) (lf 6125039689778361270292) (lf 3359031) (lf 3359031)) (lf 963886874261880843))) (node (node (node (lf 1105927) (lf 8043591149838238384156) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1035947767908483130) (lf 7449468971) (lf 7449468971)) (node (lf 134155788370084) (lf 138003608961118) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539327) (lf 855785095008075808) (lf 3539327) (lf 3539327))) (node (node (lf 46732801187861) (lf 819749697295401004) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 136347495694412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859795) (lf 999887084514967560) (lf 1859795) (lf 1859795)) (lf 819754097288069172)) (node (node (lf 121506840682637) (lf 981883680853540916) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 134700912082952) (lf 4765294659) (lf 4765294659)) (node (lf 3227913) (lf 7010483400919983849484) (lf 3227913) (lf 3227913)) (lf 117657073008698)) (node (node (lf 15369281669) (lf 8043645207327418089526) (lf 15369281669) (lf 15369281669)) (node (lf 2040021) (lf 1130500273828397082) (lf 2040021) (lf 2040021)) (node (lf 3440961) (lf 855765297758978068) (lf 3440961) (lf 3440961)) (lf 1035945568885194763))) (node (node (node (lf 1663115) (lf 1026906483658801180) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 8456585274) (lf 35737416605713) (lf 35737416605713)) (node (lf 135255904018598) (lf 138003608223814) (lf 135255904018598) (lf 135255904018598)) (node (lf 864776899690758172) (lf 6494019617145101828134) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 3691241495) (lf 864785693569187884) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 9150566961834990714964) (lf 34638576115755) (lf 34638576115755)) (node (lf 7986798679) (lf 999892582073188360) (lf 7986798679) (lf 7986798679)) (lf 981883680853491723)) (node (node (lf 4228112407) (lf 864790092957876276) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 138003608223752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3408153) (lf 101164465569804) (lf 3408153) (lf 3408153)) (lf 9329164346)) (node (node (lf 127005875364007) (lf 8412679167994082541622) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224371956382669815962) (lf 1130507970812559392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391829) (lf 6494001593950499291158) (lf 3391829) (lf 3391829)) (lf 119855828156506)))) (node (node (node (node (lf 548899) (lf 125353386295396) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 105558217064506) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827030) (lf 1130525563401519142) (lf 1827030) (lf 1827030)) (node (lf 3391845) (lf 1071939182068809750) (lf 3391845) (lf 3391845))) (node (node (lf 647215) (lf 981870487116922908) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 981890278326222912) (lf 12148170899) (lf 12148170899)) (node (lf 69826438324271) (lf 101165002031112) (lf 69826438324271) (lf 69826438324271)) (node (lf 85770967695388) (lf 1071953475719970864) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 50031738740763) (lf 981879283881033772) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 1117012562409160794) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381)) (lf 100064618446902)) (node (node (lf 3422855203) (lf 981883681256456244) (lf 3422855203) (lf 3422855203)) (node (lf 14698586323) (lf 1130496974890811412) (lf 14698586323) (lf 14698586323)) (node (lf 3244331) (lf 675621312663830548) (lf 3244331) (lf 3244331)) (lf 105561572507659))) (node (node (node (lf 1597603) (lf 136348771008632) (lf 1597603) (lf 1597603)) (node (lf 846773498580123812) (lf 136347495530554) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15504007331) (lf 134701986136112) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 7822230229749414133804) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1026937269984591948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023669) (lf 747682203089190920) (lf 2023669) (lf 2023669)) (node (lf 954857688331354156) (lf 1071978764487606342) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 1279039888305635348) (lf 7084369478396991160372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389089) (lf 136347898544224) (lf 106115691389089) (lf 106115691389089)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075)) (lf 1116992772475125814)) (node (node (lf 10773132750418740527108) (lf 1116991672091082804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 52232641372183) (lf 1130500273559961622) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035)) (lf 1035944471588290644))) (node (node (node (lf 581639) (lf 9150395794262824747036) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 125351037239354) (lf 11879702699) (lf 11879702699)) (node (lf 61029942616103) (lf 134702925660222) (lf 61029942616103) (lf 61029942616103)) (node (lf 774704900767711243) (lf 855771894828744736) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 99516339626117) (lf 94563100737580) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1117018059967332428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040053) (lf 909817289648668680) (lf 2040053) (lf 2040053)) (lf 98959939239947)) (node (node (lf 8117288054694580748428) (lf 98963160514612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042086981) (lf 137999849668616) (lf 55531042086981) (lf 55531042086981)) (node (lf 3195149) (lf 6272640659568023879692) (lf 3195149) (lf 3195149)) (lf 9060483130)) (node (node (lf 125906229436549) (lf 864791191127326774) (lf 125906229436549) (lf 125906229436549)) (node (lf 52232909840411) (lf 137999044624410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 7010456384819777716246) (lf 3162439) (lf 3162439)) (lf 117656200593419))) (node (node (node (lf 42333143932933) (lf 7896071240443822080028) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702701) (lf 105559559340096) (lf 11879702701) (lf 11879702701)) (node (lf 197920146923620) (lf 1130534361910591562) (lf 197920146923620) (lf 197920146923620)) (node (lf 963856091224653852) (lf 909818389160575014) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 118209782145171) (lf 981879282807177260) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 116556689047636) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16712130775) (lf 12348604424) (lf 16712130775) (lf 16712130775)) (lf 1026919680147488820)) (node (node (lf 4362346527) (lf 98962489573428) (lf 4362346527) (lf 4362346527)) (node (lf 119860392116362) (lf 1130488178260787212) (lf 119860392116362) (lf 119860392116362)) (node (lf 3277083) (lf 7453340366678639755276) (lf 3277083) (lf 3277083)) (lf 954868683447631936)) (node (node (lf 12416589991) (lf 981884780768084022) (lf 12416589991) (lf 12416589991)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 747680006213517334) (lf 3359063) (lf 3359063)) (lf 125353386082400)))) (node (node (node (node (lf 1204357) (lf 1117019160485757030) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 105559559241786) (lf 1417261) (lf 1417261)) (node (lf 193520556818464) (lf 138001058709546) (lf 193520556818464) (lf 193520556818464)) (node (lf 3441003) (lf 7010483408616565243930) (lf 3441003) (lf 3441003))) (node (node (lf 11678072966) (lf 1026906483659112476) (lf 11678072966) (lf 11678072966)) (node (lf 1482805) (lf 1035933474257371200) (lf 1482805) (lf 1482805)) (node (lf 13503584176538449985582) (lf 693636807732150280) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 810742500255236140) (lf 122058139484230) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 85232590957989897410068490) (lf 94565114314796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1026940570264436826) (lf 105565935550638) (lf 105565935550638)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261)) (lf 963870385144250422)) (node (node (lf 11476967587) (lf 981883683269722164) (lf 11476967587) (lf 11476967587)) (node (lf 14430134467) (lf 1130507970007253012) (lf 14430134467) (lf 14430134467)) (node (lf 3211569) (lf 6051225691885624573972) (lf 3211569) (lf 3211569)) (lf 125351037075467))) (node (node (node (lf 2483101701) (lf 7822194192156302082076) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 116555346772026) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 55531981545509) (lf 1130525564072607792) (lf 55531981545509) (lf 55531981545509)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 810742498040643628) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 981902372551442508) (lf 101717107957911) (lf 101717107957911)) (node (lf 2007219) (lf 84667093172232) (lf 2007219) (lf 2007219)) (lf 1026915282369413164)) (node (node (lf 88521223397525) (lf 8043600170231632674868) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 125352782151780) (lf 141300197695649) (lf 141300197695649)) (node (lf 3293443) (lf 7010456379322219577356) (lf 3293443) (lf 3293443)) (lf 105562176487482)) (node (node (lf 99517413499043) (lf 981884780365168694) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134423) (lf 1130514567211335702) (lf 14430134423) (lf 14430134423)) (node (lf 3506491) (lf 720657311219318804) (lf 3506491) (lf 3506491)) (lf 116557293273172))) (node (node (node (lf 1138699) (lf 8043600157037493141532) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 8456503354) (lf 11745452199) (lf 11745452199)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231)) (node (lf 810733704162213916) (lf 909815090625691680) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 954848892909928580) (lf 1035922479140782124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 136347495776332) (lf 12953526455) (lf 12953526455)) (node (lf 2023543) (lf 855775192826560520) (lf 2023543) (lf 2023543)) (lf 864790093830291508)) (node (node (lf 8117414157133615890572) (lf 7822284277342989189172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504384708614) (lf 16845832200) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303)) (lf 9060565050)) (node (node (lf 10846928735012479320070) (lf 1026920777310109750) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1558295504352788506) (lf 1130534358689366042) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293511) (lf 6272613643467817746454) (lf 3293511) (lf 3293511)) (lf 119853210615819))) (node (node (node (lf 774704907278172292) (lf 864776898818342940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460909) (lf 1116998268757835840) (lf 12953460909) (lf 12953460909)) (node (lf 7181262891) (lf 666609712007053320) (lf 7181262891) (lf 7181262891)) (node (lf 981870490002604060) (lf 792726997603581994) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 117659959222406) (lf 94565114150956) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559197) (lf 116556689129556) (lf 12953559197) (lf 12953559197)) (node (lf 16577650871) (lf 909831583300042760) (lf 16577650871) (lf 16577650871)) (lf 1116991672695062580)) (node (node (lf 53330676293661) (lf 98964502839348) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302214727) (lf 1103478675124649996) (lf 5302214727) (lf 5302214727)) (node (lf 3440925) (lf 999876089399001100) (lf 3440925) (lf 3440925)) (lf 981890280943468608)) (node (node (lf 12349391012) (lf 1026920777310273590) (lf 12349391012) (lf 12349391012)) (node (lf 69825498701911) (lf 1130500274499485732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391835) (lf 7453250300183650320406) (lf 3391835) (lf 3391835)) (lf 9060565088))))) (node (node (node (node (node (lf 286725) (lf 136348770959456) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 9150611981338590085174) (lf 58827831877675) (lf 58827831877675)) (node (lf 69825364418639) (lf 1130534359360454692) (lf 69825364418639) (lf 69825364418639)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 1116978477548535836) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 954868681233039424) (lf 3691421747) (lf 3691421747)) (node (lf 876589) (lf 855760899175186440) (lf 876589) (lf 876589)) (node (lf 1026906483658555403) (lf 909820588183830570) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 153933775552532) (lf 8043744281021662281772) (lf 153933775552532) (lf 153933775552532)) (node (lf 35738356244535) (lf 117654858498134) (lf 35738356244535) (lf 35738356244535)) (node (lf 25233924214) (lf 122052099489800) (lf 25233924214) (lf 25233924214)) (lf 98965375664180)) (node (node (lf 12886220956) (lf 9150539922645040398388) (lf 12886220956) (lf 12886220956)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 3211559) (lf 5682272796012252938260) (lf 3211559) (lf 3211559)) (lf 1035933476472012864))) (node (node (node (lf 1335431) (lf 136347495776267) (lf 1335431) (lf 1335431)) (node (lf 3020251149) (lf 105561572507706) (lf 3020251149) (lf 3020251149)) (node (lf 6778806307) (lf 1130525563669954602) (lf 6778806307) (lf 6778806307)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 1026906485403975708) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 9150611986836148224064) (lf 101716973625493) (lf 101716973625493)) (node (lf 2105521) (lf 101165136265224) (lf 2105521) (lf 2105521)) (node (lf 94567328596012) (lf 1071961172301365310) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 119857170497674) (lf 1035922479409578028) (lf 119857170497674) (lf 119857170497674)) (node (lf 1581121) (lf 1035953265466703968) (lf 1581121) (lf 1581121)) (node (lf 1720444884563640414) (lf 666609717644263436) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026920777309929483)) (node (node (lf 15235080355) (lf 98964503003188) (lf 15235080355) (lf 15235080355)) (node (lf 1531270608053633044) (lf 1130534358286712852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3424565) (lf 693635711173345300) (lf 3424565) (lf 3424565)) (lf 136348770959436))) (node (node (node (lf 10000375941) (lf 7084360458003596869660) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 117656200593466) (lf 7449485359) (lf 7449485359)) (node (lf 13134550210374361710628) (lf 16443179078) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408255) (lf 765699902281170976) (lf 3408255) (lf 3408255))) (node (node (lf 3557007381) (lf 8043600165833586163756) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 119855223881804) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056419) (lf 792721498568917000) (lf 2056419) (lf 2056419)) (lf 94567060717612)) (node (node (lf 88521223348365) (lf 864790088797077556) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 137998641561608) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707)) (lf 116557561364538)) (node (node (lf 15369347237) (lf 1116992771199549494) (lf 15369347237) (lf 15369347237)) (node (lf 1761493) (lf 1130494776270176282) (lf 1761493) (lf 1761493)) (node (lf 3350935) (lf 855785094202769428) (lf 3350935) (lf 3350935)) (lf 117654187327499))) (node (node (node (lf 1155211) (lf 85767007715356) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 126450951569466) (lf 16040583343) (lf 16040583343)) (node (lf 1108016365720846502) (lf 134705073340484) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771235573788) (lf 855774093852000292) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1237015) (lf 864785692898099244) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8412679184486756958292) (lf 16711622837) (lf 16711622837)) (node (lf 8523800679) (lf 93463052107784) (lf 8523800679) (lf 8523800679)) (lf 963869285364187188)) (node (node (lf 2080595991) (lf 8486367063997741006900) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 16844898312) (lf 58829979639883) (lf 58829979639883)) (node (lf 3277079) (lf 765688909446594572) (lf 3277079) (lf 3277079)) (lf 136348770959418)) (node (node (lf 12282355879) (lf 8412670160794827784246) (lf 12282355879) (lf 12282355879)) (node (lf 9224371956933029675162) (lf 1130500274231050272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293515) (lf 720658410730946582) (lf 3293515) (lf 3293515)) (lf 1117012563415990362)))) (node (node (node (node (lf 548875) (lf 1117018060974129252) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1116992771199942710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967062742) (lf 1130507971215212582) (lf 14967062742) (lf 14967062742)) (node (lf 3490145) (lf 909809593067552790) (lf 3490145) (lf 3490145))) (node (node (lf 647179) (lf 954848890023739420) (lf 647179) (lf 647179)) (node (lf 3959840803) (lf 963875880487796800) (lf 3959840803) (lf 3959840803)) (node (lf 1639368545190641708) (lf 693635708220506120) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 1116978478555529244) (lf 101166881488944) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 1269787) (lf 981879283209945132) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 117656200757334) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411)) (lf 864791193073483830)) (node (node (lf 1335331) (lf 8412679166894570913844) (lf 1335331) (lf 1335331)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 3326247) (lf 6493929535256949604372) (lf 3326247) (lf 3326247)) (lf 1116998269764829248))) (node (node (node (lf 1597579) (lf 9329164394) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 125351037075514) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369789635) (lf 1103486374122078256) (lf 15369789635) (lf 15369789635)) (node (lf 3375481) (lf 909828290133966874) (lf 3375481) (lf 3375481))) (node (node (lf 1812127763) (lf 810742494819418156) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 105561572851776) (lf 1499191) (lf 1499191)) (node (lf 811059) (lf 909809593067159560) (lf 811059) (lf 811059)) (node (lf 94563100622855) (lf 999910174259494982) (lf 94563100622855) (lf 94563100622855))) (node (node (lf 15944730714125) (lf 94566456573996) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 126452293746784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17249018049) (lf 675616914617319436) (lf 17249018049) (lf 17249018049)) (lf 100062672109579)) (node (node (lf 55528894275619) (lf 1035926878798266420) (lf 55528894275619) (lf 55528894275619)) (node (lf 1761367) (lf 1103473178237517846) (lf 1761367) (lf 1761367)) (node (lf 3408183) (lf 6272613642368306118676) (lf 3408183) (lf 3408183)) (lf 981901276059746388))) (node (node (node (lf 73735) (lf 810733701276532764) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 119853881704506) (lf 4228243495) (lf 4228243495)) (node (lf 16376438948) (lf 16443179112) (lf 16376438948) (lf 16376438948)) (node (lf 9060483083) (lf 101165807747104) (lf 9060483083) (lf 9060483083))) (node (node (lf 99516339626131) (lf 9150404810258172526636) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 8456503372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859763) (lf 87967909806088) (lf 1859763) (lf 1859763)) (lf 819754091852234763)) (node (node (lf 103914386137229) (lf 98962489425972) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 137999446966280) (lf 5033746499) (lf 5033746499)) (node (lf 3293449) (lf 720652910891106316) (lf 3293449) (lf 3293449)) (lf 119855827861562)) (node (node (lf 99517413499013) (lf 864791190456238134) (lf 99517413499013) (lf 99517413499013)) (node (lf 16644751572) (lf 138001058578458) (lf 16644751572) (lf 16644751572)) (node (lf 3506497) (lf 999880487445512212) (lf 3506497) (lf 3506497)) (lf 1117010364392734806))) (node (node (node (lf 1155085) (lf 85769020981276) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 136347898544186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108016365720846502) (lf 138004682096710) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771235721244) (lf 792724798580326438) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 5838725143) (lf 864785694911365164) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 981901275455766612) (lf 34638576050203) (lf 34638576050203)) (node (lf 7986798647) (lf 96761721257992) (lf 7986798647) (lf 7986798647)) (lf 981883684142137396)) (node (node (lf 6375596055) (lf 954862082686812212) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 16442523656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3490073) (lf 909828289194442764) (lf 3490073) (lf 3490073)) (lf 105562176585792)) (node (node (lf 8486322024707295297670) (lf 8486466144289054965814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832853205) (lf 134700912394272) (lf 14832853205) (lf 14832853205)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597)) (lf 119855223881739)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352782102539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 954868679756480570) (lf 95669055742090) (lf 95669055742090)) (node (lf 14967062742) (lf 1130534359494672422) (lf 14967062742) (lf 14967062742)) (node (lf 3457383) (lf 8191264178321450680342) (lf 3457383) (lf 3457383))) (node (node (lf 81605370723245044590002182) (lf 8412697168098940895260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 981890278997311552) (lf 12282388643) (lf 12282388643)) (node (lf 69826438291535) (lf 855765297221763080) (lf 69826438291535) (lf 69826438291535)) (node (lf 85770362912779) (lf 104465953226814) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 85231410240267290920763402) (lf 9150566939844758159404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 119855223930970) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2105589) (lf 6272559594774731063308) (lf 2105589) (lf 2105589)) (lf 100064886882358)) (node (node (lf 6644080675) (lf 8412697181293080428596) (lf 6644080675) (lf 6644080675)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 3260715) (lf 8191029990041315360788) (lf 3260715) (lf 3260715)) (lf 105562445430848))) (node (node (node (lf 7158066364012550996100) (lf 6641602571436743295004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 116554675683386) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1035953273856082082) (lf 138000521019440) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473785) (lf 909811792090808346) (lf 3473785) (lf 3473785))) (node (node (lf 14161191059) (lf 8043591158634331406380) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 116555346772044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056437) (lf 765696601867108360) (lf 2056437) (lf 2056437)) (node (lf 981879282806915079) (lf 1071978764487688286) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 1279039888305635340) (lf 819754093328646196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 9150621013826612281444) (lf 106115691323553) (lf 106115691323553)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139)) (lf 100064618856502)) (node (node (lf 11611185315) (lf 864791188308705334) (lf 11611185315) (lf 11611185315)) (node (lf 12618104422856248672278) (lf 138001058545686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3391803) (lf 720657308937617428) (lf 3391803) (lf 3391803)) (lf 1117009264881107028))) (node (node (node (lf 1237127) (lf 810733703289798684) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 126450683084858) (lf 11879702695) (lf 11879702695)) (node (lf 57731273252903) (lf 138001460543550) (lf 57731273252903) (lf 57731273252903)) (node (lf 774704907143184412) (lf 8191210140623480274976) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 117108525670533) (lf 963864884029112364) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 125352782102604) (lf 106115288719541) (lf 106115288719541)) (node (lf 2007269) (lf 999889283538255880) (lf 2007269) (lf 2007269)) (lf 98965375107124)) (node (node (lf 8117414157133615939732) (lf 1116991671687921716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687883331) (lf 138000118136840) (lf 56630687883331) (lf 56630687883331)) (node (lf 3326221) (lf 7010510422517748121612) (lf 3326221) (lf 3326221)) (lf 125351036928011)) (node (node (lf 8412526040113556504708) (lf 9150449851752004452406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1558297154224275530) (lf 1130514567479771162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211591) (lf 8191048005539336503318) (lf 3211591) (lf 3211591)) (lf 117657073336406))) (node (node (node (lf 42334217805837) (lf 864776896805077020) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 1026926274868248640) (lf 12953460911) (lf 12953460911)) (node (lf 7449960547) (lf 138003608305758) (lf 7449960547) (lf 7449960547)) (node (lf 963856091493089308) (lf 999890383050162214) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 100065692762246) (lf 94564443062316) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414162721943142426) (lf 1026937270387376212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16712130743) (lf 111063023042568) (lf 16712130743) (lf 16712130743)) (lf 1026919677798285323)) (node (node (lf 53330676293663) (lf 1026919677798481972) (lf 53330676293663) (lf 53330676293663)) (node (lf 119860392116362) (lf 1130493675819008012) (lf 119860392116362) (lf 119860392116362)) (node (lf 3293467) (lf 8191210129628363997196) (lf 3293467) (lf 3293467)) (lf 963875882433953856)) (node (node (lf 12416589989) (lf 8412697182392592056374) (lf 12416589989) (lf 12416589989)) (node (lf 53332690034775) (lf 1130534359092019232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424599) (lf 8191102048734865047574) (lf 3424599) (lf 3424599)) (lf 125351037239307)))) (node (node (node (node (lf 1335429) (lf 1117019160754192486) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1026926274868150330) (lf 26941055131685) (lf 26941055131685)) (node (lf 23623114784) (lf 1130507971483648042) (lf 23623114784) (lf 23623114784)) (node (lf 3457387) (lf 720660607472500762) (lf 3457387) (lf 3457387))) (node (node (lf 1140957193) (lf 85769021292572) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 105560230592576) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040911023) (lf 720658405899026440) (lf 16040911023) (lf 16040911023)) (node (lf 819749699241558060) (lf 130854232637510) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 120407060603027) (lf 94566456492076) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886466742) (lf 1035947768177016922) (lf 12886466742) (lf 12886466742)) (node (lf 2007229) (lf 666609715228344332) (lf 2007229) (lf 2007229)) (lf 981884783653765174)) (node (node (lf 12013838499) (lf 1026919677798645812) (lf 12013838499) (lf 12013838499)) (node (lf 14430134419) (lf 137998641971220) (lf 14430134419) (lf 14430134419)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337)) (lf 126450682920971))) (node (node (node (lf 4630585349) (lf 774704904257503260) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1117009263874179130) (lf 1433647) (lf 1433647)) (node (lf 7047258181) (lf 138000521297968) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 747685503637438496) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 810742499382820908) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 117654858416204) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056439) (lf 909811792090447880) (lf 2056439) (lf 2056439)) (lf 94567328989228)) (node (node (lf 88521223397517) (lf 819754094670823476) (lf 88521223397517) (lf 88521223397517)) (node (lf 7121298999747529801888) (lf 1117019159479009382) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 3318163) (lf 693631313126834188) (lf 3318163) (lf 3318163)) (lf 105557411708939)) (node (node (lf 125905692565667) (lf 100062001053750) (lf 125905692565667) (lf 125905692565667)) (node (lf 16577716439) (lf 1130525562327777302) (lf 16577716439) (lf 16577716439)) (node (lf 3522875) (lf 7010510426915794632724) (lf 3522875) (lf 3522875)) (lf 116556688949259))) (node (node (node (lf 106507) (lf 819740900531290140) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1035953265466703930) (lf 12819226795) (lf 12819226795)) (node (lf 108203214755541699262988326) (lf 134702925938750) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 819740903148535836) (lf 999887084515278880) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 954862087519248530) (lf 94565114003500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184567) (lf 8456585292) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523817079) (lf 91264163037192) (lf 8523817079) (lf 8523817079)) (lf 98965375254580)) (node (node (lf 2214846491) (lf 7896071253637961613364) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504854511622) (lf 134702925594632) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687)) (lf 7114014731)) (node (node (lf 10847144907794593103878) (lf 100062672289846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122610379350219) (lf 1130493677161185312) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342663) (lf 6493974572352735019030) (lf 3342663) (lf 3342663)) (lf 1035947770123173978))) (node (node (node (lf 85771370446980) (lf 954848888547278876) (lf 85771370446980) (lf 85771370446980)) (node (lf 1450157) (lf 105561572606016) (lf 1450157) (lf 1450157)) (node (lf 61030076604459) (lf 675616911396012040) (lf 61030076604459) (lf 61030076604459)) (node (lf 85768349646855) (lf 7453277332776530870314) (lf 85768349646855) (lf 85768349646855))) (node (node (lf 2214780949) (lf 1116987273641558060) (lf 2214780949) (lf 2214780949)) (node (lf 12685058221) (lf 8412697199984778100822) (lf 12685058221) (lf 12685058221)) (node (lf 1117028512710705334) (lf 999903577189629960) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1116991671687872523)) (node (node (lf 4362346513) (lf 8043735278220454035508) (lf 4362346513) (lf 4362346513)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 3490077) (lf 1071933684510670860) (lf 3490077) (lf 3490077)) (lf 981890277923356683)) (node (node (lf 12349472934) (lf 100062672453686) (lf 12349472934) (lf 12349472934)) (node (lf 69825498701903) (lf 138001058660388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440987) (lf 8191120063133374562326) (lf 3440987) (lf 3440987)) (lf 7114326027))))) (node (node (node (node (node (lf 548869) (lf 9060728928) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 1026920779055136822) (lf 58827831894059) (lf 58827831894059)) (node (lf 69825364418591) (lf 1130496976098770982) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375457) (lf 101165136936982) (lf 3375457) (lf 3375457))) (node (node (lf 647185) (lf 85770363306012) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 954868682575216704) (lf 3959857203) (lf 3959857203)) (node (lf 827469) (lf 76970511663112) (lf 827469) (lf 827469)) (node (lf 1035913685262712860) (lf 1071950177185087530) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 153933104447496) (lf 963864884700430380) (lf 153933104447496) (lf 153933104447496)) (node (lf 69823350956091) (lf 8486529212276024311894) (lf 69823350956091) (lf 69823350956091)) (node (lf 25233924200) (lf 130849266253832) (lf 25233924200) (lf 25233924200)) (lf 100064618299446)) (node (node (lf 1319068) (lf 954862085505450036) (lf 1319068) (lf 1319068)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 5903633724897170210836) (lf 3227943) (lf 3227943)) (lf 105562176831552))) (node (node (node (lf 1597575) (lf 136348770959466) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 116553870311482) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3359091) (lf 6494019610548032061466) (lf 3359091) (lf 3359091))) (node (node (lf 3288604689) (lf 1035913684658733084) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1026926276613275712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17181819056) (lf 855766396733407240) (lf 17181819056) (lf 17181819056)) (node (lf 864785695515344940) (lf 999903577860980798) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 125351439925344) (lf 35738356162593) (lf 35738356162593)) (node (lf 1720444884563640382) (lf 8781316788803793485836) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035927978913873974)) (node (node (lf 12013887651) (lf 8486529193584326639668) (lf 12013887651) (lf 12013887651)) (node (lf 186922681532436) (lf 1130488178931875862) (lf 186922681532436) (lf 186922681532436)) (node (lf 3506485) (lf 7453178241490100633620) (lf 3506485) (lf 3506485)) (lf 8456339467))) (node (node (node (lf 11074117765) (lf 810733699934355484) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 119853210615866) (lf 3154468903) (lf 3154468903)) (node (lf 16376439010) (lf 138002266783818) (lf 16376439010) (lf 16376439010)) (node (lf 3441023) (lf 792721500045443104) (lf 3441023) (lf 3441023))) (node (node (lf 5704491029) (lf 8412535047308448284716) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 125351037239372) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 101165807435784) (lf 2056403) (lf 2056403)) (lf 94566456066059)) (node (node (lf 121506840682645) (lf 98961147248692) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602263833815416992) (lf 137998775795720) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 3178761) (lf 6272613637970259607564) (lf 3178761) (lf 3178761)) (lf 117656804573242)) (node (node (lf 12148056197) (lf 7822284278442500816950) (lf 12148056197) (lf 12148056197)) (node (lf 16711868629) (lf 1130496975293464602) (lf 16711868629) (lf 16711868629)) (node (lf 3375425) (lf 999900282278887444) (lf 3375425) (lf 3375425)) (lf 1026938371845161046))) (node (node (node (lf 1269899) (lf 954848888547131420) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 126452293746746) (lf 1450033) (lf 1450033)) (node (lf 130857387704486) (lf 134703730999366) (lf 130857387704486) (lf 130857387704486)) (node (lf 864776899422322716) (lf 909817289648947236) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 3691175955) (lf 8412580083304722071596) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 981901273442500692) (lf 16711688377) (lf 16711688377)) (node (lf 8523800663) (lf 93463186325512) (lf 8523800663) (lf 8523800663)) (lf 963869282075574283)) (node (node (lf 4228112411) (lf 864790091615698996) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 138002265882632) (lf 58829979607107) (lf 58829979607107)) (node (lf 3293463) (lf 8781415867995595816972) (lf 3293463) (lf 3293463)) (lf 9060728890)) (node (node (lf 15503581351) (lf 954863185017077814) (lf 15503581351) (lf 15503581351)) (node (lf 9224371956933029609626) (lf 134702523744288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342667) (lf 738672806958759958) (lf 3342667) (lf 3342667)) (lf 1117012562409111563)))) (node (node (node (node (lf 286739) (lf 1117018059967332363) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 100064014712886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14967062742) (lf 137999849930790) (lf 14967062742) (lf 14967062742)) (node (lf 3514795) (lf 999881586957139990) (lf 3514795) (lf 3514795))) (node (node (lf 385055) (lf 8043744272225569259548) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 9150548936441364922432) (lf 3959840787) (lf 3959840787)) (node (lf 1957999) (lf 720657306387382280) (lf 1957999) (lf 1957999)) (node (lf 1116978477548142603) (lf 855780690921766960) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 50029725442067) (lf 8412697176895033917484) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148511) (lf 1026940568519573594) (lf 34638576148511) (lf 34638576148511)) (node (lf 2105595) (lf 5903624713299868942348) (lf 2105595) (lf 2105595)) (lf 864791188308672523)) (node (node (lf 2617548835) (lf 963869283418030132) (lf 2617548835) (lf 2617548835)) (node (lf 5839151171) (lf 1130493676355878932) (lf 5839151171) (lf 5839151171)) (node (lf 3162411) (lf 828744804740546580) (lf 3162411) (lf 3162411)) (lf 1116998270033264704))) (node (node (node (lf 1335443) (lf 136348502573176) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 126450682921018) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369789603) (lf 1130507971886301232) (lf 15369789603) (lf 15369789603)) (node (lf 3408249) (lf 101165405372442) (lf 3408249) (lf 3408249))) (node (node (lf 10134659219) (lf 7084360466799689891884) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1116998269160849472) (lf 34638307581975) (lf 34638307581975)) (node (lf 679987) (lf 999881586956746760) (lf 679987) (lf 679987)) (node (lf 94563100622859) (lf 1071967769371164742) (lf 94563100622859) (lf 94563100622859))) (node (node (lf 18143888187405) (lf 1116987274044571692) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 136347495776352) (lf 175926222913568) (lf 175926222913568)) (node (lf 2105537) (lf 7453160222693544607756) (lf 2105537) (lf 2105537)) (lf 100064887128118)) (node (node (lf 55528894341157) (lf 1116991671688314932) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232641470487) (lf 1130494776001740822) (lf 52232641470487) (lf 52232641470487)) (node (lf 3424567) (lf 6493974571253223391252) (lf 3424567) (lf 3424567)) (lf 981901273039798283))) (node (node (node (lf 188423) (lf 8412526031313100505116) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1117012562409111610) (lf 7449468967) (lf 7449468967)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455)) (node (lf 136348502523915) (lf 999900283084193824) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 117108525670547) (lf 819749698637578284) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1035953265466703948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728691) (lf 855774093314916360) (lf 1728691) (lf 1728691)) (lf 819754097556504628)) (node (node (lf 121506572181645) (lf 1026919677798334516) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 137999715434504) (lf 15235375299) (lf 15235375299)) (node (lf 3326217) (lf 7453205258689818394636) (lf 3326217) (lf 3326217)) (lf 119852807700491)) (node (node (lf 125906229502117) (lf 8412580088802280210486) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 1071938082557181972) (lf 3522881) (lf 3522881)) (lf 1117010364661170262))) (node (node (node (lf 24740957921293) (lf 864776895462899740) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369121227842879504) (lf 963875879145537600) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66527500755045) (lf 1130525565817438282) (lf 66527500755045) (lf 66527500755045)) (node (lf 954848891969896476) (lf 101166210400294) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 5838921751) (lf 954857684640301100) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629418) (lf 1026937269984690260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7986667575) (lf 909823886718533640) (lf 7986667575) (lf 7986667575)) (lf 98965106982964)) (node (node (lf 6375858207) (lf 963869282075770932) (lf 6375858207) (lf 6375858207)) (node (lf 13624688778) (lf 138004682096648) (lf 13624688778) (lf 13624688778)) (node (lf 3195163) (lf 101164465848332) (lf 3195163) (lf 3195163)) (lf 954868683179196480)) (node (node (lf 11879637157) (lf 963870382929657910) (lf 11879637157) (lf 11879637157)) (node (lf 14832853149) (lf 1130514567882424352) (lf 14832853149) (lf 14832853149)) (node (lf 3490133) (lf 7010510428015306260502) (lf 3490133) (lf 3490133)) (lf 119856096591962)))) (node (node (node (node (lf 1106053) (lf 126450951569419) (lf 1106053) (lf 1106053)) (node (lf 94569476931722) (lf 963875879145439290) (lf 94569476931722) (lf 94569476931722)) (node (lf 23623114846) (lf 1103478677137915946) (lf 23623114846) (lf 23623114846)) (node (lf 3228009) (lf 6272613645666841002010) (lf 3228009) (lf 3228009))) (node (node (lf 1433739) (lf 9150566931048665137180) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 981890280339488832) (lf 12282388627) (lf 12282388627)) (node (lf 69826438291503) (lf 999880487445102600) (lf 69826438291503) (lf 69826438291503)) (node (lf 85771236130844) (lf 104465953521726) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 85232590831888008332066826) (lf 981879285223211052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 1026940568922259546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2105565) (lf 6493920523659648335884) (lf 2105565) (lf 2105565)) (lf 954863185621057590)) (node (node (lf 2886000675) (lf 981883681927544884) (lf 2886000675) (lf 2886000675)) (node (lf 14295916691) (lf 1130500273425743892) (lf 14295916691) (lf 14295916691)) (node (lf 3309867) (lf 675621314945531924) (lf 3309867) (lf 3309867)) (lf 117657073008716))) (node (node (node (lf 872488965) (lf 7084324429206577840156) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 1026937269984591930) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1876069) (lf 1130514568956166192) (lf 1876069) (lf 1876069)) (node (lf 3506553) (lf 738678306798600224) (lf 3506553) (lf 3506553))) (node (node (lf 10403111059) (lf 810742497369554988) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1117009263874179148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2007267) (lf 792718200033984520) (lf 2007267) (lf 2007267)) (lf 94567060471852)) (node (node (lf 1279038238836817932) (lf 7822239241346715402292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 1035953267077333092) (lf 106115557171361) (lf 106115557171361)) (node (lf 3219847) (lf 6493947545257412608012) (lf 3219847) (lf 3219847)) (lf 100064014286859)) (node (node (lf 12148056227) (lf 954863182198292534) (lf 12148056227) (lf 12148056227)) (node (lf 12618104419007622332438) (lf 1130507970141470742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3440955) (lf 7453205263087864905748) (lf 3440955) (lf 3440955)) (lf 1117009263874179083))) (node (node (node (lf 1368199) (lf 7084369465202851627036) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 7114326074) (lf 12819243183) (lf 12819243183)) (node (lf 61029808365639) (lf 1130514569895690302) (lf 61029808365639) (lf 61029808365639)) (node (lf 810733703893778460) (lf 855771897110446112) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 117110136348821) (lf 981879282807029804) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 126450951569484) (lf 12416639157) (lf 12416639157)) (node (lf 2007253) (lf 765703198936973320) (lf 2007253) (lf 2007253)) (lf 864790093561856052)) (node (node (lf 8117414157133615939724) (lf 98964502691892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027664488512300269574) (lf 134701985955848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 3162383) (lf 8191102043237306908684) (lf 3162383) (lf 3162383)) (lf 126452897726522)) (node (node (lf 1368103) (lf 954863182198439990) (lf 1368103) (lf 1368103)) (node (lf 1558297154224275482) (lf 1130525562596212762) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227975) (lf 6051252714582900473878) (lf 3227975) (lf 3227975)) (lf 119853210615815))) (node (node (node (lf 80999653353768227677749252) (lf 8412580074508629049372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450159) (lf 1035933474257207360) (lf 1450159) (lf 1450159)) (node (lf 7449960523) (lf 1130534363252768862) (lf 7449960523) (lf 7449960523)) (node (lf 981870486713761799) (lf 1071947978161831974) (lf 981870486713761799) (lf 981870486713761799))) (node (node (lf 117657878806662) (lf 1026915279751970860) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559221) (lf 1026937271729553492) (lf 12953559221) (lf 12953559221)) (node (lf 16577781975) (lf 122058139484168) (lf 16577781975) (lf 16577781975)) (lf 1035926879402246196)) (node (node (lf 4362346525) (lf 98963160662068) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (node (lf 3375389) (lf 8781505939988143390732) (lf 3375389) (lf 3375389)) (lf 963875879145439243)) (node (node (lf 101166882275492) (lf 981884781439172662) (lf 101166882275492) (lf 101166882275492)) (node (lf 69825498701915) (lf 1130494776941264932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490135) (lf 6494019608349008805910) (lf 3490135) (lf 3490135)) (lf 126450683084807)))) (node (node (node (node (lf 1597573) (lf 126452897923174) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 1035933474257109050) (lf 26941055131661) (lf 26941055131661)) (node (lf 1859683) (lf 134701583482922) (lf 1859683) (lf 1859683)) (node (lf 3342701) (lf 7453205266386399789082) (lf 3342701) (lf 3342701))) (node (node (lf 2214731789) (lf 85770363469852) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 105561572769856) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040902830) (lf 747680004065902600) (lf 16040902830) (lf 16040902830)) (node (lf 819749693805658123) (lf 111063023288394) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 85772310036618) (lf 1026915280154820652) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466734) (lf 1035947769519194202) (lf 12886466734) (lf 12886466734)) (node (lf 1810621) (lf 666609715362562060) (lf 1810621) (lf 1810621)) (lf 100064618610742)) (node (node (lf 15235063971) (lf 1035926877187604532) (lf 15235063971) (lf 15235063971)) (node (lf 14698569875) (lf 1130514567077117972) (lf 14698569875) (lf 14698569875)) (node (lf 3309873) (lf 6272586620770541846548) (lf 3309873) (lf 3309873)) (lf 7114162183))) (node (node (node (lf 1409392645) (lf 8412490002516081475612) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 116556688949306) (lf 3288719403) (lf 3288719403)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 747685503771656224) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 819749694074175532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 117656200593484) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023651) (lf 999883785980035080) (lf 2023651) (lf 2023651)) (lf 1116987273641295883)) (node (node (lf 86322065875085) (lf 8412535051706494795828) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 1117019159881777254) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251)) (lf 105562444922938)) (node (node (lf 125906229436579) (lf 1026920777309962294) (lf 125906229436579) (lf 125906229436579)) (node (lf 14967038103) (lf 1130534358420930582) (lf 14967038103) (lf 14967038103)) (node (lf 3211583) (lf 8191102047635353419796) (lf 3211583) (lf 3211583)) (lf 981902375571374166))) (node (node (node (lf 221195) (lf 819740901202378780) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 125351439925306) (lf 16040452267) (lf 16040452267)) (node (lf 131407143526567) (lf 138001460822078) (lf 131407143526567) (lf 131407143526567)) (node (lf 819740903416971292) (lf 1071944679626948640) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 954862087049461892) (lf 94566456180780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622839) (lf 136347898544204) (lf 16711622839) (lf 16711622839)) (node (lf 8121147495) (lf 999890383049900040) (lf 8121147495) (lf 8121147495)) (lf 954862086109429812)) (node (node (lf 2214846487) (lf 8043645206227906461748) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 138001460477960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3293455) (lf 765688907164893196) (lf 3293455) (lf 3293455)) (lf 9329000506)) (node (node (lf 10847144912192639614982) (lf 100064014467126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 122610245001371) (lf 1103473178908606496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 828750302432985110) (lf 3195211) (lf 3195211)) (lf 1035947770391609434))) (node (node (node (lf 94567463469188) (lf 981870486714155036) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 13355938164155175485482) (lf 693631310173929480) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85770967449628) (lf 101166478835754) (lf 85770967449628) (lf 85770967449628))) (node (node (lf 1543675913) (lf 94566456328236) (lf 1543675913) (lf 1543675913)) (node (lf 12685058205) (lf 981902373625217110) (lf 12685058205) (lf 12685058205)) (node (lf 2039929) (lf 1071961172301299720) (lf 2039929) (lf 2039929)) (lf 1116991672963498036)) (node (node (lf 6509830161) (lf 954862083492184116) (lf 6509830161) (lf 6509830161)) (node (lf 7449731147) (lf 138001058463756) (lf 7449731147) (lf 7449731147)) (node (lf 3522845) (lf 8191264172823892541452) (lf 3522845) (lf 3522845)) (lf 105562176749632)) (node (node (lf 12349472932) (lf 100064014630966) (lf 12349472932) (lf 12349472932)) (node (lf 69825498701855) (lf 1130507971080994852) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490139) (lf 792716002487304214) (lf 3490139) (lf 3490139)) (lf 9329000544))))))
set_option maxRecDepth 524288 in
private def p23122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e9e03583709f4b029c0528b4c9f470a747d0cf2b0a053e7e0af816517813e761068f738b223dcc1374b75843a2dd27cdc4c9097a3cf416783229f33304422d8c689f2f0ab47a84f95978a116c5e94f93808e01ea7c8c06100a2065c7bf8f8f841a16147c6c63d0b213db67b685869f1701447bf4f898aae18ec2a84f6786fe0e0c634453d8b06162c299853d0a8e176c7b34f878ab6025229cc0950aae156c29985390a8e175c7b3cf6700b13e1631585d69f07162c30285da9f033dac1374f7f832e07727bec0650a1a0dc27bdc34d07660d7a7bcc6b517c93dde2298c3c9e97019c7a54f75812a155c299859904dd3dce31e859a9ee301ac04d45638c56158a7b7c5631edb18ac2ad4f6b8a7a167a7b4c16502d22ef27b3c00706b13d9602f8061178d3d7e31085729e9f143c2534ed783420862364c331057a0c72211c2ad064a3b5a118c423046230fc12b827b063d08c611884230a26099c119825d0d920194627c219004a026a2a2c24100a202547a4855b064a14e418e8587055a076a29bc5370b05111e13082ce8463111c3648b6f04622fd42a28185028a2e9462780ff057e2efa2a2c2310a891ad609e8f40888f08c45fa8447063908c65b7823101321ad40808f4e9daf09b476b81da9ebb18ec2c1423182e21b2421182310a26143c191831f05b60d1a7acc63d0add1b262118f5904ae0c7c21186c91eb3144c11b823b00d209747aac19b0431174e31d85d29e8f15bc7a2c63d0ab10cd612b8335063d108e2118c4e9e83143479bc06702411b1626484bd00aa015c1678f408847108c04c8b6f1e7a1b145fa442388463cdc79ec333063d3cde2118bf516de1b1619182bf02022efa211c423063a0ccc5fa8b6f0d6b040c0808ba5177e02bc07a4423812e3d34613842304ae30fc10e8c05043e2e24023807b057e2efc5b7810117ea051435a45658aca18842c446b5974a03fc5b745378c76151a211c6b5063a3cdc2868423122e1ad418f8261063a14dc7a68c27099212f41818bbf059e3cf416f84e7122a149c7618ebe8d6b0c947a68c270a1a108c46b8913040e1ad429b80611ebe095c61f841118ee3d0c7b28f488d870a041a344238a6e3d3461380611e8a1b0c46f892d040e108c19286c504ae30fc7a3854597ea111e1998c4e88470c7479b8f4d184e3d1418f8261063a24b446f8537088e151426484bd177e0b3c79e82df05ae0e3449788bd09c23afc14384230c5a190c31346c59e9a309c7a286c48d930cc462746c58d921b1404d4f4d80d23d327a2c50d1e8a01847aa8f5900aa14dc7a18f5d06460ab41638c1500a2065c12381db0b0e14e42ad80951ece0cd45fa809f1712019404d4f67987e3d960528b6e9ebb143404b8f4b17b60f4c1b88c729eab3d547ac4f3d9eba02a40568f3c9eb33d647b1cc771ec314342084f5f86460b6c6274f5d809e0c7418f82ad047a09840788c150ace065c0ed8f5b8a7a162a7acc40107e6111c2a284c7097a0f0c24089089eaf162c04a853d0abd3d5679b831c9e9714347a54f4d84ba085229bcf5517ea14dc5ed8165177e313c15f8333063914de7aa8bf50112020c2868067024204ec093813d174a2e2401f80770aa614dc2cd8f5517ea023c0418f4d063e0c9419a826d187d3d56286815d02be2f6c5df8f5380ce3d2a7a8c19703b53d3628680971e9a3d127a7cf37177d3d36286816d02d22efc5ed8f4b816e04927a4c26d012a166431d85569e8f1434053826d0b3214cc2ab80951e863d162088c769e870e046364f4181320c8a79fcec30a01111e26284b5088d3cf65ed8f3b8a1a3ce603381249d8f13747634f37857e313a487c3b501fa0e8a2a2c50d121e248c48c83f70a8a31da79ac265063d3cce2878319050216c624f84a68a87150c2d84efb85e20a7c0d2cefb0b65068e0d181a509a115061d185ef0a0a150431b4f2789ba3cb4320cf270c813cc60bc84188a8b3c9449085451e2e248a797c1110265151618183f30c5a151432089231e5b13742944ef39de616ca795c62f0b4718fc2d14f298c5e1412790c4d91e4114fe318853f0b960ca2793c5450c5a1412792c3c908253c8e1c483a29e430a441544f1f81820a7a78ec4d30a56142a78dc6410a8a168414f4f19895e0a7a78bc4dd0a093c560ce80349e2705ec20c4f118a8a171a787c4190712182c786c5ed07453c2e30685410b9a0caa784c38b07ad3c1e27485289e0b06041954f038a8a171c1954f0186560ad42e385ab8c8616aa77fc5eb0c7e18222d2c5a5065614fc2e54efd8c823bee32185a09df30a1414f4ef781de0ad22f6c6330bd915b62a0856c9deb17fc30785ba8bf3190c2fc4ef38c8618b2778c53f0b5e0ad2777c5e90be7190c2f94eed8af63bae31985a484f309e404d4435805e00c421a4ee98352097c1094ee789de03bc1da4ee585f61482771c25b04253b8620b8edf8c6218cc3054edd89aa111a76dc4e906160aca1d0c38907413b6626c82e105ee0a9a76bc5831dab18ec2cc4ed38bb2067e3108564833b06740cf84d0854b0a9406c4ed1854a038a767c3cf08223b365b383d316d53b2e26c81c908993b2612f82148c2718fc3094423884612c2763c5031d8b149c761c62d1d83190c3204ebf89c2141275ec4e30a093aee1ca839700693ae6145830505dd3ade0d0825b03d90f561fa838d07a9) (q (ReplayFast.packedGroup 6 0x7c4119427586622f32101c281027e080c7e6831e840709f413a8bcf040624b4183828111d509d610184c9097a3d2c13a81f305a6112425a827b0ebf24b418888ca896b12d41828311155912d6507830713a5112626284b504ea07d42248f4b099212f40f982d317fe317c5ba875f087e280a3afc20304ce0a2c3af82f096eb0a0413e88ea8ebf0ca478885b284eb3d2c10184c9097a0b3413a827b125a1d7c4654275899212f4166820304ea274c556875f8622310a13ac4c9097a0b341018c43060e0c14507420384fa237209fc13f04063f347e54203827e080c53584b50992131413a8bcf179a07d45e1844914be06bc4a98ed905ae28843acc30b138509d653584c9097a3d2c13a82cd13860a043af8a2084eb3d2c53584c9097a07cc16989c304ea0a045104275861609d209fc20314d612d426484c5097a171c3ac8f4b17f204fc6178b7514420c2c4e182d305ae07c44a98bfb089206bc52f4b7584362e3c60c8f4b176630bc5fc85130a1e0b6c1a189c316fe0abc0f88c08827f2fe410d8b8f0a26143c09f8a2105b60b9c1708343138629a44a982850d6a2dd40d58fe48b633cac14e413f9e9629ac26484bd0a1e04fc18589c305a607a40f285b0827f086c5c78f4b176e307410f8b81024604fc5af4bf99e9629ac28984c9097a143c19f82cd1442270c3afc30b18851d665e68bcb04061d7c10d8759178608741138bc716e6085c00e807e8eb3080c2e38bcb0ebe086c0f88b49014a2fe45e28bcf1796090c3ae875914d62f1c0cb82110b261644315863d0b0e166c60dcf51061609c22e3cfcd0b8e2f3479e8fbb17822e9c0808b488b8f3f347e48fab1855080e26484bd04063f342e38c1b1e963cca7e5c281063d306e2e38bcc97fb139c1fd85288b8f080c175cfcd1f55080e175820317fa16cc32185c7183630bc7e581f517fe0ca47f44fcb8406310a60dc2eb04062f3c10d8b8f183a2ff42d986430b4208747e5882d850e0a72175c20305d609d6156827504362e3c60e8c1b04462e044168b5e971f019c5c74c1b9886019c10d8bff03ea2d7c617882d1702087c60e8bf98336085a416cf4b176e048c09f42eb855a080c5e782759f9a0c8a101c21b040609d4156828b06220c144168829155a0bac5e38217005e06845e282af01ea2e9a175c82d0606086c2648fe71db226c41758b8f842e0d060178f3a85d712d4262834117f109d6101830317fa16cc32185a10436144c26484bd0a1e2e3c7e883071f9e0bac0338f4b059a274c19f8275042a306a7e8c20306063f5c7a582ea9f9f12d42628fcf05b60b5c4b3829d035611247ec4fcf896a13144e98fcf053a06ac7ef4b8f84060c0c26484bd171d2ff626484bd1fa20c0c10182f505162e3e14382eb1e963f5c1838b8f17fa07c47e782d313a52ff67a580670a2612d428684c9097a0b344a082a9016204925c7c4c9097a2e3c7e78ed9059a25025c7c513096a13244b389d305ae0a9a175c21b178e01a410b8215003a066c1298bc31796089c03f8b728407080c1758bfd171e0c1c7f58bcd03e207d45a48bc51796013405285339ea214cc2c14feb97862f347f4c4b5098a11247ec89d3140606bc7e74fd985b60b5c4b381af15452e3e25a84c5141e3f645e18fe905ae2e3a7f4c513096a132426282a7171d3f665e6882d04363f625fec2eb04360c44182882d155a2ff45e68fd983ea2f2c10f8b73008e01fa5fec4b5099213145e18ed9171f26c41a0c1af08922cea175c2eb06063f641888305155a3f9c5c7834097bb0a041a14b8f89923b644d88f4b00ce12d428684c5024a02c45bf8449167606bc5c78bdc96ff080419c86b516ea2df41118bfa8683144c28783410d6a2dfc1118bfc9fcf144c2878fe103560b9c1708b4113623f9614e8fe38b52174431c8ebc9fb33d2c1758303099212f47eb83071fb206ac7f181f105a6274c7e782e7141a0a7426e8fda9fc73d2c28984c9097a143c7f14fd99e96144c26484bd0a1e3f647f1c2cd13a63f86140833e9fb313247ec82d71db2274a7eccf4b1fae12d42628fd91282274c1738a0d09ba3f747efc1af0892280a7eec29d1fb716a42e886390a093f6625a84c505b611242448aa29faf12d426484c5097a283c16682d303e211242448b3a9fa30bc414582871f973f445af8fcb16913f462868fd11fab2f3c0338f4b176e3f4e09280b1027f03fc5cd412380ce1434058813f02453f467e68fcb063e2f347e7c2db05c225027e5cfcd0a2614442868067175604847e48fab063e3f2c036815b066a30aa7e6c26504ae3d3a7e5c2810a26143c7a78b7d04ca1ad47d583469f933d2c26484bd04ce3d3c1328fab1e670c8c18f8f33059d2e36145831105e12dc608080ff171a1ad45b84fc7978e11f45ea4ecd9d9a2d227decfbd04ce3d3c7e2c2651f87131425e8fc188d2127a7dfc23f0482301a7dec2671e9e099479a83231e6707a47994c0f8702303a7ddc2bf06452eae0588f3a971f2e3c07e8baa9f73015415f80f49f3f3e7c5d3815d17513ede028855d0b12025424a81e29f5f083404a8f450b212dd67d78b7516f11516034825d042a086410d818d0a893ed60cb845b03c53ece31585869f6302940508b429f5f089c10f8bf88a9718ac2a54f6f809e02547b780f08a6714cc2cc82709f5b190c2d94fab863e0b6c1914fa98a1a) (ReplayFast.packedGroup 6 0x3d5c63941138a1a3e9c089805f009a31bc638823d04b2098c132825f1876304c62d8c25014a065c0b38c6b06f63d5422a8c7498e3044c637805f094630ec7f28c2518e2059c7b48c5b1f760c8c16381fc98e308fc24f844f18d6312e052837b0a710dc61988c4a8227044c04b83d302d2017c286837118e12df6052809d16f931c61318259047a30dc6088c7118d22de6052838108aa14e22cfc4850421044e1e9816900be013408984a31fca3ea462b8c23186e0c7c052823f064a09c42cf86050abe02541c08c688ac30cd461b411387a6044c24f844f1fca15847d484a31fca2de404d80571f852de661b85131f1d15860b4805f18422de42b08381013a090c29c4fe580d2313a7c7c065170a08dc10f86a49e8b01a404d4bf9875a03da089cfe902262fe404c82651fda316a5fccbbd17f2316c0808bf31e7a312a5fcc2ed1fda309401280210431044e088811300be01347f28fef047a0964132825f1e8a30747c78c2f013a00dc10f8bf900ed3fbe2868fa71fdd3fc6013809a9fdf127c22784a31fca0f4c7f4811300be3f6462b8c37014a04045f78f9b1752308c634823f070214e27f4c0551fd23fb462d82651f76312a7f6c2ed184a3fae034825f01353fa67f283d30a1a3fa47d38c569fd3131425e82650646127c16384689fcf01a412f8219006614341ba4fe585da0f4c2868f6d1f4e308a7b6c4c5097a01a4318825f1f813006600809500763db27efc4a318693f2663b83b3177d3d1662d8b8107a63f225bccc2516f20f4c7a24561894630621b3c5610129083e176847d06ce083a7eccbbd07a62eea364c6c9183a092c6304fd7812a3db62ab863b1ed93f4609f8fc717b53cce23e836c8d930924799436b8d92312a107c20f09160daa1b3c24905da0044009811b06ce084229cc04d0a713d9e7b38c6d06f631ca7e7c55701293f267be8c569f573d0c1218c1c9f3b065c7aa4f8f870231527c4cf89049e09446064f89982a09346304f6d8a8e01627abc52305da11e45354f559eae077254bc47d183918a631f8629096127e628689f9060a0c2c5284a198a1a272c54b831114310a9602482a4980b0bb418a422d984e08b46024f4780c201740318b791e8b3df46114f43849208fc6174f3384a2309a788c32704e13c0e1c28f429db33db40f049f98a1a27e418389ba9daf30bc1578bb29dab095c1914c43802a02547a285348b2f18142cb4bff80d23d52116c19b04592fee1298c068bbb17142ee422f80ca08bc10a4bf99f1202525e1c55901292ede17680951e8e04525dacc1905da30ba5d4c0690c612e9e395832e845b01a41168216973303fc5cc4b9b85da082a5bac38d07ea0f5a5b8c257063d2ab6030820a94430c1c194475f8c8a16d631f85b48243144c033850d0242144479d80b102b601b47a58b711716040c5d44759866a2f2a395c59b0b9518c60d0825b043117ee2fd8983018e21422fdc0c50192223229dc6050a7515061c585408bef3b7c20c45eb89ba140a2e3c63f0bf516ce78185b28b3718cc318458f8abe02522b4cbcf1e962eda25acbb5061f3d2c5e6426d8bee183c32442038c7e17aa0ebc0fd053d057e143829e827f04fc10185c703ae3d2c1368bb7061e2fac0af804f185e2dd42868125005e008c0188569013630bc60e823f00c2029c5ba850d06ea315c25a8263181a065c7ce44b5985e307411f8061014e12d463045699e962edc0af80a7009e143410c823d04be0dc46308c5700c612d61bf8f74861f2dd41368c2f0a1a049409086b5005e02c40938b8117360174050803f00ee154c2a8863d0c76166c2c7830f043208f4137430f970201746178c1d047e08340cb8191181a2ffc0f88c4284db3d2c5ba85130a1a143c136830f0e561d7c1a181250d6a00bc11b82190893097c253430f96ea144c26484bd05a60b340f28ed703e20b6c1198b7e84db2dd428984c9097a0c945bf826d05a60b340f28ed70891075e2e38bcf1442075c136c325096a1d6453541d7827e171c5e78a2104062f2c12181d7178e3d945568bc5032e2d2410680a50b1e3b5413641d78a1e144c10185c7179e28843af834302e20cfc17081d71796090c09f850d0402096c12f8bc517b601445e18ba7105626c45078287061e0abc17a85b30c8610442b48bd7070a3d240528108974f14345d34a2183ae080c5e585c7179e090c09f84c9097a0ab40f28bc50596014416d8a2104be2f6c0c58bc102c20c9c05387891e920e0c5e94bc397b614345358ba78a4610445eb4b7f91ba24b418388ea944301445e38f65032e3e3c7a841d78b8e080c09f8a2103ae2f12510cbcf16ea144c2878ed7155a288446e892d060e23ac16d833e9443144c5104aad979e144c3958a21846607c45e6475f896a2882395c75f11b9075e09f820316ea171c289850f03ae2ab419f82db05ce1caa5bac51300d2019411b86bc8e572dd4395809a96eb2dd41018bcb0b8e2f3c121813f0a260c44157892d10522d045d380f5005e08645e382331f2207145ec846f16752dd61018bcb0b8e2f3c121813f0a2623743ad89c314d20abc5d380f5005e08645e382331f2207145ec846f14bd2ab6556818b17812ab62e38bc500a2080c5e58bcf048604fc0b08327014e28843c48aad04da3d24188859d0c56161c0f08fc3092a2f6a2e3c2030b8d1b16362809a8893))) (q (ReplayFast.packedGroup 6 0xc9c50c456f8022155e10a8c2107023d846124231842a3062008c1131e9e00441328323093e07a4118453384ca0c8c156831f064a124e026853284633f14008c56f0462017c00881130aae2ea47d582630bbe124c24f844f0a723152249c26300ae043c24945df84c62ea424f844f0a7230822abc5570adf044c7a745578462044c2ef87ef1e86315402f804d012a156431e85910ade0044087850d05da29443a8811b0232003c093820b0436087c10e8b01009a02542ad862b0b0e155c31d859918351fbe3f7821518391fbe118801100be013412180950aae18ec2cc821504e23c44192818b17c1177e2ef81131e860044087805f009a143404a85590c7a15bc2c887ef181a0bb43a8811b0232003c093820b0436087c10e8b0196ee3e4c5fb47ef8ab618ac2c385570c7616640268f511efe0ab422a827113f2317a2efc0111eda31c460e81670bbd004608980111e9d1f8e12e8fe4802300440898265093e0c8c26284bd08d20af4615401182263d3c0898c35022630bc0b38f6d00223062364c2ed055e26ea008c05f009a044c7a180950ab618ac2eb85590c7a15bc100810f0a1a2ed43a6811b01520044056835717f22eca2efc05f009a02542ad862b0b0e156431e856f0aae18ec2cc8547021e301c60e80590006001408d81db060a09c2288cc3b07662eca116cc2f045a30fa139cfbf048e3022089c2730226095463084a31ecd044e13982550226059c5f5833504633d845f4411384e609545d4805704ce043c08685130a22143408985df066a0c8c1638fdf04623004630809b00ca1f8c0ab847d0cf62fbc0958b848bbf044c13982551752015c133810f1fbe164c799849308ed164e2b08c610b26026a249c50d1f3911de2868c27183a148c3f7809a845b1434176852314a1044e13982551752043c1168323055a0b1c2518231092611dc7b0811288ef12f426383f3078611da249c22d04e6095419182c71752043c02f804d176231841258bbb012a3b647b4855888ef017c28680ad07662bfc58084931edd08b613982551752043c02f804d09461b2404a85590c7a177c23b8c7700be01341398ba904aa128c364809500ae043c286822d1f3b0bb43a8809a88ef30742b08c611db2315a116c27304aa2ea4087850d045a148c6308b2308ee308a2c9c59318ad3cce286841118d531de2ac863d0bbe09cc5d4850d0822043c02f8c77184a3ea46378ed9869a3cca089c11318492fee5918b1107f62bfa5f4c16702d2316a139c273152f095c7e5491184ae0c7c198833517d11f7e76c809486e3091c7a8427386e2043c251827318a9164e2868069152e1f8a139c561181a143426284bd08b611b43ee87df163a292c04d8253183a09cc102891086e3043c2c98f6106e23c0c63b83831ead164e7b0810f0a1a0dc42c98c13182a148c52887eb0fde026c1768bfa8b27059c02f804d06e23e2404a8f89021e143426284bd08da3d5c2c9845b0fba292c58f82ed1e8b148c7a28c248b27156431e8591021e017c286822d05da065c2c98a4c9f1f17547b4c63d0bbd3d5e2868c6b18da148c52887eb05da30847a2c2531e8931e602680950aae18ec2a38059000a3d52107cc07041e2dda63acb81041e3072638c4c5097a08f47e0455f812a155c2ad863b0c56151c2eb855f06ad2fae086815d1f3e2fac1638322980714345f9c06b06e90dae02b836a8eb7309c1078b888b2712141054371898a12f41b8455f800e01622a8cf991f390dc612c8fc0821f3d84087422d8ab618ac2c38c2700d218c460a83031f1201341168253031e08640ed8025005e0ab415780f5177d0d86121824d1811085612f8fe4821f3ea4087411398ee0854125838300be01340cb845b1ea9043e089855f18ee017c637810f0146029404e8bf318762e1c19a806518b6083c612847d05da1d6c1b0836b84aa026a1b0c0a5187602745c3820f184a021463b8c13032e08442c9862b0b0e0d842298c7486c302140268f7e845f116c532420f84a608ba087c55f18de043c1078c5a842b304c1b58f4e841f044c2af8f4f04ae0dc418f410f8226157c63b837f00be01340b38251012a156431e856f0b22177c0878ba9041e3092087c1130abe31dc1bf805f02ce013412880950ab218f42c88c13021e309423e82ed032e0842087c55f022631dc1bf805f02ce01341288095021e30ec03482511eea086c10b819b0452300a087c0690ab218f429a85570c7615442af805f009a094c117821504322e1c10d818d006e01e403b8361021e0052630c50d00d63fc41ba4c1188aa31e2600cbb102022f822cfc0a50a710dce03583728ac308c4630455f9f52157a03cc03700f10dce10c803306e5157e1e985611eae0f4c2af8c23022631c22afc1131e06017c0b48561047a01341e98253186e02942af456182260f4c6398f0302d2017c0268c011846092c7b48c570646158404a85590ab618f431585910b0e30442cf4561814602942b08bee9ed3308c17685230ed61d9c04d4c0182260f4c6398f0302d2017c60080a5013a30dc1178b849eaf3f3462b455f812a157c302862318e609741298c57186e148c24d84851ee930467a782c7066a3f640808bee8b3f092c608859f18ae0c8c1568f568b3f30440cb824b00be0bb42cf820a980301340348631043230440cd824f18013d5e0268f5098e3) (q (ReplayFast.packedGroup 6 0x440268bc5179609d40348f4d04ba086410d831f06460634211427580220494041808f010a29442998bc6824b3ea4092420f846200445e28bcb0482083c7a74125824a09d45d5808504c20c8c15e8b99010a098419182bd002212d213ac085024a09ce1308323057a00445e64125810a132425e812504e63d2c4108b711daa0cc41674273814a028c04280110eb22f02092c0850a1a132425e830f047a0c7c191827500ce3d2c0928f9b059e00bc198821904e6300213ac085047a0c7c0088bc5048209d45e5430f810a0c3c7e68f4b010a04867cd8120861f08c40088bcb17aa2f14187837d1ec22f5a187c01117aa018c042804d012a15142ad8a51178e18ac13285871f2e0c8a118c0850022132425e8257063e0c8c198830f059d021600885611f520212116c12500620dd2107c011009a3f9c60180311e762f445e58bd3178a2f1c01e80a500b2151c31d85830ad23dfa042c477010a2ea4528850d00ce04940588f4b046211dc0428ba914a21434033812501623d2c008813f1752083a042c0110a1a021411685d70a1a019c09280b11e9608c423b8f89069208b42eb85110aa20df41bf8f628aa32e3c2868067024a02c44108f4b0ade018c2a8456f976603fc5cb45118a1a019c09280b11e9615bc3f7422d88ee08b45d48a510a1a019c09280b11e96291a107c511041e11f43ee451192222efa116cb010a1a104423b8f890692167c0338f4b0a1a04940588a4b08ee0d247c4859f1e96164c2868067024a02a426484bd05a620847b3822d0a222e3c2a8c21b0aa1164e26384bd07861314236806318e62eec6378f9907661f2a2a8c04d1ee9144661b8ed7176614440318f6e845b167c7a588211ece013411685930d8a01842a8459f9ece00442868bdb17aa2f14042845b00c600442cf8bca88ef1d6c58e80671e96143423b4b1d80222f540088215178e11ec09f475b8a1a1d6c033812500462c7458fc26301352c763ad8f4b16020d24410850d00ce04940588fc304be08b41184b01802214340424821814602947bc8b7c845b0d341bd806306c21434033812501623d2c02680950ab2156c31e862b0a6a161c116882114972ebc07f8b90904314340338125016202a47a5804d032e005401c8b8b055e3d423adc349002214345e58bd50486018c3ad8263093e113c6258085882202123adc34900222f2c286841100222f140318243010a2f5c5bc8bd8869300442868fd509460d245d482550aae292a1a4c0110a1a0d243ad806b06ea2f4c01881248eb70d242518011027e14342eb80671e9604942ab80b104a61fbc3ad847d18d11d6e611856f8a1a019c09280b11e96004409f847d0add1b162868067024a02c47a587ee8baf00445e943498a1a104425e84a3098a11b47c48011009a143404286c500d60dd401883491e762f6c5eb8f950706148c1ac88210bae18ac2ad8095013a3df45b946c5897a128c262846d1f12004409f84c9098e3d9c5808f4b0aae0b4c1e182530b2601843ad847d1f3231bc5dd85230d891d6e2868067024a02a47a58011010a2efc7e48c15055e3dbc051809d0eb52c0625e84c508da00445ed8bc517ae2944291845b00d2094c40f809a8aaf14342ab4a5180223f42525c011027e2f6c6308fc68d8b0ecc5854593897a13142368c250d8a164a523c011027e15bc3f7847d0461244623e8bb08fdf2efc3eec0ff174908c61188bba8eb72fd435a8b888d8b309c22d8c068b27309c6038bb10a460abc505456f841e2ec22b4c45517b115862b48bcf0a1a019c7e9455780ce0494011809a88ef04945dc80b101fe2e72118c0ff173d08b67a58bb10a1a019c09280b1041f03fc5c9410f8ba6151a042c16b02de2ef47a58bd68023004405180a5010a043c5be8be500ca3d3c1328f3d0d89043e042801101462442042c011014a043c042820f04623d841168c3a8463043c042823100ae09542c9810f0462083c28682ed0ea20daa118c20f021e004404e808504622e042b08f7d18ae11f460685610a1a131425e846d18aa116c58e42318a1a043c10782ed010a294452684c5097a11b45258491182a3044636420f821e004405280850a1a083c5be8f61185e30fc60c8065187618c42918c0904623ddc58f423180220294107808516fa019460c8631098a12f4232420f821e004404e80851ec231d410780571752095423b8c24841f004404e820f1ec202143ad810f04623d5a249c277013508c628684c5097a116c23687dd1e8a2c7a042c011014a128c61a84a3002202945be80650a1a043c1188c2f05da1d3404d826318123df461b80870106017c026834d010a26ec76b80fb01ea0eb405483570236044e7ac85d4810b128c00880a5046230bc176810f0a1a2df4032874d0136098c60480a317ca020c042805f009a132425e82ad05963d4416d8b010b1500460898f4f0ade00440898265063e0c8c24f8325055a155c7d481e901263d843f78493181e304a3f7cc3706fa30ea2b7c7ef18aa1434208856f0fde31aa2b7c56f05da043c2868a5100220ff45234b018c0a06142ba812702311fbe3f7856f002214341c08b010822316a580c01107020dec089810f05da3d8410085130a1a31bc7be8237170e286610f88d68fdf044c3f78c3493f327e450c47ef8022044c1c08f61187515be008856f1e063d8c1c18f328bbf) (ReplayFast.packedGroup 6 0x142e028818f0a152e5e05080a719012e4e27285268573244475e42b1856212ac15c4b9182ca02b408a4b8b802a1522556c19104462ab25c4c4f909a12e1e1c1845106b10aa614882ff05512e1677585ca96fb0e245be4b8187f62ff420c8b7f8ab219225becbfd074617b43234b7984f60d1a5bbc52d0a41150626e854081c70e641f240dd81c6006c06e4b73830210625b7c4d30a5614825b5c4cd07d52d9e1fb841896cb0c1c1794b5f839e0aaa5adc48f0a492d6627d83c2859b13ec1664b558a5e0a042534b53850a0c2c15a4b4f85ee14825a6c5b71dd6057a5a4c3f307c92d1e20e8edf0a092d161fb83d89687017c03186c907163c342fe4b1d895e0bd2361c52f0d852c0612e831e952f14bc2904a518c12182c101859b074612a42824a47948e0a7a525c42f085a00d2523c4ab0a09286626a852093f31414488c72b0655208606b82aa902f032c09b479d8f3a120c40b413582f204d23f7c28705e91f7e0cd82128fbb09ec19f47cb80be01740bd81348eb716dc3acc59b0a091b261c583da8d8b01442ed8f851eb63e1c00581dc8d6b1b140b286b48d8b1b146e9816d1c651b160b5816702de375235ac16902ce382a321c34d0c7f0d6408780588c7b013c1d9858b1da603c231dc03d0c67029402c463184860c9c2c78231062918ae05b80f48c4f02dc08f4625823e3cdc05e83e28c47151c02c414982921482310c3390315187e1f885208c3b01841248bb68c3314dc0ee461781be0fc40ab45f58bea077a153c291054d1856198831a8c1f0afc18d44a5894a1482306c2ed02ce0452302c3010471180e1a583568bff015418745f59f060d722f7c28705dd179e1d980f0893714cc24d45df877e03ea2ebc2ad1edd17460ce81d48b9f136426982e88b8b099418d45c39f0215322e0c5ab0b41083611f821d03223dcc10645bf8ab2105a168cfb303b50b2616484c305a116f60288f548b5f01443ef45a9849e3eda2cfc063189514f6029853c827f014409f459580c22e6a2c9c2431e2116460298fb48b170df47bd407980ba01e22c3c2471f21160e0088ecc8b0301247684059809a016208ac05f0229076e02881da841b0184106411780be045a08dc05f02350d6e029835a86b3014c1ac435780a60d5a1afc05306bd0d76029835c8233017c08c41df80a2077a0f1c05103c5078602881e081e3013c078436980c60da2108c06104210db6031836c8aff18cc2fa457d8c6616ba2bcc63f0af115ce31586168adf18ec7e7450b8c76142a2b4c5d10b9d15862e885bc8abb17442d4455b8ba215fa2acc60f0c19155e30785fe8aa7183c2f745518c1e15f22a2c6250c3914ee31286148963190c258448d8b8a123229ac5c50c3114ce30286228a63188430140158c7a0052288c63d0b0112c631384b0891b187c24640158a6a0052285c531002912d6176816704920c5223bc25d04310dc60288370889b01a4774444b80d23b8a03fc06500fd0aae26c82aa86df01ac1b741ed80ae07b210cc0690431084e0348212842f01a410b43e58a1a0f921f3c50d07cd0fa628683e887c714341f140fb80aa03ea03ec06500f901ee032807a8103019404040f980aa03e207bc05501ed108e26a844c87d7135422543ab89ae0eaa154c4d905510a9e26c82a686eb134c285411f80ce047a1b2c50d07d50d8602b8eb6869300445b5434580222d9219ec01116a50c5e0088b46861f099404d4153843e09ba0a8c1530a3e054215ec33b0a4109d613a812b0252348213acd4f025a36da07ac05501e909ce208841307320fa2118c6050b85048e126805102ce30140918f50827f09340b382ed1ea20c5c091c5870c561702090c3450a320cf204ac3fb1209023e2e285e6810b2a5c01fc08f010a004401f8b6680ef005429d858a807f018c086813f1e96019c0088513099212f42878b5f16b22d1c01f8243009e05ac1a18fa5169a04841938b8f0c62086c1698f4906ca177a01fc0631e8204ec09386b51e9600442868b59168e3ec45a18b450486013c0b5803f024601dc2a9863d0ab202541be841116d5048e008821b043e2e3c5aa41219e9600445a38b4d024203f45a2412180222d545ac851302462d0c11b821f08f62dfa047c085021a04fc033801116ce128c5b7847d16aa094c1a08218810b00445a4801116be02141768231011e2ea40088273024207c45ad412180222d64289850d169e08cc090427380223b3a042c08f17520212118c08f002207cc5ad408f811e083a0c6c0691d91023e047818c8417097c24f4121843a235a047c121011e3d3a0eec05103b9023e10a808f024b00445b3408f824214342088085045e08c4286841102420d8402f801116a604947668051032e023c31e85850b7e082c7cb89f88417015403282ed02ce017c1928c05055a03d400d80a9023615cc31085950416086c03f423185da04842898237002214347668a19168508be0088b58845b157404a420f80222d220c6c01116bd0486090806904a6313a092c4c9097a0b4c008850d16a62d1c5af8ecd0d91048604284a31fa2004426284bd16a62d7c5b38b6f05da11f4236822f16c9023e2c8801116a62d7c0cb82ed08f60842042cb550023023c042801104c2155a047c08504e60046286801100d608b41078011802208c47a780851e960994090401184620494041808f010a)))) (q (q (ReplayFast.packedGroup 6 0x16940af4c8385be31aa31fc013000a18fa621c055190503ae17d861e81cf03ac0738c42994b13d416e86a499270a0c18182d2990731dc6418c9300aa03f46524c8380aa331c63bcc770202040c6c74c779b6203fc6ef4c758202393a639c18b18e30bec0c34c6180aa32bc6398cca85c70f241e5841318ee0b8c64182e703150b8e2098023002e31c406f82e305b23182638c05518e232bc639c0fd192d31c602a8c7502063652630c41318e2026402a8023002e0c846308ce118ea040c6398d9499c3015465782af19f9320e02a8ccb18ea378a63bc3cb0792104c638805718d631b463b8c6f094607f263bc41300aa1c9c35887c898eb008c00b80ff02020b9c0c58db918e70b9406f4c7180ae0154011801719be37d407f81011ce236fc72080df05c6062a637cc6f1d62114c7594c6f88aa116c75a4c6d89e23c722dfc5bf0c9131ae04c805700aa0b2427a86a5063d31a62b4864a98b70a1418584e90a52191432585a30ad20a7462d832898c31c7c0c0870c98bf168c14f4c5b8356099c0fc4c57855e395a62ac0ff1b69313e0778dd91bca11546f04c4b87de148261fc0551c0633cc0808e4c9877015c02a8291059d30de02b842b08d130d61c48c2f1dde3b9a617c0c91e4514f629e81dc9857093c0ee4c2787a6046a611c165015a03c2610c24703c530760b580f09837060460cc9110a0d26061a7836e9117260406280c91115260642780c7130119be60c8657019219ba60cc0c7018a1b7a60ac05501ee304e014809a9823137c2804c0f89f613425f2c4a909562f92606cf2b0541302617386a4980f10ac76e40d1852603441554c0586160caa5f7cbef061930060328069039e08e25f7c06500d209ec0e082348c33186402c4be98bd217cc1da4bd7890a209a5dec0c1074519565de86548d6701ac03383ef07cd1ac60778e048d4b14b41ba46a18ab21072186c30d0d23122c5eb467b83920faa33ac62f0b46057a186c6bd0d610af65f482e70d220c343528bbb0d420b8415e867507e219ea33ac69b05161acc0648674857b0b8434d828b09c60af43598bb381921e8215ec2e109ae19ec17d82bd0c2d19ee170869b051619ec32a47a19fb60a7a35ec4830d791a961868bbb0d491d160e282348cbf0a14062829e861b0b9c348830d0e160b8436a82850cbe199433dc0c50ceb3f8c14f465f8daa0a14032806705f63af431785a3053e0304064815907e21d12186c2e70d222e7c032806900ce0b8432f82fb0c2e0ce419987a1176619d417082fb0c2e0ce419987a1012e01ac0328069005619ec5f7830d1802089c69582af1aa530066fb82af1cd50c3618681ec97df01940348e79044e3572186c44f02ce0c345f78d611ab2320c2cf8d5e97df113c113804119c239f404e86431cf519ee17084850cf51e86032820517de0bb45fb87a097df08145f787a18e5e19ee37c8fe31059197e0c3865e8ceb34d46e88e271c520abc1138e2503e2388232fc02900320b8406c82e70d222e7c3d0865f180219d4102868a8ceb196c33a8fe302bd19d603580690ce22f3433d8c051bb603bc1e28674980b03f46fd83d31bfa0f142064c0180d2019c34582051ba2367c07e8e168f430b84014801901b22f0410287a097f30c4476347a189161e825fbc223043a35a25fac62f0b4620b25f7c06500ce088c10e8d3697d7354410f8e60978301a45e08beb025604b46d64beb978201940348d150252351a5f4c09700d60c8c01f4bd7890a1e825e7c38b07452f36035806707da2f5a338c671018e031437146718cb603243384bcb9b0a342c0958d868dff13bc77b46918eca1ccc5e686ff0d2204443f48be907da1ee45e7828b00d6019c065829f0b42169c76085531e461f3c1cc883306ca0c445e54be98eca2f3437f869102221fa4399806b00ce2ec41f383e90f9e0fcc1c383930f7213bc07780c7076a3bbc1d146ff8e660a2c17d806b00ca00a400c806705c21bfc30b8333067600fc5f4815901be135c2904be987e20fbc3dc87e9071603245f2c3a317c30a7c5e8c55d0be1185e03280290032019c30b4bcd80ca00a400c8067179a1a4417d82e117c22f443608be50672185e30b815097cb0194034806717ca209c1028d35044e389a5f2c06500d2019c6998e21043e388a5f0c2e10dfe1ccc14581ab03ea20b42d08fad05ea2f843608205104d2f8617d8bd980ca01a411b4bd787260fa25e8c2fb00ca01a411c4bcd979a2f44093806500520064034806705c2036437f80c51a1a366c1118d9e97a3049c0328029003201a403381f505c2036437f80c51a1a368410f8d9e979b1b040328069179a1b0417c806500d207d411b4bcf85c21bfa5e6c27b04692ee617e8bb897970fcc7834bbb85f22eea5e0c06500d2019c69a8e17025e367a5dfcbbf0e720c1c3884bbf860a0c443ca464386f6190a5dec4850d152eee032806904f608da5dcc1c104712e760328067045708ac5ce4bb589c62ed2115c22b1b6604b46a54bb79de2191a5cecb9d1c352ed615a85438a0a150c31c4b4f89b22d3a5d9c4850e5d2ec60358067175f0e641f44bab8b820ad25d2c4e305160c147804b9f805203d25bcc2f916f12e766d1812f1a7508ae094812b1a3506a62d1822b0545069e0d381a909a12e6e1ea83f50b8e182420c4b9980fe0c0403e436d86f60d341af8f8f06d9) (q (ReplayFast.packedGroup 6 0x10c421949078802241a796c4e701de0494136c26d07692f76297862d0c6e3b042ac8f2d08320c0c0b88bdc8eb314bc7f041c797fa1d6432341b7836e071c01a4fcb890a2a8a490c921090a2ce2495c489090224aa794c4e31e513f262e0829e881308b429884089f8f0a14064829e9247248c59d4155821a055204ac3f701293f167828b85970a0a7a7e1c5a30ad52dd61fa84188bfb0e341fa85fd16e92f860648be097d30e245f44ec59d8a14127e0c0bb01f13e067c083d49f7f18247df40d381a6074c1554fbf87f6105a7ddc38d07ea3b9a7dbc3ef16dd3d060648f409f6b0fcc20b4fb181922f3a7d5c4f908d13ea60c0832e9f4b12144614f9f9dc214127c7cf8f0916120c4814f8f956a12144774ad195a23cca5c4c4d508562e22564cf8f1591072e0e58422922b24545904f9d89ba138c26f8a0a9f370e3477349919f36266c1fa89909f370fec1fb8988982317ac6084f998316185a7cbc06700ca05627cac18b02a93e4e12982129f233e44241848511fd3e46496848b15b93cee0f883749e6f3cdc79d4f1f870e12bc78f4c0d981a14127c7c485090623d278fcf1f07553e2e06282a29f130fec79845fd8bfa15fc7734f818afe17f276aced505453dfe5018f7d890e27727bdc48f094d2b26564848b12353ac624488ea80eb01d47584f7986162ff22d2c0c502ee16927bbc1811ee522f624288bc9ee717dc2824eb1850a03147588136837310bc0dc83ea88d714140d5846a95b3137426f8ad89edb099c6db453f8a7e140a7b3cee10bd53d9606483a29ec7120456a4f29850a18a47944915890a24527b0c48312e13d5e2418ac09eab03245e94923890a248a7a8c3fb0a493d162408f4489db0a1427684b09177122445d490192023d442448af49ea31214480c9010902240a7a7c48511392f1e1c48bc71df13d3645e848513613d2e457848512cd20fe41f88a09dbf3b7c75e4f49850a3f727a2c48511cd20fe242883e9e8714ac45c406d80da04e27a0cbe1185d223644688bb091226a245cc4f505be0dd2446c481090a22e243ec87d0906223279fc485090623ba79ec28505393cde241848511f92b462428483116123ee79b8ad10912121c47d4ad1923e122c5684f3b9256122c56d4f378906120424288f69e6722ec24589769e57011c03e4f11890612045594f0f84ce08ca786c0cb17a72f945e94ee384fa3b8a2d2c30b0b493c0e7818b27090e2b22781c48309022b1a774cee916713c06241848115a53bf6241896c869f0d3c1b74ef794a2107277ac975090626a21d2cf1907493bc62438a789ddf0fec7874ee9890e2b6a53ac48314e93b96240848311013b8e0e28232965312045944edf850a16c276cc663102e1d0a5cbc2f9172d3b5e23585049dab3cac2834ed382f221da768c40116092e6e0bc8b9a8eb313743ac4ecf85b60b22766c30505713ad618582b89c2f00c45f94e119c220cba608cc111359374614282a09b6f2e9c2824da189d20c2c293454181821502613c4e30a052fde143842709be36da5f5cef50d912f6e0af8f2b0bd50dce12f8372869f0d3c76e4bd59dfa149a5e9c50517a318bc2c8c5a3040616425e3cbd1074516962d28ef895c30fdc1fd8ae088d711ac317439d873a13425e2c48115312dde2698b768fdf3b7c28341a58fde0694416447f884e124423f4b9784f608ea3adcdd11d7918f626e875a88971154225461d838a108a2ebce17074d16562408a848b27267424089a08b233c641d1458b89ba138c4a144c7804a368225ec1670c3910565fb8bea869305b431e416982d2309a1a2c2490b290cf605385928497092c2c8431780a6162a107c0a5172d04961858f0680f3027403c408580be018c5ea8bd300c22f1c5d48bc51fce2f6c26284bd1d69009601280990432008c79d8f6500aa0c5c10780ad068a009c2868bf3024a0dec0428057067a09042638349082a0eb40b2803f1f363e942eb832298030bf460046bd89161af23aaceb70ea93b2622d853c9d6f017c03087ee9d6b116c236879c9d633bb414f4e7d89e2302273cc4cd08d139ae052853c9cc3133c167441b82e2106a31fc34b06b514f631f853c9843065c6104b3f860a05ec6d944eb89d613842738b3e9caf063c12681da886710cc01a444b89ba3cfc29241a18342112a05ec0bd07c23ce2719c3df082106660cc81ec9857116c6154e2980aa3792713c4b909660f0a320c6410a490cee19d818a9c4b0f3c2064e118ab217326fdc0551c21300e02b81f8829b37ec0a6458380ae13dc23444c787e601540138023098e12f4286831718063cec1e183b30b061efa711c18f03b5388602a84cb097e0f0a70bc5f10aba0a8a6fec17b083937ee011801705fa0c0406c4cf9832e16f2123c2471f15053600b814c845f0c6c67c4085810a08ba6fbc023002e136426b80de810b009c60180848e9b057c3a64ddb9fb6057a6eac3070ea5374631785a31df136de28084b10c591fee3f984810ff5368601180170a5e14845a782fb01b1367e21583ea9b371a340bd878c9b1f16fc292446b8b460a8a233c46b097e119a6b4c00d06bd05360a6807a9ab339fc10f8e8c9a7b34f470e812d1a9934f609781291a79354e27b8c369aa314bc7724d4f8666062a6a5c5f70a0d351e1838f2c8ceb19d4283468389121a0a69bc0fd083134ce0c58c4299c3) (ReplayFast.packedGroup 6 0xc8c368828b06222b8c159845308b63a8a0ecc4fb03b23d5438b41d989b602d4282862f0b46076417d81fb051218bc10183b71f621eea1dbc3f717b90a2626d85050c5e168c3d680c90e9907ee17d84b3004a0fbc54b41d98cde3be20c9c4fb051102d605a87c303261c7c27d828903b202d41e287c283b31ec437784a11eaa20020c9c1d9094220040c987f909be02d43e18057078a1ec40fd81f903560edc3bf82e10dde03241428c0c876f0ab4250832508d60ba20fdc4a11002099c140877f1d7a18e42b48329060a1d4a0ecc4a11002064c3fc84df00ae07f40fd827d03561adc7a486ef03920f8a0c9c0b50f8613dc28540b583260edc3fc80b50dde076427c828985ae30ea05ac7fb076e1fe40c983ad0942200402b842b08ce3eac247871f100e104c14280b5055e2b8a05ac1930a7e0a243bf8da1016a3b6a29fc0571cde0ecc73843b783260edc0ec446b839207043f984890d6d0ede0c984a11002138402b8055076e0b6c16b877f0dde3afc31c85690a7e11bc3f98edd099a12fc169830306520cac13380fd08d607e229fc3b70942200475f86390ad218bc2d182db0efe0b5c377818b0326138402b80550a7e150c1818ed5053e06ac14181f905a609f425f86b71dba06bc3f9454381fe03f4666453f80ae14fc195826701fa07e40d58ed4876f0edc02b81fd04fa1adc76e83e389121fca1dbc05700aa133425f82ce8677015c14081fc8513064c16d81d981de1c7a0c9c4a11002138402b85050c5a3b040c987f908ce123c0ec871f202a0c0c14441d980ae064c3fc8467091e128419d8800832712841d683cd10021384282862d0be607640c9846f08aa1fcc1db83b91dba0e1c1c683f313020f8a285cc370ff50f8e3ec83ed07c50cee4038ae306221d4a144c527100d076614481d905161d4a150c0a501460cb20ecc33b0ff237ec1aa819308b20a240ec84a1075a0f3440084e10a0218dc2b6862f0b46184c314838707220e343ec83ed0a860a840518105088b03041d542a18c9a0154025850b171600e401e82a1088a1bbc3f981c91bd1142e01d850b0c45150e02a8cb08677128480b8800851312844008289202e1fe2144c71f0942200427085010c5a17cc31785a303260154403828905ae0b6c377818b067632ac6f083b702063c6219dc71f094220040c9880705120b6c3bf845b1baa3b1a144c05700aa380c164845b1fed064e02a8057193e2eb4250880109c20eb401283cd1bda064c14481031bea3764206833b18e60ce61f685208513015402b8df307020eb42508801079a327c270864d0096064c01c81031bb2062c19983391bde37ac0b780a504863f5a0c9c05700aa37cc64f8d891be20d2c01e81930dde0b8406b877f031619fc0bb8dd88327015402b8c9f09422004326804b0a861c7c16d877f0316376476b87a102fa064c1448b8b971601622a1c2850a860ada250c05700aa008c00b84a119060f2c3d88fe305ca1bbc06f80c91b113f8e641805700aa12846f64c8399063f8c38f44a189423d0c38f44a189423f8e1e480ef0f8512867f186ef05ca015c0fe80551c0e380c22a87f909e2395c25083749fc70a6c1e586ef0046005c3d880df019201546cb8d9308aa1fe47f187faa03b0a2c18282b2a03714bc13f84a6a03301f411d501780ae119c24788071d8e0c0c80a871f17f21d4a80ac05700aa13e47d584cd05a5404e27c8c3a9fc710ac02b8fe29caf015c2334077831e01dc72b4fd385ee3f4a069c2ff01a53f661f78fd881cf013c073463182c218c25f0cc2f050e2f82808c0c502bd0f5e1c6811107ad403e065815ea01b3bb40af49119222140a805c287200f03143d04fff84b2026a5c2cb85181d19ee215867a9ff7019c03583e89fc32c3459883f51645392e26084c3017d38062168edc9947040c07e8ca297633ff48034b0ba0023ffa2a4cf590a912abe7008e4b020233c21cfc3ef073d10be23084d0837b10bc0de83ea89d72ea4232849d04310e7e5d8839f00690e6e7f08aae86a30e6c1a8415b89d62c2a0abc2ff02b6055c0668ffa97ab0c1c5ea882ca0130b14268500791d6120c47050059f4e00fa801c21d06514006245848514613ffe46e848311a53ff6245848514f10e7627b839c9ff7019c01a4ff98a32129a5d7c30b060e22fa1f3cbaf08260f9a7ecc11d1fb109ce13983e69fef0c0c7634ff58336085a1e8c5b50c520f441784ff184ca127a46ac3fb11a924be7f8892e9fe713a45a94fe194da0c145084c0f860e0caa148c291181d0e7e1f7839f023a0dbc1f449d586de3f82323c64713a93fc65a0820514d93b161f584cd085a10bc15580cd00690a5614a8ec49fdf0aec2684fed87820eec2684fe987323f82485c91d122e0fd44854ec5852e00d26f5ce6d076637aa571c4dd1d89190626e864093ab288c18889d495c32b845714fe7860e14a43af82f2962b2b341b18b149fcb201c3f583f50fa126e6183830b13712b9e18382ee95c72b8c2008ae6938b285418889c68c8f0c2c18389c4816b15f432340b3816602d42684eef81923bba7f1c4f108d13f861f783e29fbf0a1c14289bc9fbb1d4c1fd87469fb72fd42f54fd9873e0f92585c4df16153f460148fd09fab274c0778a8c9fa70b843614fd18032037c7cb426d89ce09b42924fcf82e217da7e6c48712e110ce24388fe8863))) (q (ReplayFast.packedGroup 6 0xec416d818b07c6207c3c8818106560c0c80a43e389c2015c1fd8641091e395c222878487630acc39a87270c82123c72b42839d7e18b476084e100ae01541fd8bfd0c820c0c24782d3050631bc1d843b7809603ac1aa81d907c60eda1d8c05700aa39d46fa8457076212c21f1c0eb016a0d541fd8641091e0ab427f8b5505d10ede07583551d7e18b42f984e109fe03bc1e683b70cfe0f8c7cd87ea876f0e1c1c983e30769076605a8ebf0c5a3b0427f841300aa0edc0ec83cd01de38141f183930cfd0ede05a84e109fe104c02b8055076e1cd41e682cf08971d9c26782831bb6401c0608693083f0fc41d543b79d7e18b4760805700aa0fec5fe86411d3639c4181848f08960b24233872683b3015c1fd81d917f90d5607586e506aa03043e884dd1bb61d1a1aac0eb0fa2104c1aa80b50a163f3c78b435589fe0f8c1e681fb87260fb41d540eb83f61f340758023002e0f2c06f40eb83f61f3437280eb01920f2c3d440eb83f61f3417183e30dca1f44209804b016a03ac1aa86a5016a07ec3e886e50096104c3e682e307c603ac17383558e320a143ba86131f8903ae17182df00ae015462182c9059e061c0758303099e0fbc7ee83e5021a3bea0fdc0b503f614a437d41fb898e012c05a805700aa07ec277828501de0d5417183fb07961eec1c480c9185e364c6c485e90962107c22c8469103d0d560fd80b506aa20ba0fdc4c70826012c05a805508d60edc39884f703f611b416d8e0488db03fc16d8cf683f7142c41784e700ae01546e68dbf03f60ccc23682d28a170154630850b1b7204046ca450b81fe040c6f144f7816a01540c5878d18c206046dc80ff1bc511ae05a82e307c60acc23582df1a6511ae01282dd08d5131e05a8023002e037c26383cb076d131e011801701be03641f88df7018202d4171882f0df61d840af85a11d822ff418384c70f1911b602b84cd0ec2057c2d08ec10a4a123c22d846d10350d5637d828501de0b0418887608583139c5db8bfc83f701540fd86b10e6107ee37d882f00ae015416482cf06060a0c78d8bfc83b314fc73840eb850e3f72025c04b01d607640fd84f7075a104c38380b50582060472e42c181d6062a025c0eb03b207ec27b83ad08261c1c05a80570096062c0c08e4080ef09b432286490406156469b8f22809703ac0ec81fb09ee0eb420982e3105e1c1c37d864f016a0154025818b0302332c6f18e4f01fe142c07780e905d2191427c82c10b46206c72a8e5905460d5401e807689ef03ac0ec870703f60b8c37d80570f9a13ec3988c5b105d07ee0ec871303f603ac01180170796142437741fb8f9a13ec27b881b078a07ea389c1d9016a0eb41db80eb03b21c1c27a80b507f61cd402a818b030203bc2848dde8e0f02d43c682e309e61e44326c3fb0ee907660758023002e13fc32681d90eea13ec1e282e90ddf037c69941d981d619340ec80b507f61e42326c0b50302193235bc30505e1193626d8b47016918a635086368c470c143b344a1860e1c1a0ecc0b501d6136c02b818b03b2128431184fb0eea104c2224623894207640758f27031613fc011801705d2310c06f83c50c271dd41858718894303ac0c584ff00aa0eb420984a105d20e82250c1d909f203ac0c584db016a19041d6841300ae11143c284910f0d1116793864104a206047208e5d199636dc1c1844b1cd5076626d80b501d607621d0ce0518ea33da0eccf770f2103ae26d80b503b203ac30983a1088a188c3e887eb071a3afc317862d0c6e168c2f98559076a106407e864c888b076430980eb098212841f686230fa23afc31785a30889188e075862307421904247805701d613fc0ec846709f9188e1d080eb00ae015476783031e4d12860ec84a0887713fc1e643af850a401a178c28705e10e8630980eb03b2136c26083e307421f447ee8287200e1e8433980c101920fbc1d587a88743188c1d780b507f603ac0ec83e30c26136c25f84c11d7e18bc2d182030ece0a1c416815f0c5206ac06080c50d260fbc1d587bb074210ec1f588128c47184c05a80eb03b213041f1862307f619fe75f862f0406168c61787bb07da1116222864d82be1d9a311c1d901d6184c31187190fa2136c26085050c5e168c2da8fdd02be03243d487d107c60fcc02b805507da0f940868fdd050e0bc41818ece8c471f441428bb506223f72309c0b503b21b9402a84130e020fec3098e0f01de3a6c16d86ca8c2702d40ec86e50e020fec20980eb00ae01543098df50c4617ac31b8559016a1b9438083fb00ae01542098df519be040420c46238dca1c041fd80ef0d96190427c84510ded184e02b844b0dee119c24786408897116c225453f80aa0abc70240eb83b202d407586fb0dca14a617183fb0e0103ae0ec80eb094312841e6450b89b614a429282af08b61cc427c881a894307640128023002e0b8c28483e301be11ae6218c73030e0fbc5bb43e3816a3f941fd83f70f7d03ae1e581d90f9a12cc012833b05b61cc4077852f01d602d402a8023002e1a3406c818702f203146c343b7905e0fec3e642b38e320fec39a41d9878a0762144c713090e1c8a0ecc4f709f613cc0ec881b03f71bec3da8023002e037c0648731105e026402b87610646057c18885a11b7a372c760845b1725076627b84fb09b6076437b85050c5a16ac38086cb0132) (q (ReplayFast.packedGroup 6 0xd642ed8f5b01ea023e15682c7184232cc1e98cde80e70d341bd802906d217847c2835f00e30eb407b4041844632bc0358cad069a019c64d838107a6019463e844f00de0e042f08f8506b1003e111805300d6019402d806900ce01040c88b9f00e63c9435a8071193631f46508caf195a0f4c1c0834d001e01be1b483771951003e12483d305da17942f1808f0b2e3d7c1b38169023201bc007834480e306446368b9f00e6113c032802900d2019c0388c8b197e33ac1768249014217547c68f59155a2e4466a8127025a0a9464b40a180d634241a6837b06b101c60b5844f00d601a40338381076601c465e8ce905da09241ae806b00d233a40328c890702014c02d85d51f0a3e347c38aad0142334c0fa8cee80e3113c0328067062e17547ac80e700e231fc17680ad02d1039e18b85d90a62067c1d9838102d601a40338cb5015a0f4c61181130622102a038c44f062e3e141c0816b00a6016c033824900e23e1c0508cb703e6128c2334073889e01ac032805b00d2019c6428cfb1972338c7928ca719fa01c60b280ad069a0dec1d983d306920c5c1b685d51eb23da40b4811706d2081c104807100e6039a0c8c4f105be0af2020c44f0446025c03580691066110402084f90eca07a41178fab0f1e133418382d319f6338c66d8c1506f60d3412383ad0ff101062208833089e088c399822f0f1e0c2c174806b19f60d341bd806919c60194642873305362e7c65380ef06be17542ed85111eb6091c66d81f103e6333c20a8041032206ca220c833088213e415e44418e661104403878e88830c2c67842cb85f21f7215ec1e908d21334165422f85b60af2089c06900ce32d46508ceb062e044c0b442238e2a1b442788f1d1cfa0b9416f8441089e019c65d806919ce025c00c802b19ba065c12385851f1a088c66881d5043608ba111c06919ce065c0338cbb00ca321c04b8223045f0d14117444180d2339c03281f303e233b411a8cd1043a1aec2208d008e2b1ca4402887500d601946438d031a020ddc01482df079203d438a879701de32aa402c82709022042368c833102220143688411179a1e943dc83531a011b460338cbb00d6341436883fb0fd21f3c1cc836490eb3c7404b802b09ea127c0f68d0708a63372394c81d012e00a40158f4303da1ca466e8cf305ce03d465582af045d20f617e81c10465201e5dd830c90030f7c20641df831e077a3fdc4e31f423cf23fccf8306bd1fce27189108cdb120c33642778182146c28e84d709b23e5c33841e584ee07940fe47eb893a026a3ecc49d094d1f0e17087588f7f0c1475c832904023c3a30fc4d70602187a3d8c1cf1b3d1eb617481f68f5308fc116433989ae143419c4785808e01fa380c31105160bba372c7850dca1c023c3c04500fd0a9e16b82a68f0b04bc380477f849a07823b3caa9143e0c444e8475387063b223a6c09d00b11d1e12f82188e3f0b6c0f481f68e2731a4602412b8256347a383c7071a2504ae6da812b1b491c1e6ce812b1b551c066a481291a711b960968e188daf069c10946d19a0a0f4c68146b18202365a1aac35519463242357cd8502023232356c06100be34d2352c0b701ed003600680130b791a4e0c0817910e519fe33f8a9f02f221ea33fc18102ee227a32bc385082d179e0278051056d149617c827b04650e4605780f884db032462f41b19dda3cba0d6c8f5035a06c429288fd0bce23c44708ebf0c7215a431b85590ada18bc101826d116206046178f05065e23bc121839116ea23cc1f683ab0182042c01d8439814a170c02c43918362132c76e843f11ed06c629288fd0bce23c475f862f0b4609b432b88b0835b09b4458852511fa179c47881ad11ee108c0d58ebf0c5e168c32b41ad850209b4458852511fa179c478846f11f23afc31785a3035a230c16d81e90cfe07da0d6c52511fa11bc13688b10d2606c40d684390bce23c4077826d11620a1429288fd09c21abc3568ebf176a18b42d582b7049a07742c28f29071e0e4400a469384da22c42928edf11f919fe0d58657905a234a2fbd00b11a5179e29288fd04da22c41e28f5511dd14962f388f111ea149413688b105be0b9c46188e1050a23fc1858fc501920f1c47745e78a4a09b445883cb11de0b7c46180c909de23fc14282e711c203bc7e48b528a4b09b445888ff0a560dd427a84f3118623c414288f501de0b0418888d284db149447e852b0a4a23f417288ff0bce230c1ba84f311e20f2c47a88ef07f603bc1c4826d1e5a123c5aa88e08bcf149447e852989ea14a2292c53f0a4a23e229fc67b11f514a616c8f1c8a4b11bc76588f689ef137c2488524898f14347db446d8406182420e446b94a60c444fd44598356108a22bc87508ae3d3c41e44578896226c240889c889709ec17c81c504660fac215820b16a90b5616a8f2084ff0be413f852f068511161208e6a87c713a45db8f0682973c047744149829605221dbc04d1fad0ec60b685e686ab040c0808d8c85070bec26b861e83b317dc75f40eb816a009407584ff06aa3afc31686371d8215640ec870107f62ff41e68f3109ae195c1f886d1060e354436b41d981d60d5402581d9076e0ec405a84ff08260f341f183fb05061904174848f16a90f8e75f86390ad2138402b80550e6a0b6c3c88f050606112c16943b1816a3afc31c85690826) (ReplayFast.packedGroup 6 0x78a14bc29701764022000c24f000110ce0528c7a882b0914138435d87660d72205c10118f50e6e0f98d1886f308f412a82571a26346c0cb82af03c7078c2b28c22845708fc11543778a6e0162198c3310b890db608080f51a150da60b082430add092603082491f0d0d9622a8d2484570874137400b80c233e2000c45304560004005861886c707c468c43599856347a1a9c48712f50d36244843286370c6c11c434984fa20f218dc48911150b1e163831b09120cda1a2c76714ce0c145054337940e2a9c1828a628637122418bc317139e0c4450e431786160c1c4df40798ece0c2c03c42c7857a2304468831111d90af65d788cf060a237a15ac64707350a9675e8a0684eb27341888a1a84e70a541664239847220ec06488348473031406388b2845f029c106422b849e31e2047c08f0471089606480c710a908266f28c571c85081e5ad84a683ab0c1c18589bc80b7104402d809a83670cdc0c5416993ce28fc1828a8682af29144f88305152104be77f8bce82570604708841880f30c1c4e0406782f63cba015c0d705fe0fc47cb4021803200ac0ea808f02d1003e09781b3025606cc00780790042019c32d8bc102ae1b6c5dd869b0daa081437c4157979a1b8c36a8177064a00841158bc080cf06cc03c80210412055c0d98bef040e01940338177044a0b5c372422583660084112422b8042025c0328067018e3664176831f0455089616b8db0840f008404b831b173a081c3b58021012e0c6c5df8b9c84473af47798eb882af055c32a420997de19ac5e0873f02ae0824102878a84133f4c3554079825e01e20abc06500d22ee2097c06500d22ee40ab4079801e06cc014801901b21bb432d86dd0df20d8c097400f845e031400c80290536049c06c81b3025e2f0403282090ffe05e46d88d0f044a0de4007848d0aaa01e4647400f978201946878225001e019c237843f0b0e36a40f8870684130314111412f80d6019403382750412387c0978d3e845f06cc0328067045e0544336868a845f0a6c0d9802900320364095c12b02ad088e104847b17810826035806500ce09d46d341b383162eec0ab419180ca01a4302408f803200ac047416986022f620abc6910d7a06b2096c52f169d00b6389812480432f340108065005a00a400c802b01b6037c1f78156811f09f40ea405b8a1a01ac03382728083130c2668462801f003c032806917720c32007c00f0082016c13e808f1009016e007804100b61b02050c03708e61d3429a854e80b7003c5eb8041832200a47a180f50082201c04b801900ce0c6c05080d9030a016c096820701fe374a096c01900520364382876b025a1a5a02dc06b00ca016c03381b31a1a369c6d18da51b32027401b824902c20dec1db40a1812e201c7a1831b032200a407a804100ca0064033816902a2030406f8bcd08220f1c050876b0e721f5418280ef1ba506460148f4301ea010440380650032019c104816902a203040c880de84131b6c014801900ce03640c2866b018a1abc6cc4207860e0c2c3854041900e025c03280290032019c02081690c2e054428c80c101be22e418d8bcd08220f1c0c880a10e721c143ea876b05160c140af84ef01de2eaa050c207005203d4385874b0ea20c2c0504207805203d418382070d9e1c7438d80e7080204047054207860e081c37680a10dd1081e274815f01ce168408085ab16a5064636d87110e7e1e54143815f0b8213a418882b5078e03bc3bc4169900e062a073c2871709010640381850082006401480d900d60194033816901ce09d4032802900ce06441e480f70dd231dc5e582df01de1b3a0c8c19100ca00a4033820707920f2c07b87790ee631dc5e583b3186a0b7c3884207812e019401581771a1e36c404e803705be190c227845503da36aa0b4c019005203640c881690cc906460148ca505ce03d463b4169812e00a40b480f5063606420b4c06905be05a46e182ed1b8906460d982ed032106ce0348dad0202362a0c8cdb3020236420b4c097063d04b60348067024e05dc06281851b3236b41768db282570c0430b400f861a09f400741139ab235aa073cd3d0255003e007808f061902b621584f108d23cec6cf40a181de1004705408f80ca01a43a2406f898639e2020c3cb0ce1003e020800f00de3d0c40e406f8082003c111845100de3d0c0478bbb09121b02047c8330eca025c18f878f060e127c67f406f9e862042020c00f044601040374073812e127a037c097005607b4034806719ae32cc1918cdb100e0bb439f870b06161daa020c455101611542408818801f025c007804109f20c8a020c07308220104072800f0446025c03784cb07860c8c7a1806b0fd2209c3e783b31a120d8c3d2406f88d2003c04b806e80e7003c5e6809700d20c8c18f8ca5177620443dc87a5104e1d943608353040a3392037c1e9064501062278223008201cc2088413079e01ac656834d06f6019463e83ad06be17547b4806e80e70efc2094041801e01ac0348067008232d46748ca119d60f4c05040418082003c014807301ea01ac15f8cf480e7003c0508223005201cc1b1808f01f213e415f8f1d104d023e04780a1812e0c8c035806709f20afc1638fab09960d9478e87e8811f0d341bd844f012e019c1d6835f0bb63d6c047832280e7088c1a6837b001e113c014806700e6))))) (q (q (q (ReplayFast.packedGroup 6 0x68c14c4219899a3b72108c0c5019221c20f1c0c50192219a0e7c46f09be3e8a0d9c48709062cea03ec2f906710116022807c833f073c0cf81b309062b7c1e38abe8367067c0d983a907da0eb420781e3158a2b7c566838d07ea05e410889df1dce15fc3058b7484232b340bc851f03b625ec0628db903120b746e341e38906073a0efc0c5020a3f0c77c41db85b23c820e7c19f07962d020cfc1b307da0ea40e78b3115ba2c8c0bc81db0c1215e45358f2f090e3e440628b3b033e26c20edcb75078a2c320e7c1b3039e120c0ed84e1078a2afa0edc50507da2c5424183a902f22b1431786370af2156479883d31ec604cc7c880c5033e25ea0e7c3ed0366120c5628acd078a2e6c55f419f839e067a0d9c887090622aa0cfc51f16d60aaa0cbc9b91391059e3238a1082cb0c140bb87f282b33b740e58a4a823705dc60c40f5890a2bfa066c1e908cd02fe28381050ada18da041c2fd03820a9a03fc031003e0362038c0c701922132028c03b111203144be403b818e0324425402785fa0a4c0668b5e80270bfc410400d971a0c440868b491e4d002e0e28d9e800f01fc00f836e80070bdc16a40019a3e000400380910005001e0098d1306ca31ec0058241086614f2001c00300e2000c02a800d06f6001c690400d8016004c689824108660032003cf710016004c689824118f610cc3a98d271a4a097c22a8d15048e16347ae85dd0a8e0d6c00386328007002c0098d13048231ec2198d0b1a32009c227853d0b3e0e046908d23081600ec0018d4f1a35000e157877f0b123d740cf8547183a000c319403b875a103440083dd036605640c340279a16002c0098d13048210cc0138d2708b60e0c05f879d01de16ba013c00b0026344c1208c7b1a4a11542cf8d21004e34541238f5d0a8e0842013cfeb004e0dba017c04d1f0e0edc2af8fb3000a03bc0ed40138026096c68a800b086631ec1b18d11045616742a582108027015c692800f0135002e68b8d250106002c22a8d1e801731ec017805500ae342c0058d131a3e014407a8727055e346c68c81f51a2200ec02c854700260cc469340f5805e31ec02b8d1300160ab407a8d1103ea3462028cc7b005e015c6898055001601bc02882ad09f20b3c0fa8d1101eb077c01d837680a33464017805101321852028cc7b000240541b68d190c42343a017c08300a2349c63d824f005e347c1c1853c80a3003c7ff40139eba174c6158013170d010607b80f507760f047f7402f98f6002e0518d0f0866345c3108d18800300c468f800b1a1a00041c0837b005e348a006c365001900be69083df17e500060008d0b081600bc691800b1a1a061c08e8410805f0104689802f04c21102017c0411a2600bc2198d1704aa1102017cd1b1a3e02a40008d0b00a20ec42b180411a2605b41d9804f08be3dbc1248d1504b600ba028c0411a260004685816d1a3e0ecc22f82ad0736345c68c843303e231ec688803b00b2153c1ac83b70bba113c6b440418082345c68f80511a4e116c2208d1f0002342c054825304ae345468d82af02ce0ec2028c04100a2345a017c02f00c20862020c04118f502fe22d800c808310cc0008d0b02da347c1d9845f005e003422d8d27008201843a38d1480830004685845f02da346468f83b301523dbc08082ad055e0f3c687400d8d8a00341af400b8082002c6938051804600a47ff40419a2e1104219800b1a4e010468980011a16059468f845f015200c4132825f1a36345415782ed00a2146405f400b8082344c0008d0b02ca347c22f845b0706110408d8d1708660974157800b1a35046e2208d1f0082344c22d80011a160594054825304ae345468d819706f20bb415781e3075a092c69185851eb2389408d425d9a3e0e0c0008d0b02ca117c02f80411a26116c2d7404180520104219836b1a2d010612e80011a16059402f8d1f08be01042778d268083017c0008d0b02ca117c027804104ba08b40cf8d1f015200bc13181ed055a123212ecd1f004600a41c18b1f1a4d02fe0008d0b00be0594054845f009e163c1188bc31eb2183417684b5024e18c4192841480830004086804104c61102020ce4b0082118c26580be8017095c12e8d171a2a10cc00543cf9a360ccc2e2435988be0d8468a8061076d084631d8d1c82cf159461040838736344a028c5711f66065c15781da8003347c22080011a4e098c689805104be34540cb845f06ca0772028c4410002349c1318d1300a202dc68682651a36097c68a82ed04b2345c219808300be117c05480310b0a3ecc7ac85191f0d00060b385850882000468b82551a26094c68a819706b1059e05b8d0d0882000468b82571a36094c68a82ed04aa344c0cb808308be02a40188f8d1eb2084408d847d079d000668f80011a2631ec02680b71a1a11041308d1b04b63454219808300be117c05483830b1e12f47b5812702ce0c941938415830a343a0b3c4330829000621981671a460e1463d8083000234920b3c5110866020c05b8d0d00be117c68f845b0a61020e22080b71a1a117c01180290106059c68d830f04c2349c63d8d130ea6347a298c5af055a177a28cc11b06f60f3e1e78bf31a4114461c18d1e89df31ec29c84511a49086610c8d14891b0ec40788d23075a104a205c40b1a1d117e11e84418046304a217c45f085d078e12783b308b6) (q (ReplayFast.packedGroup 6 0xf14028815d047e2f4c51a423f82ba01441e2825306022f4c11f886684a70f140ae805105f20f8a11fc17b0c521414255829f0d42169a0aec2fd05f2039c180815d129a25144a58431047e182c5b38956847f0bf40ae80e7129601442f68bcf078a25220aec15d01ce0bf417c8051047e25844c981771e5e15442e68c0f134908fe0ae80e705fa0be4028823f12be0edc4cd423f82f23cbc0f1c55b0c2210720aec15d05fa0c04073884b109a01440f183c51091078e2368bce82bb0bf4180884d05f206044224051878a039c18082fd02ba094c028415d85fa0c040ae83c5047e078c17c895b076e261a129c15d05fa0c041e2823f03c60be40638845088e215211fc07112fd0846241897482bb0f140ae419585ea08440ca83d8842311ec542419587ee2a1a0aec2f906020844062815c82eb0c1c14a415d83c60a1c0738301043605d4230867d113e0c1c26e836d08363c5c571840304560a2c0ae862f0c7216d41e8856905de065423a8a21047e029c12944618602039c0f18175088e118428284df114e301c4528487110d118618081e301ce05d422386370ab2107418082f90cfd05d614386770cf2224c44c830706da106c78b83fd051605d40c1862f0c7202ac08b85b50ad23d7c17787a91441111e1fb841a83c70f1417e830103c6118442141e38602078a14ac32b0e5617aa0e8c1d11db909ce530848114d1074652581d10845025e04b829509f6111c1394461818a031c4a441b182be05dc0d8445f865617242e585a30b36291a1f1cbd314290cde1838f04848f05ec60741679b76150c6f240e78792059c1f98301078a0cdc17e82f9048e301c23080e715b2141431786370b46156422f8a1320222562123c16707e60c041e2833705fa0be4123848107c5117e22f8f131455117e22f841b07c90f8e1f18adb14f2106c56e446190ca21bc4238887110a0a1c26e841b0f42289c065886488bf251c20d897a8867120456e43e387c6120451840e7956e25e406580e687cb221c7868ab8851718f4205425b933a213c0bd896282cf059c1cc83010a3e038c3138b58848f222c5698ab317a625d20b3c3c506020bf417c828b04b610cc1238305060e21840b480cb17a60f240b3424787ca0be4180867f07ca10cc12d82f905fa0c041e2828b0a3e0604143845f048e0fcc071810d0d6e16dc775857d053e03f47f9445f82ee21721f2c2f905fa0c041e2828b08660a1c12d83990a3e0cac2e485cd0b4616d42ac829f05e204341f283f30832117c065889f048e217222fcaf3048e278a219c25b05f20bf418083c505160c7422f894310820c1c49e817b108210cc49b445f84b60be417e8301078a0a2c18e845f130e215406e822503122cfc4d2445f85fa0c041e280dd04b60be41458305063a062422f897f109a05dc0388db288bf0bf418083c504b60be41458181181e1a842e6425b85f20bf418083c505160c7412d896b126621144ad831101ba06244b080c702f236ca12dc2f905fa0c041e2828b0732147c12d8441866e0be41e48a7a882b2f1454e425b84b6215c78689c684b7138c2828ddb0c5e18b412d85b51d820c445c684151e0d0a2e1458a25136a13a44a28863050a401c1e48a2285170c741458957108625344a48931061605ec219c0dd0312031c6d9428b81ba078c14583c905d110c60c0817710d10a2e0c4831d1b62371433f818103a9091e182828b048e0492217c9cf0902274a073c979110a28cc53d8acb01ce2b7a1b5c36b153a05dc44e41298252303a19bc61d066d106e1838f26866f0f1418082fd0792120c243841a81cf05ec0734317862e0cda20dc8a1040e2ce47868af4882b04345a4440b860e0bc21f1c94f146e21ac7868a6087bf133426184c9099e069c275411f823e0fa21eec31117f90f4e1888f06879f138c26e89f0876f06041b6419f87e2067a1aec38106b90ec62738f50875300ac7cc407d8a5e01f201bc0370e99056e27f815a87370514022433580ba1ab217fc025061e003c19a8fbd18790a4617f8ec482d71364148415b89ba056a024c0491e29013e027816b0b1d0e0e12f87de86f31304730437781aa033c218436b82f2060443c43638fde3cc2103c20712ce0d8c4d789b106d6254c1b6cc0f0e563c5a1b5c20712ce06044d0436589be141214cc30505310d8e1e4898f040e259c4d0818112a6081c4b389a113620d6e1838b8085ab0fec7bc8b7f1e25095e07780be840f081c4d48b5515a20be412b425584aa406a103c9a106b621440bc828105aa26bc4d884dd0a5e081c1fb8997117626841ad885102f214bc03e898306bf031c77b42d5981213cc4c789a113620fec16a88ba86b70d6c17d852f134226c41fb89970a1a0fbc50c89a9090e25da1adcf3313620d6c4d782d593420b5465284e912810d6e4d889a109ba0b521acc38909c214147b9862f0c5a080c2f9890e86630c4414582c085bb0c045b742d5a036123c6c742078832181c7608206859f3b8478b42a7883609fa14cc28b0dfd05560608154852705dc75f872b181d098617c852f0fb904ce065813284bb1204758425b950e032c43d4257838a367c1058ee284ab0be4187875884a701847d7424b8a1a312a0efc0ef03bd040671d8ded02023362124c26103d9091e1f186450c96168c2b4815f01fa303a115cbf51e2d068e0f48461085e) (ReplayFast.packedGroup 6 0x18dc2b68105007201642a38f5d03c22e943ab40178132046c02a8023002e3afc75e87c90e4e0f140c987b30316037c37b80c91b0d0ace1588209023600bc02a8185031637842228ddd03ea375c0c782b31d7e3af42fa42b3974e0032158c00d02d601540c58c9c841300340b580550412062c6f0420988aa062c714411b813200bc006805700aa0824158811b078a040405a818b0f9a0b5c0c08c4f0e610ac6158802e84130ac440d411b82360616006816b830202d208dc0b5001a08241e4841d0c2215a44178c0f0ec1036e04c800d00ae008c00b818502d60f241e280db016a0c840bd811b10361ed40638dab056636d208dc16b016a0c84006817b078a026408d835906bf137c5a34359818e1eca08dc0b5064200340bd8ef7030a05ac05a800d064205ec0118017078a036c6da80571b5601546c38359013200bc3d9845505ae046c157871686b305ac05a800d064205ec1e283c9013200bc02b80550cde0ba402583590f661b7c26f90071926117a1acc16b016a0034190817b078a19bc77b432182d60f2434680b501321a1c26f800d05c706045a3416b82d60822159c4551b75082601780eb05ca0f320b5c185013200bc006805700aa0f2c08080b505ae05ac39387c91036138c07781811bb232746f08db703b20fe4222416b816a04041e58185005e015c02a82d702d61cc43e68d9b189d05ae017800d016a137c08082d704120acc0b5867301de06045d2866082d7003405a817b02d50ace00685050c6e156432e82b31e25082601782d7001a06140e481c105c605ec104872309121a72171c6830ca1082626f85050c7215a4006805700aa301415c8303041211bc40942a1899e0eaa04cc02f01320a841588822854300bc15082b185ca0b8a150c099005e120402b806f004a20341508b890cf60ba204cc09900ae119c24782b10642160c71083f30c821204414432180ae119c24787d115c60c0c80a86128563026402b8467091e01bc01282b10f8e1f441508b890c262b8a158c05708ce123c6a985831c42204c1f9864082db06040ec409980ae119c247800d01320c0c80a816d036e12820b6c16d0019026602b8467091e003475f86390ad218b42f985ab09c213fc227809900aa2b8c1ac83210e6a03bc37f8ca70562382425783b5070211141944359875a00bc16b810107990cb61428f40859f0c148018eb885930c0411942a18996130402b846882d73db4601402f805e008c00b86ef005e04061e280ea805f003404c805700aa104c0c58101187e00bc0b587bb05421c5c19083588543015c02a82c920260c0c1af87b282db188c39a416b8316003405a8181005e310c0608ef6805f062c62180c100aa30fc02b810108260b3c006802501321ed405a83cd0302377c66383a107e60e040b68e21005e05ac3988321055e2aba017c64f00ae01541c3837907461cc42f882af0ad20cb41508241005d0e8602a83a116e60ef43038c3b1d821cc4092882e8827062c167800d00aa310c61f83c501ae02d40c08ddf08c21f341d984130741118602a80b50302377c61f80570202118c23082c918760c0c26d89f888c3118428286370ab21c6432e83b31e61118e15782b886bf116c571435986162aba171c3c901d50b3e635800d0132015c02a8321079202d417182b3031606040808aaf055e377a006c00d00ae07f413e86a709161db2006c79106be015405a84630f1a13741ac87750a0a18bc2da82cf07e60fdc3bd83ef07322d6439d800d0e190b3e231878d059e02d21acc0b5075a0fec075841306b21dbc06b83fb03b205c42854463816a0f2432682e286bf199c231877507921e3405a83c50ede05e41af446388c61c3405a83fb05c61e340e383110e75118e23186370ab2199c7c480b488c70eb407582d91e2e1e32230c4e109c61c62220c25f0dad10c6516848b11b10f8e5d48232851726441458992868f145428e834687b314bc25343d180ba018c69f43cf89c20f3a17ac06100ba018c6b042ef9d760eaa154c2a91c1a0df470742a987020dec70a41199eb2046214fc059006e00e40004295814a170c31d428b934a10044c541b79d7a3b0c6d041b180c201746af419585ae0aa20aec4cf072a0e5c0db8012826724ac49040e7891e0ec2033c3c906020144033861d02b9019e02880e707920a2c0d8806714b203140ca41119642120c561406780ce01441e480e71642120430e8b1880cf019c08883c900a228cc2418a6880cf06c403380cb051605ec02880e7079204cc2bd8eeb0bda2f3c8078a4e80cf0a2c02880e7079206c41e28aeb147a0314033428b80a21102129caa509022aaa11fcfb5078506c61e480e705fa0c0402888531332255408881b1047e171c78483c5130908fe02882fd05f20c040d8896910a6268c3048f1283630bf402880e71332268c1fb89b280cf4034033419583622c4a0aec8a3090222a2028c3c502ba014411f819502be169c2a8825301ce0c0414a806705150a56028815d06022f4c43e428b97a6057c2d185c91112091c576419581ce0be4180825302ba08fc02883c517a6057c2d08fad0bf20a1c53f887102220652129c61d02ba08fc02880e706020be41298a9911362c3c088815f0b423eb42058b2a84a70be42438a7302ba014411f815f0b423eb424080e70602227412981111621094e2058b30847f))) (q (ReplayFast.packedGroup 6 0xee01d88fb009201d47c84049801e0fc476e80490996025c080407591f600ec00780db11f603cc211403b91f600ec21181ab1d9608640418f9d078a076201dcf910076020c10c8f9d0a0a18b40d68ac90b56056c03a81b706160ae4248845302f6407443640758a0a18e42b4808300ea047c12389c280eb2164241885e80770864041803b05c209ba01dc08304323e7400788fb16aa123c1a78ff10136147c01d83e7021a18941f986411f3e227c4d289ff159a01d448e426f850207fc0fe819904c60f6204dc52f030e026a11fc4d51aa108ae10381af1dbe20b44e14219980e23ea0f3c00f08ce079c02b41cd8eb20c8c24e81e708cd036e0e480d381b60fac26680d2825b3f4c0e68b5505fe04b20edc4e109c627b20adc21902b6120c47c8a7703b628ba111c16b046508665048485119106fe0df8054841b123c1504205939e27ec50383b7137d07de27183ae83d716842d58eda83c3261c76f89e683bf121410341db840a088a0ebc4e3050a2eca0d6cffd035a120c475404980360124211415b95ae122c49240499c0213540078edd0996131425f8048823f120c24281ac812f033c20f4083812e020c6038423078a056c0d58ecb0c3a076204bc0830c3a13fc04b83cc81e706ac0eb40978106047c00780eb0062006c10c80f303b60b5c04b41db95a23d547c74097812e0b32002c26f000a0b442ce41d783ae2b440648f8e83b32b445648f9104563e7c80088d483af137476b8ad080773e3c5648f9105662b4401d8bd2832b14143178203074e3b5c77e820682fb13e424e81eb08c905ce5d481f682d73cac11b409b81360d0a090cf7b15c5025e04b831e819b3d544ba4099890e120456b4083823e076c066809901062cac54c812102d626741e28b031d7e18bc31c85b50ad2294c183822b06da288457185ef02fa1244106412183b6020c595811f1532026444d83c516060a4c5294083819a137c0ed811f03c2076c041817302da04820b9c3c50131020e04c80cd03b6047c50e83c51516020c0b9816b12c505ce1fd84df050e3c5c0ef862f0c5a11440ec85a30be6075c1dc4083823e287426f88772016020a04cc4ff01320f32090c3b7148102661d680cd09be076c08f812114a62cac3f887f515322bbc183809906da106c571899d02ee05cc0be8497092a226c20485410329048606684df03b6047c09081e185c62a9a090c12103c1082678b86390ad218bc2da830704560db451085ef15c6060c23c820c83c3137c08f8a1d15020264041c96301060782066c1db019a29740ed80cd023e2a8459b83b71649076e237811f019a082452a8a9b165a137418387f70f3a0db420d8ae30a0a05cc0be83850c7215a40ed8a20841311bc066833b047e299c1e2815b0a0a18bc1048320847f0484237811f019a287c11f830e867711bc066833b15f23d54190433b88de033419d8359076e28e21acc46f019a3d541ac8083076e122446d4359876e254219dc4dd08de047c0668a1f150602641874321935a020c2448928861f12244b2808311d1048678b86370ab2060420e4045808a08ea08fc11f001e0c3a08fc2db05021d64638812081630e4c1f6811f01620fa218cc52f001e026c3ec8056861f0c6402b42ef9da22fea160c1b315a90ace26e83f71f3d0ac628b84a68543099c253404980920eaa066c0cd093a003c02b429195161204546428989022c320a7c14f075509e614381ab0b61095612e81e0847f10fc115416d87f605b2104c5a3087e20b20f0cfcb11cd077e1fd864083b709142448f7483a32d9c181817104fd073617b87c282bb00ac0ae41bb81de0b020d3c1a7042d064e0bc81de805f0bf41d5802f072e0e540e681bb006906163158f9482d7035c0ca400d801a0bba024c00d00910576006815c82b300340e84097801a025a0a7c00d06ed05360068254823700342494101801a292a02dc00d00b503f600687ea81d700340ac40df801a0e7a06dc00d052102d6006830e8137003413c4057801a026a01ac00d006901560068eba809705dc0628ce0804b2ef40ed401783023c2c20e400d801a005c1738024802f0034140805703fa003416d80170e62015c0fc81ab01b61bec02a81010f6a03246e885a70aa615645e787e5016a012c0758399047d005e02b81f901b606ac075804b016a040400682db00ae015406f811b083a0fcc71083c31dba11a41c3801701f9046e06f841681fb1b7c76f8716802f0a2475e862f04063d941d186f30dee11bc00b40df8c12182c101859b0a0a12a427186cb1eca1c5a06dc00d00ae0b840fe40998192376a017c2a10555004e06b8013099e107a012c33b0019008e06b841e802f015407e8103196100360118017001a046c04c80b50316060401283c5005e030420e860b14a2166c1b287b2805f053420e860b0b36141c78b8455103d009600680b50302062c00b811b09fe036c1e680eb004a107c017814d0726037a0a6cc55199100be0118017023600bc00682d708c61c6206fc40d0766142a011c017001a015c05a818b0302330407f80231b5500961e680d701d5008e0c580571c7e02d408d8e3d0046151c2e9835f0c7e0d740ec40238316015c71e8cc117be036c01280370c76351471c814f029a129200bc05700aa005c0c2818b1bb1005e006816b0566021c04982b101320824006811b002e) (q (ReplayFast.packedGroup 6 0x3f1c51d40279f8e240a011cffd11d5007600580130072007402180270382019c271836b1d6a2bec01d88aa803b00e40098067001a138c00585010c7215a431785b509fe007402181c10f7e008a021c27d001a138c00585010c5e168c27f82e9040e3cf40d581fe8073002c30e8ef1154500ae0d581ce8017002c765802a801713fc174800d0086002c00983c501ba03cc6e4400b8056004c27f81c5001600e2021c02b1d9613fc009802b003a06e410b800d05d23a040e58e0101be2fcc23d8e9e803b0714005801d0073019c01c402b805601e42408045008500ee063803a808b120c56a8045159d00ae240802b09060332021c48114e900e613e81e0806f120c516402b9e22009e1e280128047297c2438a30803b30040694013802610ea00acc01004e0562009c01500aa01d400989d305c627f2009c01d0c3a13fc00680150046004c0c4805102ee00aa009c05500ea0034280862f002a007430e85a307e2004c01b8f1f090a23245fb88be80471214460401d802a03a400e801500aa01d424082e313f50076217801580720054009861d00922b4200ac03900aa003400a80231e8a01d418083a9003a0fc4280848112c6047c5504023802a00e402a8075001a140431785a31546010c47580230455010e3c58fd507e2003427f8301003a010c1748e06802b00e402a8075001a140404c8023002a109c1f88108823f109c0a24109828a02fa04cc03900aa01d400685010c7215a431785b50b4602640118207023e3cf40ad891e8047057401140d1860a306a04cc03907e213fc18080430752026400e82e9001a03bc7034099960a06047668a428073003401c861d01a202640b584851d96239441b8193115d026627f81891d96108c17481ab1ca23b7c0bb809881a3003401c84ff03120dac028ce511d960ba201cc05100723d1401c805100aa01d4240848505c6246201cc05500ea00e455182e3164d00e6028825500aa01d4068800d0a0218e42b486370ada0dac197832b061200340778257021200e4244843881a32a341718b0480a3059427f800d00aa014406882e9031202cc728416589020142068c2fd0382034407c816502da12040c2416583820bf40b2848101a203e40c2c0ef031202cc6f2416580ea12041718b0280a3014400684ff05d206241b58e5080a3003417e81c101a203e40288fd503120dac6f2405180aa059403a800d0a0218b42f985ab06d63b3402880c1030901460288fbb03f629320c2c00d04ad05960068891151a0594521416b890a238a00ac00d0a0218b40b584810f3a00544d3416d89022a2a0b5c481160d051631785a30c5a3c7c27640159dbe00543ad40b189063e92015c0b110ad004e01580128277017c1e8410b80a6157a06bc0a706d1015606b807909fe0ba4603805501d2120c24089da81d3274c4f789fd02da283a02acc0700aa01e405f84ff1dbe06ac180827d032902fe1038483090225d201bc4ff05d2003428386370ab224cc49c893d03022dd449d8393083e394428386370ada049c0608145027602fc0858d6f1c5e03a407680370a92045a0adc2cf14bd047e00685070c5a16ac244811f11d5010e1c88184802b010c2d582850bce005208fc8cb12120a6446e40f3890a08e206bc07909fe0ba400681891ca2301c061c36b090202ce05981771da61052059c8770302226a058c18110b902660c0884c812f0dbc0584079812e14fa02ac31d001a0b1c74b4051953a2c1414c8a56802b030c2d580ef0dfe0adc0c7824d03ba161400a8429071e12c2024c75b1dbe03040d5841f09960faa009c0d70026107c0e981be808b12440db403b8a0a36dc31782670af201b411d402f82f2107200ec3f101ae00ba006c0830076076c0d6803b03b60114006807d203614bc7d3811f05063fc401f400d807609f40ed80450436020c27f800d060201240f081b505d207f40cc8249047a01e47458e95052a33c2006c03b04fa076c02284d7010613fc007861d013200740e181b500aa03cc289851f00a200341d5843509fa02ca079c03b0106076c13e822306c207f404184ff05d103661208438803b07843d6836104c608d40f6801d1731026601d81db0c3a09f402284d7010613fc00784a705623fe428781e102b6070c02a800d075610d405983c509f9003606c800c812f0bf404c4079862e11bc03c4045812e00ec0228301013309f40e0816a812f00ec30e803b0106026480d81e71f3a082c7f885050a4a09fc3178637035605c42d18559083a025c41680f283cf0c6404cc03b09fe020c022830104fa076c0f081ab03ce081c04c821083cf020c04c81e70aba18e428284e309be28020f3c82d1e7a26fa0f0c7ad06c208ca0edc00f00ae12740f341d989020812022c03b0c3a01120d6c27d03b20d22022c03b023e01120cac3e30f59011601d84ff035a00ec022827d0106088c0ca81d986c207040fc4045807609f40ca84d905fa0d240e083df008906b602883cc808b011415541958076062427f827d01060ba406e81ff035606540f0867f044a36c20cac4dd010613fc17481ad087a12042fd8194835b03740c4888b1b623b5c12d416b87c607e204cc46f0131047e13e82f92036047c3a3815b803a06d480c411f85f205ac292407980f20d12079c99d08de267a04dcaf51e1a228204bca5308de295203ac4df03b5) (ReplayFast.packedGroup 6 0x1afc2428824837f06fc03e87b6837f017c02e88170aee3eb40dcceb70ec506de0c08b66836b02e47f640fd836a201c07e8b54836b0a0429784a704de079424f41ad8f9619620d4c52f0c3d068e14e8184833b10b41a841679f82059c26840f581720e7204ac0f5012a067424282ee833b241c48640f5921612147f0409587f60fdc07a80948337231c01188cc8333000c17441978106141a0b3c0b902cd06560dd84af1e59064604185ea80970c1c025418f85b60b2a0c2c1790c3a164a0bcc1df116d05ce515848314ad05b607d8e0482d73e047dd416982d20df41c28eae82d33ab41bf8eb280a322e40284167857603e20b2ce5f064e3a92094c19b0252084a0aecbe9185d056e0868b6482b3132c1d541579eaa2bda0aac4590ff504061838100829f2bc42418ab080a30664131805081af0cf406b8598829b0a140f58ef8819b2e8c5d0852080cf019c30e80cc81a7031432f817901a503360668b34828f0ad404b8316828b0fec2df83b082730a141858fc482670604777409b8406168c04d412f85ce00ea096c05300c60dec7c34021812e07a47d58003086e04b4010819111f504b626583f1029d04a67c9844880ef0fec1c48077076100fe18e803e8203020c76340ff96e208da009c0131db9036e0978b6681ab0fcc7ec828a81a73bb409c40c78602131a04cc40107ad025e011800a806b067401a402380060034011402b82be05541784023812e406c063848f086e01b417d80230902081c7bf821501fa2fe414285250056299204bc43711f501b6001800d00d900be0018423012e00bc4ba80d3005e108c04b80831102026451640d3805e108c04b888112ea07dc4ed40278c5e18e42d185b50ad2009a065c62d0c723b042b48527041a0ca2017c02f012e108c24188a1164e0b040bd800d02ea297a017c003084600bc04b896310ee03140fb89cf010619d450e40978006025c063c4870865025e2438097010600bc2f5862f0c72168c2da85690902081c53c8883004e28c204dc0cb0546110c1d24099818a19d204bc02f001501b6283862f0b46121c063402f801a025c0178423058100be0368097084600bc5638099084601f456083f71ecd02660178423012e23dc440800312ea2b1c2f5862f0af205e406281a9027100be0178525040201b403e8423012e000c04d82db01a60acc04c899481a7226c4ce81f713f500be21180970bd6122c41f86371232156401740c78902035204bc097018e034c243888704f60be40fb89df04660b6c04d40d3818e108c01c40c7812e01b42448487018e01f42928003064a026c16d80db0566034c43f40db89ba115c8058a2a818f13740a3409780da000c1a98003090e04a44b9807d020101b6036809705b6020c0018423029a04b2036c09705b6020c211806d00060374099406d8006025c0418145182218bc2bc848712e625b44238129018e05e40368b96812f003407f80030846025c445875b01b6279204bc423025a1494100848707ca17ac31785b5012d03fe006800301fd053604d852481ff162c21185030c6e156407f899d005e213a07fc35301fe04a20a3c4870bee20e20a2c2810e3d04ce4458dc8825b0c6c06d89008253122424388b0823f000c0d141098006174204bcf55012e275a04cc5eb0c6e156431785b5021201f404c889b10d622540e885ee813317ac31785a32022294c04c8a4881371f8c130401d803a026a084c29b11162f6c4358f0d146d0406159897081ff149410085eb0c5e16d424389350e02251a079c265068503a617d824a8027132c009841e80ff01fc0fd40df80062b4206dcbe517a2140204bcab90e02289a03fc07f012d035610388830cbe2772069c9d903ee25c2068c2271ad5033e24d856681330fdc1b140698916276a001c06905ae000a03ac001190203fc694405586aa36bc66280ff1bb901460f784a680730d34491400380721874001403980d20b9404c4003800601a4172800b056a014401c8b33019e08041a4892e8073000c03482e500160154028800300d20b9400582b501a201d41a482010016060419585c90b6a1c0401c4075800601a4172807481a3000c03482e5001609ca028c00300d20b9402840cf94da28440c085b31d7102c605881d504e901460058252807300e4506404580a2011464c403180620dba034c0cf038201a2067cecb11f5019e0338926819b120459e40b589022c82058ca5b153e0c144ff40998006002c79b408f82ae065c18889b9142d01e60b489c5060e0c2c4db4075801604ca034c27d02e60d22001c2f705c201d4001806880eb0bdc17086c3030e051c0964069839a09ba033c485167901565948b2e80a3059c08186b0809302d419f40458a8632c2021c25f042500ee5dd814c807312045024027881604a40af402380d201940478236803b3c447868ee480270354067810080170034005801313a6141c31c856900461874465802710be05dc197801d0392274c42f8177031208a471b40278046002c009872f01b60072011c00b0026280c00580131ef90076005801313a6081c4fe8a0f0412270a009c00b0162002c30e81d88017004c765800b003a008c0068027001a122448d82bd1835009e59380d114bd008e00e80131d960952009c01d001a138c00585010c7215a431785b50b46004c1038285053a008c1e28027059e)))) (q (q (ReplayFast.packedGroup 6 0x174030878507063592046c2db01f9009601f80250c5e16d400180bd0119031e241879a817b16d4240808a811b1d5437a402589aa18bc2e3857900be018c02e808d0a5e05cc00186d3004a0be43b48b450e9e03a419c8ed8811b000c26a862f0b6a3adc0c2852f0b8e15e402f806300ba1c0c5a286eb01d204d432c4025804a1a8a045c2071d6e1d7201fc085007e18ba042c009001a141a01fc5b50006022a004c00901a6000c36c808d007e02142bd8eeb0cbe3d0c38740858012034c00186d900ba0234062805f026d00260428009017a000c34c40bd80120214046803f00be01740bb80c5026215ec775865f1e861a7a004c003011a00240bb80bd030a078c0d640bd811a05dc01f805f00ba0314098857b0aa23bac2e6865f054602f41148fa8817b3d0c390408d801202140e1408b8db23adc39e408996ca1d72042c0850ed200240428695010a202404280890f9615dc7d68eb700061c0a044c0d30f250216069805f00c20214044875d0f122d942dd85510f961ff2044c03f01a6017c0308089011a022c39e86d905e61c0429480f08117017c0308b65011502360448eb70117120c3a04089810a00fc02f806300ba01842dc85bb0a8a1544240847f0f3a022c04688170112072a045c0d30f62022a046c00901a61b640d681848113034c044808b8f061f2c3fa408980be01846cf81ab03490216004805f00c601843318689010a16e42a2848108fe1a143ce8d9f0f6206ac0d28658810b0024069805f00c2198c5b286688013002401fc7a309062092004c0d30011005606481388013002400a82df00be018c02e8c471ada02f47164009802a002402f806300ba00fc18e808501121da4384830b1c6235cc0a081430a56286447d4089802a021418e803f00be018c02e80890e6e0c147188d730282050c2958a190379022600a8085063a00fc02f806300ba0c1c71880bd1ae5021602f80630e7a1e4c3c0870f06222e342dd85610aae192c5a28f0707ba1df41f98fe90eed005602f801507e602147a180890e7a1c3c5c6875f07a502260018f43010a00541f9805f00c20224369816b0d990226004801507e602147a18089011605cc38481810059022e02f80611fce069427284e9035606bc3ce8d9f0e49022602f806103721a8a042c0151c6620247a187690f260214269805f00ba0c7439b83051a7614ac0a481811c350056030808d002a022402e8d630286309404540158012017c03080c7002a1ae435486a316ca16d42e48336802b0054012c4850eb900560128009002a031c02f806105e616d42e48485066e1e22063c6c7090a20aa00ac08d0112031c06780ff002a03c207fc30b06221cf2078c70f060e1c2200ac05d00c20052063c05d00c2033c07880ff1aba005406340ff80ba018400a831c81e31da43c9805d00c2359c79a8d5d060a005439b40cf9e8e02f60a1808a811b022400484d300ba2e3c0d0818d160206fc08e83e1034e13cc27a84f101f21e7404681c1017a031c6aa845b1ae1031e29187930ed20c1439b40bd9aee35f469883b3011d023600481bf07de2e3c045c14116dd02260048089042e00cc1b740898012001c19a4025890a1ff200ac2df1ab5002600a80bd00ba018c0308d6100121f8c6b9400980c602f402e8015004a3604063813b1ea634bc0e48d7f00120234044808b039a148c1d687930ed21e9c18280f10906033a012c3c9002a017403180bd02763cd46b980c71ea634bc0e48d7f004a0ecc6bc40bd8392031c00a81cf01fe01740308f351aba018402e83351ea634ac6b180bd03620ecc01240ff802a0c0407f805d002a01846b381c91ac60cd40638d5d017a07320e7c0c706e62c040df81c9018e005402f806300ba35046a18d3b039a148c1e387930ed21fb43de83050d921cdc30085611a723adc16c8702839b148c012880907ea1fb20e4c0c7082106f640a8481105500963bb87d3060e1d2200ac301098e06f4042852b0c3e017c03180250ed21fb43d387bd0d9218042438561102a3adc00a8702804b0c0426381bd010a14ac30f81cd039217a430380250f32120c3f0402580be018c5a283f70c02155c2b08649036e1cf43b88eb707a60e2c36c80250e1d073602f806300c21e043ed8173029e2fac5b241bd8a5606f20e4c05f00c23eb40e4877d0fda2d943a741c99f5a17e402f806300c22d141ed8b1d0ed102f67a984f3017a0f0a0dec1430602134c0de85208383355c6c1845b1af506fe70b8f38837b02141a0850d1e8e11dc80241b98d3e05ae2748fe681a706fc069816b0fce017c03180030dfa20c45a286010ac206e20b5c003039205ac0de81cd07960f240e041cd8c02158475b81cb87961d0a0dec3cb0dc105ae0de806307923294373816b0d99072637581c90f820f1c3d780c90e9e2d3475b41c98dd607241e587ae83932f843a741c180be018c36483d50f5506fe06988030fb60f243e2838d00be018c00183db030a18042b08eb702e506f60648b4281a706fc0e0800300be0174069818502e61a0475b85bb0aa2205c1e5814e81a7034c09788fa81a7034c80d81bd069e108c3a38f2b05e9034e06981c38ca6121434440d3994a01740e18485040e034c39641c3994a017434c80d30d3d070617d852d09a6092a0dfc50d037e1a3c1f78825090208fc40741bf837e000c37e41bf837e) (q (ReplayFast.packedGroup 6 0x147401484b3007a001c1f980190a36135428a84b9094e123c0238ffb00ae0efc169800f008a05c40248641001a008c6a58b2a80931354269814a808f1044003403d800e006428d8515094e098c02d400f89aa134c0a3400984ca016a003c00900be006428a84d309ae129c0038c3918ca029431d854d1ed6003c71383cc801f006461c800f18b2090c19e827117e20c940c540078032145425384d309ae0f341d68e2701ca003c0038c31186630b401e834b070205bc1ab85d50bba3d642a78059014601bc5f18187042a0e6c093813d182e2e545e482ed01560452003c0070702011c6288603021e18ea023c381014a05bc1218062800f02940268c6318a618ec0b782430a960a540038046801f0afc5cf85fe8013017c0358c4900922f9c00c8c29009a14542538c4d188a003c1c085ff00123102024c18b00320d1c28e85150a36135c26c81871fa20124253406b9c4e00a202fc4d309ae0f347138b6900322d5c28a84d309ae0f341d68b6300a60e042538b6d16c2003c30185ff0bba2d74121816f00be029c5a5818b00ae0c64131800d00d62d42038c5730b3a09c4192819880df0064052809d16f501ae22a80668093006428e8515009100a626984d70799006628d851d0a2a135c26c811b003200a400782771fa20384066402b82ea05c4183802a80ab12047aa820680a329d4551404584b203ca000cf25000201140fa8422808b14ac1ba84bf1db900061a7852b1e8602b402882e70006129c247861d09fe10dc2118edd0356132c216818b07960f243c2800113aa01cc7f880eb00aa01140608151021a01ac03780c901a901ae04780b100ee00442fe80c91285015603c8080808b2ec40018ad117ca2c2c5ea8f908003000c1e5852b1e8602b402880dd0c3a108c3c283c9094e0b9c0c5812909fe10dc7f8849f01f608f402a800100ca053c0c0804500f601d2000c52b1e8602b40288423094e0b9c0c583cb079218743c28ff101f6127c11e800301ba0154094848f09fe10dc022807b000201d4035807080ab000c06e861d05ce13fc21b808100aa011410784730ae614d42ce854f04e20a7c00b8c95019205e2040c065002e053a028c52b03fa01440ff407b88e615cc2ce80a100f6330c662820f02a501ee2ce8161067a027c677812d19d901be6ba8cfd01423a9a035c693028a19fa032ca850b2a2a0430e8f3e8013002406b404f8012013a031c00902150186004840880bf00241b3405d801208b2023c0091f0d010e00485bc808300242d4403f80123dd201ac48513ed00ce0018fcc8063120c51440118022245c2428b228023004430e8b1a803f0b9c07e401b81921642008c4811645001e01f805d00be128c1c0837d0036007c00382c5078200c407c400780220e041be801b003e086c0c68007006600d4020806302cd010614b8040806b0e041be8981003500ce5c18c1f043e30ca00fc21b1d1a007c1c1800701a2398a00fce8d043639fc089821d0f0a398a00dce991d22007c014801b015202e405d80b71c6a00cc16283c101f500ce6338011043613442268e85043e35e403d85ff1d52049c750860d0ae2152c31d401f9d22007c07b80111d22319c10d83bb078200cc742821f043a35e47338065008e00d2019c3c1077600446338440803f00cc008821b00c20eec1e08043003e319c10d821d1cce0674084406180663ee475086a501f238d415682c31ce6048c021c0431d09017e02f8381070a3a4c0308dcf07b2062c0818e5e80c3086c3c38d7d043e089c7438ff51cd1017e1c083f302d201ac08d405d87020e1470983f305520e0402e84a31bfd00fe01f805f064a0e041c280870126062c74e8e5f1d5600f402c85471eba01bc7dc81651d2601840f98e7701020ab471181f51cd102061c883c9033101be1c08385015e01860818dce80bf00fc1c083851c2500fe1c083f3094600fc6ff82a900bb086c02e8df90706001c6f382271a59017610d821f043a34b43c28de6807f128c1be8381007e3a64746806b064a062c2ff80611c9900fe251832506fa0e040c5803f00ba260472d405d93020c94748806104ca183a01fc03f00220c940c5838117da391c02f805d00c702147f6405d8316018c1c08e5304361a9402e8e1d055a0b0c1058e3f1c8a087c0458d4d024e020202fc0110112062c5f6801100bd00fe008832500c60df41c0803f00c230cc04883bb1fda03d408f806e81230044044c05d05863eaa030c32700c23a8201fc011064a018c1be8381007e3a441938ea0807f004419280630702018401f8c3301123fb4048805d80ba14240cc4091870238ac74782ad058639b41058e7b02ee022e04882ed027e0dc420181190b0902260088c33010b02e40204061864e0182031c2bf01f63ee42e781b480c3086c03080071ae1018610d8227043e39941c18e8280bf03d4020405d8b9e059a01fc0b718660102012c1851fbe068a004c009090200943178084804b000c2da808a801300240128325001600fc02f80611056064431785b5011100fe004800d007e186c2cd8506807f00fc3ce80c700120094192800b0856367c0be8009001a018c0308bff069e3a2201fc06300c211fc24187a6804b0024012805d001a00fc05e8c270e4900fe0048025007e008c2408191105502f600480250322205402ec009001a00fc30e842316aa) (ReplayFast.packedGroup 6 0x8400b80090a5e001c008803b05b6406c013848f0c5a3b0401684dd056611ac293401d8042007400440179f1e3d54004c003006a223400b8003004200d44278009007a00dc4b1403d801200f4571848f203500f60048035002e000c010852f05f200342f586370ada00f4181827f031e1d640b88581111624fc0f88dc1055e041201ec017005d00de00685eb000600f40c240358c3a037a004c003040e22f4010861d0011005e0018035002e18745684017800606140108017001100d60018021006a253c001861d040e121445640358006008401a80090c3a3d3201ac003004200d44b1861d1e9500d626e8003030a008418381c70a0a106c223836d15c618bc31c83f307fe0ff400881830b6a15a435983ef1fb2288412280eb0de2263401f80e30442056a015c021146e0edc0324029858200ac0284019801a008477a80191fb6008e01b8a5e8043121c01a80290046010c1e280210066010453e8a6f14ee17ac3168ec114e60fec27b8a78806700cc0d44043890200a4011803514f201f40018a31002201b40cb862f0b8e00a41e2804312f625bc04c8846808701b40178279032d00d62198325001601042f586390ad218b4760802900460f1410d84810f3e2af45188d47181e28840808407080a029c01a40418106025a014c029012d00f631b85591bf900a60018055005206ac24381970c5e168c4b6882d144d00a6011802f060200a4001803d00ca121c4b68ab900b2289a01ec0290006065c31b85590c5e080c243804100222f3c064803c8083008c014802f00060c041f78481032e18bc2da85a3010628c41038a7900562b7201ec97b030a06dc4ac402980460b6c01d4023804610dc01e85a3012e065c244800304ba1204446892d0052237201ec62f032e025a01ac245007d00ce019803b0a1a0ccc802403385f609ec2878b7905d60d0a018c29100022a3c148803300621de400940338016000c4ae81970c5e168c03280c902be285a018c873005e002c0d581970c5e168c0018f8b12b9001e00380e8805b281c0eb8af6804f3c5c1524017800e0bec29782b30496004601383c9004e000400180110062005c4c480450309005e0138017079600c40168011006627cc4f489e107f630bc064848904062df4462860906060a9a019c027002e0f2c018802d002200cc244812f120900ce27482850066101c2028ae101de30bc064838904da17a42b585ad0962041408386ff056e109421080a30626010a019c40f004e03bc01e40178062004400b802715122a4c4af89cb07f630d401a40318022005c019804100620fec5494041802e01040134033802e009c0198041994a2a22019c011002e009c0188a9312be00cc01ac3cb00c900ce27382ad00ee30bc0ae80c917c2080c0768b7d0c12094420c8657062a05fc118804e80633294013402d804e2bf41e58ae9000626545f08a48802f00b400b8027000600044ca402d8066005e00b83c9004d005e0188035002e010457e4017802e060400883fb06b600b44dd40178022009c01889f30796005a020c4871575005e020830b002d010618587d7029e0cb47e380c90b42168c0a68ec10b92368409283290656093c0b18385014e018201ac001004d00c67a18027802200d4088800b004e00c40208111032e18bc2d18049105a06ac211804a8093000c7b0802680831204013c0490222065c31c85690c5a3b0431a853b0c5e16d42d18083055a137401a8027024e2a54526891302ea28840808d4702c609a4135838500060104103821d105900a6416828700510126024861d00ad012608881970c7215a43168ec10c6a14ec31785b50b46020c15684dd004e049c0298175144204046a380a702c6099c12283850082080416481ab105a0122029c03515290126001804880830c1c57382f3095a0a3c14681170aea3d7c299804100ba1264029845c80b3065c31785b50b46020c26e83070056145c06540498c3a3f344ca4035806a0124025cf57162d01260888023811a008a01ac1110022003430e8035084606ac023cfdb161500d630e8003008d00a631c85690c5e16d46078a21045e2b9a013c003004e00d4014884b030a0044025893b05aa0f244c44029804e3d0c01a8027002200a4449885b050a0c2c09c81bb00920f1c44740298022016c013805f13e600a44f483c713c2026c2e4805880530314014405f8022169401a405b806a009c00088950b4a27d202cc011006a27cc42d82471375012e7a18027804e00d601a8a95090629c2013c0350006012c0c288931626002c0cb8011004e05ca025c04b00b22934242861d11ad01660258057949a1204524404b8006012c425899902f600340ba80108097012c0d5882d0b46172402b8897048e004202bc82d0aba18e401a81970015012e017889700960042026c01b0c11012606280c9111100d6046803500920134036801113ea225426e83ae809b00d400f8b19003e02d201ac035003e112c48a40358092112c0068155006a2312024c003003e266403689950896011e0ef88b4808b24ec0778331129500f6173816c8053064c7c486090b46057c4dd4019836610cc56a400f855a002a004c0031355001e00780070032146c28a8009094d003e25b84b3007a11a400c84d3001e2d746168c531816029412081fd18ba11540338083012e01c4238400f8976))) (q (ReplayFast.packedGroup 4 0x86009800f0002281c01089e5005627ac09989fa8013000405f400580120012006c013004a27940068ae4806306040268418805f00ac013401d8026053a005c013003900160058004805b27ec5e38b0280230044061400585ba0012015c3c9000900a600889d2804f0044018402580220192011c0111531008600889ce803f00445534007887e001a00ec481090e2ad200cc0110315005e295800480270f2c0024011803e0012007cf430009001e21e85d680030004002c0070c3a0012006c3fb06160652005c3ef002100262868010800b00140a540079e6e0016009802f000e001447d40078356001400380090106003476e8159033e011c005400d8012065c31785a303560304151800b800a037a004c00900150016006801300120624010802f038a02cc13e800f0436394472481f11c86333412080d9014a0012009c0090006008400380130c3a0c041f8800d0a0e18bc0118ef50b4616d4014401391f60c3400980068013023400483c5000d00261e78007002e0034280862f0b46108c0d588070012000c009807f004a3e4404a8f66802f13fc0108009002e01a40cd4017804200242188039050214bc18881208013001c019861d000600bc0d58018800f001c30e8016800f001c004802102ad001e00380091eaa00ac0a74007803a) (q (ReplayFast.packedGroup 3 0x6040648489000e120406d8011000a2422009c0011e05003e00e80150026003c507401d801a00ac144401580060024009832d0045004e240800d80060004004801b001a2cac00f8033185e0604236400d8002006c004800d0192004c00a802080270004004802b001e00b2006c001003600ac00e800d0025005e00083fb00060024018801a801b06041fd84190256181c1338ec101ce005a005c00f00560074005800d003d005e00b84a68027004c572402380262bea00fc01315ed004600980dd002236ea00dc01b0012004c012800f090200a4196802e8037007c00980250012006c01580231f7e009a019c02b1611) (ReplayFast.packedGroup 0 0x400580010026000c00d800f001200340158019002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23122 : (runProg 6 (evenMask 217) (s23122,get4 s23122 0) p23122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u102 := (R u120 (R u104 (R u100 Z2068 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s23122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4666 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z5494,Z1023,Z1023⟩,⟨Z2413,Z6380,Z2413,Z2413⟩,⟨Z3741,(R Z7248 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5006 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5611,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6716 u68 68),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4095 u112 112),(R (R Z7650 u28 28) u116 116),(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩,⟨⟨(R u12 Z551 12),Z5271,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1546 126),(R Z5795 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z6856 u68 68) u98 98) u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u12 Z777 12),Z5376,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3489,Z7026,Z3489,Z3489⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4707 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u54 Z1080 54),(R (R Z5517 u93 93) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2509 57),(R Z6468 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7308,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z337 7),(R Z5043 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5638,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2913 120),(R Z6752 u68 68),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z4196,(R Z7776 u99 99),Z4196,Z4196⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5301,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5833 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6895,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4343 u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5399 u112 112) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6162 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3563,Z7057,Z3563,Z3563⟩,(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4937,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5553 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2576,(R Z6534 u28 28),Z2576,Z2576⟩,⟨Z3880,Z7420,Z3880,Z3880⟩⟩,⟨⟨Z440,Z5209,Z440,Z440⟩,⟨Z1374,(R Z5726 u102 102),Z1374,Z1374⟩,⟨(R u121 Z2956 121),(R Z6780 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩,⟨⟨Z686,(R Z5323 u117 117),Z686,Z686⟩,⟨Z1655,(R (R Z5871 u117 117) u127 127),Z1655,Z1655⟩,⟨Z3337,Z6929,Z3337,Z3337⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u84 Z901 84),(R Z5426 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z2225 108),Z6236,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3609,(R Z7105 u116 116),Z3609,Z3609⟩,Z4591⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5575 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2657,Z6600,Z2657,Z2657⟩,⟨(R Z4066 u93 93),Z7513,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨Z491,(R Z5236 u102 102),Z491,Z491⟩,⟨(R u84 Z1431 84),Z5753,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z3021 57),(R Z6818 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4275⟩,⟨⟨(R u7 Z713 7),(R Z5345 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,(R (R Z5998 u68 68) u98 98),Z1876,Z1876⟩,⟨Z3390,Z6976,Z3390,Z3390⟩,(R Z4414 u93 93)⟩,⟨⟨(R Z942 u20 20),Z5465,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2339,Z6304,Z2339,Z2339⟩,⟨Z3665,(R Z7195 u99 99),Z3665,Z3665⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4671 u112 112) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R Z5499 u117 117),Z1041,Z1041⟩,⟨Z2423,Z6408,Z2423,Z2423⟩,⟨Z3759,(R Z7258 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z308 7),Z5013,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),Z5617,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6725 u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4107 u117 117),(R Z7676 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z5281 u117 117),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1558,(R Z5806 u127 127),Z1558,Z1558⟩,⟨(R u108 Z3107 108),(R Z6871 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4315 u93 93)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z5382,(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3503,Z7040,Z3503,Z3503⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4718 u117 117) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 Z1089 54),(R (R Z5534 u93 93) u102 102),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2524 57),(R Z6494 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3835,Z7334,Z3835,Z3835⟩⟩,⟨⟨Z387,(R Z5052 u117 117),Z387,Z387⟩,⟨Z1337,(R Z5646 u127 127),Z1337,Z1337⟩,⟨(R u57 Z2940 57),(R (R Z6756 u68 68) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4203,(R (R Z7797 u98 98) u99 99),Z4203,Z4203⟩⟩,⟨⟨Z653,(R Z5306 u127 127),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5841 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6902,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4352⟩,⟨⟨(R u65 Z856 65),(R Z5404 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z2175 108),Z6176,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3570,Z7068,Z3570,Z3570⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4942,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5560 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6558 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3885,(R Z7442 u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u12 Z456 12),Z5217,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1388,(R (R (R Z5734 u102 102) u112 112) u117 117),Z1388,Z1388⟩,⟨(R u121 Z2960 121),(R (R Z6786 u68 68) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4252 u127 127)⟩,⟨⟨Z692,(R Z5330 u93 93),Z692,Z692⟩,⟨Z1659,(R Z5968 u68 68),Z1659,Z1659⟩,⟨Z3352,(R Z6936 u28 28),Z3352,Z3352⟩,(R Z4387 u93 93)⟩,⟨⟨(R u84 Z905 84),Z5434,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6250,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3615,(R (R Z7135 u28 28) u116 116),Z3615,Z3615⟩,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4972 u93 93) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,(R (R Z5582 u93 93) u117 117),Z1184,Z1184⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6632 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z4071,(R Z7551 u99 99),Z4071,Z4071⟩⟩,⟨⟨(R u12 Z497 12),Z5242,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1443 u76 76),Z5762,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z3031 57),(R Z6823 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4280⟩,⟨⟨(R u7 Z720 7),Z5350,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z6018 u68 68),Z1893,Z1893⟩,⟨Z3432,Z6983,Z3432,Z3432⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u84 Z952 84),Z5473,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2346,(R Z6312 u28 28),Z2346,Z2346⟩,⟨Z3707,(R Z7213 u116 116),Z3707,Z3707⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5508 u127 127),Z1049,Z1049⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z6428,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,⟨Z3764,(R (R Z7276 u99 99) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z315 7),(R Z5025 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),(R Z5624 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2836,(R Z6737 u68 68),Z2836,Z2836⟩,⟨Z4116,(R Z7712 u99 99),Z4116,Z4116⟩⟩,⟨⟨Z609,Z5287,Z609,Z609⟩,⟨Z1566,(R (R Z5819 u112 112) u117 117),Z1566,Z1566⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4320⟩,⟨⟨(R u1 Z817 1),(R Z5389 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2099 57),Z6120,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3519,Z7044,Z3519,Z3519⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4731 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2547 121),(R Z6502 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3860,Z7364,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z418 65),(R Z5197 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R (R Z5710 u102 102) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6762 u68 68) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4212 u102 102),(R (R Z7830 u99 99) u116 116),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩,⟨⟨(R Z673 u30 30),(R Z5313 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1637,Z1637⟩,⟨Z3317,Z6916,Z3317,Z3317⟩,Z4362⟩,⟨⟨Z884,(R (R Z5414 u117 117) u127 127),Z884,Z884⟩,⟨Z2204,Z6188,Z2204,Z2204⟩,⟨Z3579,(R Z7072 u28 28),Z3579,Z3579⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2619,(R Z6570 u98 98),Z2619,Z2619⟩,⟨Z4054,(R (R Z7451 u28 28) u116 116),Z4054,Z4054⟩⟩,⟨⟨Z476,(R Z5222 u93 93),Z476,Z476⟩,⟨Z1392,(R (R Z5739 u102 102) u117 117),Z1392,Z1392⟩,⟨(R u121 Z2964 121),(R (R Z6799 u68 68) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4258 u93 93)⟩,⟨⟨Z699,(R Z5335 u93 93),Z699,Z699⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5978 u68 68),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z3372,Z6950,Z3372,Z3372⟩,(R Z4392 u93 93)⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨Z2308,(R Z6264 u98 98),Z2308,Z2308⟩,⟨Z3620,Z7176,Z3620,Z3620⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z262,Z4981,Z262,Z262⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5600 u102 102),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6668 u116 116),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z4084,(R Z7594 u28 28),Z4084,Z4084⟩⟩,⟨⟨Z519,(R Z5259 u102 102),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5770 u112 112) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z3046 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4289⟩,⟨⟨Z758,(R Z5365 u102 102),Z758,Z758⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z6032,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨Z3445,(R Z7002 u99 99),Z3445,Z3445⟩,Z4431⟩,⟨⟨(R u84 Z998 84),(R Z5480 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u126 Z2393 126),Z6338,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3715,(R Z7219 u98 98),Z3715,Z3715⟩,(R Z4649 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5513 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6452,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3800,(R Z7297 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u71 Z328 71),(R Z5035 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u93 93),(R Z5632 u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2848 u56 56),(R (R Z6746 u68 68) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4191,(R (R Z7748 u28 28) u99 99),Z4191,Z4191⟩⟩,⟨⟨Z623,(R Z5292 u112 112),Z623,Z623⟩,⟨Z1584,Z5826,Z1584,Z1584⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4334⟩,⟨⟨(R u65 Z840 65),Z5395,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2121 121),(R Z6132 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3545,Z7053,Z3545,Z3545⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4926 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),(R Z5546 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2564,Z6522,Z2564,Z2564⟩,⟨Z3864,Z7412,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z427 65),Z5202,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R (R Z5716 u102 102) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2952 121),(R Z6770 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4227 u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5318,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,(R Z5858 u117 117),Z1649,Z1649⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩,(R Z4368 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5422 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2214 u44 44),(R Z6208 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3594,Z7079,Z3594,Z3594⟩,Z4584⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4955 u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),(R (R Z5570 u93 93) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2629,Z6590,Z2629,Z2629⟩,⟨Z4059,(R Z7465 u98 98),Z4059,Z4059⟩⟩,⟨⟨(R Z487 u76 76),(R Z5229 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1424,(R (R Z5746 u102 102) u127 127),Z1424,Z1424⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4263⟩,⟨⟨Z703,(R Z5341 u102 102),Z703,Z703⟩,⟨(R Z1788 u36 36),(R Z5988 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3384,Z6971,Z3384,Z3384⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z932,(R Z5456 u102 102),Z932,Z932⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6288 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3647,Z7189,Z3647,Z3647⟩,(R Z4622 u112 112)⟩⟩,⟨⟨⟨Z270,(R Z4987 u117 117),Z270,Z270⟩,⟨(R u120 Z1217 120),(R (R Z5604 u102 102) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u54 Z2723 54),(R Z6712 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4091,Z7634,Z4091,Z4091⟩⟩,⟨⟨(R Z543 u76 76),(R Z5263 u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5782 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z3059 121),(R (R Z6849 u68 68) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u12 Z771 12),(R Z5371 u102 102),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u54 Z1934 54),Z6056,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3452,(R Z7016 u99 99),Z3452,Z3452⟩,Z4436⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5487 u127 127),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2406,Z6356,Z2406,Z2406⟩,⟨Z3733,(R Z7231 u99 99),Z3733,Z3733⟩,(R Z4654 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4667 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R Z5495 u117 117),Z1025,Z1025⟩,⟨Z2415,Z6392,Z2415,Z2415⟩,⟨Z3754,(R (R Z7250 u28 28) u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5008 u102 102) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5612,Z1235,Z1235⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6719 u68 68),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4098,(R Z7653 u99 99),Z4098,Z4098⟩⟩,⟨⟨(R u12 Z557 12),(R Z5273 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,(R Z5796 u112 112),Z1553,Z1553⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6863 u68 68) u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4311 u127 127)⟩,⟨⟨Z778,(R Z5378 u117 117),Z778,Z778⟩,⟨(R u7 Z1996 7),(R Z6074 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3498,Z7035,Z3498,Z3498⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4714 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z5519 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,Z7309,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z339 7),Z5045,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5639 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6753 u68 68),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4199 u93 93),(R (R Z7780 u99 99) u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R Z650 u93 93),(R Z5302 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5834 u117 117) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z3231,Z6898,Z3231,Z3231⟩,Z4346⟩,⟨⟨(R u65 Z851 65),(R Z5401 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6164 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3564,Z7059,Z3564,Z3564⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4938 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z2579 54),(R Z6536 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3881,(R Z7421 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u12 Z443 12),(R Z5211 u102 102),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1375,(R Z5730 u102 102),Z1375,Z1375⟩,⟨(R u121 Z2957 121),(R Z6781 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4249 u127 127)⟩,⟨⟨Z687,(R Z5326 u127 127),Z687,Z687⟩,⟨Z1656,(R Z5956 u68 68),Z1656,Z1656⟩,⟨Z3339,Z6931,Z3339,Z3339⟩,(R Z4383 u93 93)⟩,⟨⟨(R u84 Z902 84),(R (R Z5427 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2241 u99 99),Z6240,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3611,(R Z7108 u28 28),Z3611,Z3611⟩,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6602 u98 98) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4067 u93 93),(R (R Z7524 u28 28) u99 99),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R Z492 u76 76),Z5238,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,(R Z5754 u112 112),Z1433,Z1433⟩,⟨(R u57 Z3022 57),(R Z6820 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4276⟩,⟨⟨(R u7 Z714 7),Z5346,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R (R Z6002 u68 68) u99 99),Z1879,Z1879⟩,⟨Z3425,Z6979,Z3425,Z3425⟩,(R Z4415 u93 93)⟩,⟨⟨Z943,(R Z5466 u112 112),Z943,Z943⟩,⟨Z2342,Z6306,Z2342,Z2342⟩,⟨Z3666,Z7199,Z3666,Z3666⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4676,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5502 u127 127),Z1044,Z1044⟩,⟨Z2427,Z6414,Z2427,Z2427⟩,⟨Z3760,Z7262,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z309 7),Z5015,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),Z5619,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6728 u68 68),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4108 u117 117),(R Z7688 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5284 u127 127),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1560,(R Z5810 u127 127),Z1560,Z1560⟩,⟨(R Z3119 u116 116),Z6884,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R Z5383 u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R u57 Z2089 57),Z6104,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3505,Z7041,Z3505,Z3505⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4719 u117 117) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 Z1095 54),(R (R (R Z5535 u93 93) u102 102) u112 112),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2535 121),(R Z6496 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,(R Z7346 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5053 u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5648 u117 117),Z1339,Z1339⟩,⟨(R u57 Z2941 57),(R (R Z6757 u68 68) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4204,(R (R Z7802 u98 98) u99 99),Z4204,Z4204⟩⟩,⟨⟨Z654,(R Z5308 u117 117),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5842 u112 112) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6905,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4354 u117 117)⟩,⟨⟨Z864,(R Z5407 u127 127),Z864,Z864⟩,⟨(R Z2187 u98 98),Z6180,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3572,Z7069,Z3572,Z3572⟩,Z4555⟩⟩,⟨⟨⟨Z88,Z4944,Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5561 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2611 u98 98) u118 118),(R Z6560 u28 28),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,⟨Z3886,(R Z7444 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z459,(R Z5218 u117 117),Z459,Z459⟩,⟨Z1389,(R (R Z5736 u102 102) u112 112),Z1389,Z1389⟩,⟨(R u121 Z2961 121),(R Z6790 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4254⟩,⟨⟨Z693,(R Z5332 u93 93),Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z5970 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3353,Z6937,Z3353,Z3353⟩,(R Z4388 u93 93)⟩,⟨⟨(R u84 Z906 84),Z5435,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6252,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3616,(R Z7138 u99 99),Z3616,Z3616⟩,Z4603⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4973 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1196,Z1196⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6644 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z4072,Z7567,Z4072,Z4072⟩⟩,⟨⟨(R u12 Z499 12),(R Z5243 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1458,Z5766,Z1458,Z1458⟩,⟨(R u57 Z3032 57),(R Z6826 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4283⟩,⟨⟨(R u7 Z722 7),(R Z5351 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z6020 u68 68),Z1894,Z1894⟩,⟨Z3433,(R (R Z6994 u28 28) u99 99),Z3433,Z3433⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z961,Z5475,Z961,Z961⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨Z3708,Z7216,Z3708,Z3708⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4690 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R (R Z5510 u93 93) u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z6440,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,⟨Z3776,(R Z7277 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z316 7),(R Z5029 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5625 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2840,(R (R Z6738 u28 28) u68 68),Z2840,Z2840⟩,⟨(R Z4118 u127 127),(R Z7717 u99 99),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨Z615,(R Z5288 u117 117),Z615,Z615⟩,⟨Z1571,(R Z5821 u112 112),Z1571,Z1571⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4326 u102 102)⟩,⟨⟨(R u1 Z819 1),(R Z5390 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u121 Z2115 121),Z6124,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3521,(R Z7046 u99 99),Z3521,Z3521⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4732 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u118 118),(R (R Z5540 u93 93) u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2548 121),(R Z6506 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7367,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z421 65),Z5198,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5711 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2949 121),(R Z6766 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4216,(R Z7831 u99 99),Z4216,Z4216⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5314,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1638,(R (R Z5852 u112 112) u127 127),Z1638,Z1638⟩,⟨Z3318,Z6918,Z3318,Z3318⟩,Z4364⟩,⟨⟨(R Z885 u20 20),(R Z5417 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2207,Z6192,Z2207,Z2207⟩,⟨Z3589,Z7073,Z3589,Z3589⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5566 u93 93) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2620,(R Z6574 u99 99),Z2620,Z2620⟩,⟨Z4055,(R Z7454 u99 99),Z4055,Z4055⟩⟩,⟨⟨Z483,(R (R Z5224 u93 93) u102 102),Z483,Z483⟩,⟨Z1393,(R Z5741 u102 102),Z1393,Z1393⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6800 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4259 u93 93)⟩,⟨⟨Z700,(R (R Z5336 u93 93) u117 117),Z700,Z700⟩,⟨Z1729,(R Z5980 u68 68),Z1729,Z1729⟩,⟨Z3373,Z6959,Z3373,Z3373⟩,(R (R Z4394 u93 93) u112 112)⟩,⟨⟨Z910,(R Z5439 u117 117),Z910,Z910⟩,⟨Z2310,(R Z6268 u99 99),Z2310,Z2310⟩,⟨Z3642,Z7179,Z3642,Z3642⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨Z265,Z4982,Z265,Z265⟩,⟨(R u120 Z1212 120),(R (R Z5601 u102 102) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6672,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z4086,(R Z7612 u99 99),Z4086,Z4086⟩⟩,⟨⟨Z535,(R Z5260 u102 102),Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5773 u112 112) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z3047 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4290⟩,⟨⟨(R u12 Z764 12),(R (R Z5366 u102 102) u112 112),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6040,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3446,Z7003,Z3446,Z3446⟩,Z4432⟩,⟨⟨(R u84 Z1001 84),(R Z5481 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3716,(R Z7220 u99 99),Z3716,Z3716⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4702,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z5514 u93 93) u112 112),Z1076,Z1076⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6456 u28 28),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3805,Z7298,Z3805,Z3805⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z5036 u112 112),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨Z1288,(R Z5633 u112 112),Z1288,Z1288⟩,⟨(R Z2849 u56 56),(R Z6748 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4192,(R (R Z7751 u28 28) u99 99),Z4192,Z4192⟩⟩,⟨⟨Z625,(R (R Z5294 u112 112) u117 117),Z625,Z625⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5827 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4336⟩,⟨⟨(R u65 Z843 65),(R Z5396 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2123 121),Z6136,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3546,Z7054,Z3546,Z3546⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4927,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),(R (R Z5547 u93 93) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2570,Z6524,Z2570,Z2570⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z428 65),(R Z5204 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z5717 u102 102),Z1370,Z1370⟩,⟨(R u121 Z2953 121),(R (R Z6772 u68 68) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4232⟩,⟨⟨Z679,Z5319,Z679,Z679⟩,⟨Z1651,(R (R Z5859 u117 117) u127 127),Z1651,Z1651⟩,⟨Z3325,Z6923,Z3325,Z3325⟩,(R Z4370 u93 93)⟩,⟨⟨Z895,(R Z5423 u93 93),Z895,Z895⟩,⟨(R u108 Z2219 108),Z6212,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3595,(R Z7080 u116 116),Z3595,Z3595⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z194,Z4958,Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩,⟨Z4060,(R Z7468 u99 99),Z4060,Z4060⟩⟩,⟨⟨(R Z488 u76 76),(R Z5230 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1425 84),(R (R Z5748 u102 102) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z3018,(R Z6809 u68 68),Z3018,Z3018⟩,Z4264⟩,⟨⟨Z704,Z5342,Z704,Z704⟩,⟨(R Z1789 u36 36),(R (R Z5992 u28 28) u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z5458 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6292,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3649,Z7190,Z3649,Z3649⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4990 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1219 84),(R Z5606 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u54 Z2729 54),(R Z6713 u68 68),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4092,(R Z7636 u99 99),Z4092,Z4092⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5264 u102 102) u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1542 126),(R (R Z5785 u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z3060 121),(R Z6850 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4306⟩,⟨⟨Z774,(R (R Z5372 u102 102) u127 127),Z774,Z774⟩,⟨(R u7 Z1990 7),Z6058,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3454,(R Z7019 u99 99),Z3454,Z3454⟩,Z4438⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5488 u112 112),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2407,Z6360,Z2407,Z2407⟩,⟨Z3735,Z7232,Z3735,Z3735⟩,(R (R Z4658 u112 112) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4668 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z5497,Z1032,Z1032⟩,⟨Z2418,Z6400,Z2418,Z2418⟩,⟨Z3756,(R Z7254 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z305 7),(R Z5010 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5613 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6722 u68 68),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4099,(R Z7667 u99 99),Z4099,Z4099⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z5277,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1554,(R (R Z5798 u112 112) u117 117),Z1554,Z1554⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6866 u68 68) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4312 u127 127)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5380,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3500,Z7037,Z3500,Z3500⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4715 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u54 Z1086 54),(R (R Z5520 u93 93) u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u57 Z2516 57),Z6484,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3830,Z7320,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z340 7),(R Z5046 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,Z5641,Z1328,Z1328⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R Z6754 u28 28) u68 68),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨(R Z4200 u93 93),(R Z7781 u99 99),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5303 u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1606,(R Z5838 u112 112),Z1606,Z1606⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6899 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4347⟩,⟨⟨(R u65 Z853 65),(R (R Z5402 u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6168,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3566,(R Z7061 u99 99),Z3566,Z3566⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4939,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2584 u58 58),(R (R Z6542 u28 28) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3882,(R Z7427 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R u12 Z452 12),Z5214,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1377,(R (R Z5731 u102 102) u127 127),Z1377,Z1377⟩,⟨(R u121 Z2958 121),(R Z6782 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4250 u127 127)⟩,⟨⟨Z689,(R Z5327 u93 93),Z689,Z689⟩,⟨Z1657,(R Z5960 u68 68),Z1657,Z1657⟩,⟨Z3341,Z6933,Z3341,Z3341⟩,(R Z4384 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z5429 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6244,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3613,(R Z7128 u28 28),Z3613,Z3613⟩,(R Z4595 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4968 u93 93) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2661 u116 116),(R Z6618 u98 98),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4068 u93 93),(R Z7532 u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z493,(R Z5240 u112 112),Z493,Z493⟩,⟨(R u84 Z1435 84),Z5755,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z3029 57),(R (R Z6821 u68 68) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4278⟩,⟨⟨(R u7 Z716 7),Z5347,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,(R (R Z6004 u68 68) u99 99),Z1885,Z1885⟩,⟨Z3427,(R Z6980 u116 116),Z3427,Z3427⟩,(R Z4416 u93 93)⟩,⟨⟨(R u84 Z948 84),Z5467,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2344,Z6308,Z2344,Z2344⟩,⟨Z3668,(R Z7200 u116 116),Z3668,Z3668⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4686,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5504 u117 117),Z1046,Z1046⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6416,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3762,(R Z7272 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z310 7),(R Z5017 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1253 57),(R Z5621 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6732 u68 68),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z4114,(R (R Z7690 u28 28) u99 99),Z4114,Z4114⟩⟩,⟨⟨Z599,(R Z5285 u112 112),Z599,Z599⟩,⟨Z1564,(R (R Z5813 u117 117) u127 127),Z1564,Z1564⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4318⟩,⟨⟨Z811,Z5384,Z811,Z811⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3506,Z7042,Z3506,Z3506⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4720 u117 117) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5536 u93 93) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2541 121),Z6498,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3858,(R Z7356 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z398 1),(R Z5194 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5649 u117 117) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2946 57),(R Z6758 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4209 u102 102),(R Z7820 u99 99),(R Z4209 u102 102),(R Z4209 u102 102)⟩⟩,⟨⟨Z657,(R (R Z5309 u117 117) u127 127),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5846 u112 112) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z3303 126),(R Z6910 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4355 u117 117)⟩,⟨⟨Z873,(R Z5411 u127 127),Z873,Z873⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨Z3574,Z7070,Z3574,Z3574⟩,Z4558⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4945 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2612 u98 98) u116 116) u118 118),(R (R Z6562 u28 28) u116 116),(R (R (R Z2612 u98 98) u116 116) u118 118),(R (R (R Z2612 u98 98) u116 116) u118 118)⟩,⟨(R Z3947 u112 112),(R (R Z7446 u28 28) u99 99),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩,⟨⟨Z472,Z5220,Z472,Z472⟩,⟨Z1390,(R (R (R Z5737 u102 102) u112 112) u127 127),Z1390,Z1390⟩,⟨(R u121 Z2962 121),(R (R Z6791 u68 68) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4255⟩,⟨⟨Z695,(R (R Z5333 u93 93) u112 112),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5972 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z3357,(R Z6939 u99 99),Z3357,Z3357⟩,(R Z4390 u93 93)⟩,⟨⟨Z907,(R Z5436 u112 112),Z907,Z907⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6256 u28 28),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3618,(R Z7155 u99 99),Z3618,Z3618⟩,Z4614⟩⟩,⟨⟨⟨Z247,(R (R Z4975 u93 93) u117 117),Z247,Z247⟩,⟨(R Z1203 u20 20),(R (R Z5586 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2665 u99 99),(R Z6652 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4080 u102 102),(R Z7581 u99 99),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨(R u12 Z500 12),(R Z5246 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,(R Z5767 u127 127),Z1461,Z1461⟩,⟨(R u57 Z3033 57),(R (R Z6832 u68 68) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4284⟩,⟨⟨(R u7 Z723 7),(R Z5363 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R (R Z6022 u68 68) u116 116),Z1897,Z1897⟩,⟨Z3437,(R Z6995 u28 28),Z3437,Z3437⟩,(R Z4426 u102 102)⟩,⟨⟨Z969,Z5476,Z969,Z969⟩,⟨(R u126 Z2380 126),(R Z6322 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4691 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5511 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6448,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3789,Z7280,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z317 7),Z5030,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5628 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2842,(R Z6739 u68 68),Z2842,Z2842⟩,⟨(R Z4119 u127 127),(R (R Z7733 u28 28) u98 98),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨Z620,Z5290,Z620,Z620⟩,⟨Z1574,(R (R Z5822 u112 112) u127 127),Z1574,Z1574⟩,⟨(R u126 Z3200 126),Z6889,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4328 u102 102)⟩,⟨⟨(R u1 Z821 1),Z5391,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3522,Z7050,Z3522,Z3522⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4921,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),(R (R Z5544 u93 93) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2556 u117 117),(R Z6508 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3862,(R Z7377 u99 99),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z422 65),Z5200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5713 u102 102) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2950 121),(R Z6767 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4221,(R Z7852 u116 116),Z4221,Z4221⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5316 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5855,Z1640,Z1640⟩,⟨Z3319,Z6920,Z3319,Z3319⟩,(R Z4366 u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z5418 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2212 u44 44),(R Z6196 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3591,(R Z7075 u99 99),Z3591,Z3591⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5567 u93 93) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2623,(R Z6576 u99 99),Z2623,Z2623⟩,⟨Z4056,Z7458,Z4056,Z4056⟩⟩,⟨⟨Z484,(R Z5226 u93 93),Z484,Z484⟩,⟨Z1421,(R (R Z5742 u102 102) u127 127),Z1421,Z1421⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6803 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4260 u93 93)⟩,⟨⟨Z701,(R Z5338 u93 93),Z701,Z701⟩,⟨Z1779,(R Z5984 u68 68),Z1779,Z1779⟩,⟨Z3380,Z6962,Z3380,Z3380⟩,(R Z4399 u93 93)⟩,⟨⟨Z915,Z5441,Z915,Z915⟩,⟨(R (R Z2316 u46 46) u61 61),Z6272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3644,Z7185,Z3644,Z3644⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4984 u112 112),Z267,Z267⟩,⟨(R u84 Z1213 84),(R Z5602 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u54 Z2720 54),(R Z6704 u116 116),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z4088,(R Z7615 u99 99),Z4088,Z4088⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5261 u102 102) u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5775 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z3048 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4291⟩,⟨⟨Z768,(R Z5367 u102 102),Z768,Z768⟩,⟨(R (R Z1923 u103 103) u117 117),Z6048,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3447,Z7006,Z3447,Z3447⟩,Z4434⟩,⟨⟨(R u84 Z1007 84),Z5482,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2402,Z6348,Z2402,Z2402⟩,⟨Z3719,Z7224,Z3719,Z3719⟩,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5515 u93 93),Z1077,Z1077⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6460,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3806,(R Z7300 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5038 u112 112) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5634 u112 112) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2858 120),(R Z6749 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4194,(R (R Z7753 u28 28) u99 99),Z4194,Z4194⟩⟩,⟨⟨Z632,(R (R Z5297 u112 112) u127 127),Z632,Z632⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5828 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z3206 126),(R Z6893 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4340⟩,⟨⟨(R u65 Z845 65),(R Z5397 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2125 121),(R Z6144 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4930 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5549 u93 93),Z1129,Z1129⟩,⟨(R u54 Z2572 54),(R Z6528 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3868,(R Z7415 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z431 65),(R Z5207 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5721 u102 102) u117 117),Z1372,Z1372⟩,⟨(R u121 Z2954 121),(R Z6773 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4240 u117 117)⟩,⟨⟨Z680,(R Z5320 u112 112),Z680,Z680⟩,⟨Z1653,(R Z5864 u117 117),Z1653,Z1653⟩,⟨Z3326,(R Z6925 u99 99),Z3326,Z3326⟩,(R Z4371 u93 93)⟩,⟨⟨Z897,(R (R Z5424 u93 93) u112 112),Z897,Z897⟩,⟨(R u108 Z2221 108),Z6224,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3596,Z7098,Z3596,Z3596⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4959 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5572 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2637,(R Z6594 u116 116),Z2637,Z2637⟩,⟨Z4062,(R Z7471 u99 99),Z4062,Z4062⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5231 u93 93) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1427,(R (R (R Z5749 u102 102) u117 117) u127 127),Z1427,Z1427⟩,⟨(R u57 Z3019 57),(R (R Z6811 u68 68) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4272 u102 102)⟩,⟨⟨(R u7 Z707 7),Z5343,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u36 36),(R Z5994 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z3386,Z6973,Z3386,Z3386⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z940 u20 20),(R (R Z5460 u102 102) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2323,Z6296,Z2323,Z2323⟩,⟨Z3651,Z7191,Z3651,Z3651⟩,Z4630⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z5002 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5607 u102 102) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2735,(R Z6714 u68 68),Z2735,Z2735⟩,⟨(R Z4093 u112 112),Z7637,(R Z4093 u112 112),(R Z4093 u112 112)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5266 u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1544 126),Z5790,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z3069 u127 127),(R Z6853 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4307⟩,⟨⟨(R u12 Z775 12),Z5374,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3456,(R Z7021 u99 99),Z3456,Z3456⟩,Z4439⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5490 u112 112) u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z2409,(R Z6364 u28 28),Z2409,Z2409⟩,⟨Z3737,Z7235,Z3737,Z3737⟩,(R (R Z4659 u112 112) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4670 u112 112) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5498 u127 127),Z1038,Z1038⟩,⟨Z2420,Z6404,Z2420,Z2420⟩,⟨Z3758,(R (R Z7255 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5011 u102 102) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5616 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6724 u68 68) u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4102,(R Z7672 u99 99),Z4102,Z4102⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5278 u112 112),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1557,Z5802,Z1557,Z1557⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6868 u68 68) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4314 u93 93)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z5381 u127 127),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z3501,Z7038,Z3501,Z3501⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4716 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R Z5532 u93 93) u102 102),Z1088,Z1088⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3833,Z7332,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z342 7),(R Z5050 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R Z5642 u127 127),Z1336,Z1336⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6755 u68 68),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z4202,(R Z7794 u116 116),Z4202,Z4202⟩⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨Z1614,(R (R Z5839 u112 112) u117 117),Z1614,Z1614⟩,⟨(R (R Z3233 u61 61) u64 64),Z6900,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4350⟩,⟨⟨(R u65 Z854 65),Z5403,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6172,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3569,Z7062,Z3569,Z3569⟩,(R (R Z4551 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4941 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z5559 u93 93) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2607 u98 98) u116 116) u118 118),(R Z6548 u28 28),(R (R (R Z2607 u98 98) u116 116) u118 118),(R (R (R Z2607 u98 98) u116 116) u118 118)⟩,⟨Z3883,(R Z7437 u99 99),Z3883,Z3883⟩⟩,⟨⟨(R u12 Z453 12),Z5216,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1384,(R (R Z5732 u102 102) u112 112),Z1384,Z1384⟩,⟨(R u121 Z2959 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4251 u127 127)⟩,⟨⟨Z691,(R (R Z5329 u93 93) u102 102),Z691,Z691⟩,⟨Z1658,(R Z5964 u68 68),Z1658,Z1658⟩,⟨Z3351,Z6934,Z3351,Z3351⟩,(R Z4386 u93 93)⟩,⟨⟨(R u84 Z904 84),Z5433,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z2271 108),Z6248,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3614,(R Z7134 u28 28),Z3614,Z3614⟩,Z4598⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5580 u93 93) u127 127),Z1182,Z1182⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6630 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4070,(R Z7546 u99 99),Z4070,Z4070⟩⟩,⟨⟨(R u12 Z496 12),Z5241,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u84 Z1438 84),(R Z5761 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z3030 57),(R (R Z6822 u68 68) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4279⟩,⟨⟨(R u7 Z719 7),(R Z5348 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z6008 u68 68),Z1888,Z1888⟩,⟨Z3428,Z6981,Z3428,Z3428⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z5472 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2345,(R Z6310 u28 28),Z2345,Z2345⟩,⟨Z3670,(R Z7208 u99 99),Z3670,Z3670⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4687,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R (R Z5505 u117 117) u127 127),Z1047,Z1047⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6424 u99 99),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3763,(R Z7275 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z314 7),Z5021,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),Z5623,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2825,(R Z6733 u68 68),Z2825,Z2825⟩,⟨Z4115,(R Z7698 u99 99),Z4115,Z4115⟩⟩,⟨⟨Z606,Z5286,Z606,Z606⟩,⟨Z1565,(R Z5817 u112 112),Z1565,Z1565⟩,⟨(R u126 Z3195 126),Z6886,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4319⟩,⟨⟨(R u1 Z814 1),(R Z5386 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2097 57),Z6116,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3517,(R Z7043 u28 28),Z3517,Z3517⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4730 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5537 u93 93) u102 102),Z1105,Z1105⟩,⟨(R u121 Z2542 121),Z6500,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3859,(R (R Z7360 u28 28) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z415 65),Z5195,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5652 u127 127),Z1358,Z1358⟩,⟨(R u57 Z2947 57),(R Z6761 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4211 u102 102),(R Z7822 u99 99),(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩,⟨⟨Z663,(R Z5312 u127 127),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5848 u112 112) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6911,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4356 u117 117)⟩,⟨⟨Z882,(R Z5413 u117 117),Z882,Z882⟩,⟨Z2202,Z6184,Z2202,Z2202⟩,⟨Z3575,Z7071,Z3575,Z3575⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5564 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩,⟨Z3967,(R Z7450 u28 28),Z3967,Z3967⟩⟩,⟨⟨Z473,(R Z5221 u127 127),Z473,Z473⟩,⟨Z1391,(R Z5738 u102 102),Z1391,Z1391⟩,⟨(R u121 Z2963 121),(R Z6797 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4256⟩,⟨⟨Z696,(R Z5334 u93 93),Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z5976 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3359,Z6940,Z3359,Z3359⟩,(R Z4391 u93 93)⟩,⟨⟨Z908,Z5437,Z908,Z908⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3619,(R Z7157 u99 99),Z3619,Z3619⟩,Z4616⟩⟩,⟨⟨⟨Z261,(R Z4980 u102 102),Z261,Z261⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5599 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2668,Z6664,Z2668,Z2668⟩,⟨Z4082,(R (R Z7590 u28 28) u99 99),Z4082,Z4082⟩⟩,⟨⟨(R u12 Z503 12),(R Z5258 u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5768 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z3034 57),(R Z6833 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4286 u112 112)⟩,⟨⟨(R u7 Z725 7),(R Z5364 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z6028 u68 68),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨Z3443,(R (R Z6999 u28 28) u116 116),Z3443,Z3443⟩,Z4430⟩,⟨⟨(R u84 Z997 84),(R Z5477 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u126 Z2384 126),Z6328,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3713,Z7218,Z3713,Z3713⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4695 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5512 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6450,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3795,Z7295,Z3795,Z3795⟩⟩,⟨⟨(R u71 Z325 71),Z5034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5631 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2843,(R Z6745 u68 68),Z2843,Z2843⟩,⟨(R Z4120 u127 127),(R (R Z7739 u28 28) u116 116),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z621,(R Z5291 u127 127),Z621,Z621⟩,⟨Z1579,(R Z5824 u117 117),Z1579,Z1579⟩,⟨(R u126 Z3202 126),Z6890,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4330⟩,⟨⟨(R u1 Z823 1),(R Z5393 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2119 121),Z6128,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3524,(R Z7051 u116 116),Z3524,Z3524⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4924,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),(R Z5545 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,⟨Z3863,(R Z7409 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z424 65),(R Z5201 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5715 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2951 121),(R Z6768 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4226 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5317,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R Z5856 u127 127),Z1644,Z1644⟩,⟨Z3320,Z6921,Z3320,Z3320⟩,(R Z4367 u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5421 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2213 u44 44),Z6200,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3593,Z7076,Z3593,Z3593⟩,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5568 u93 93) u112 112) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2625,Z6580,Z2625,Z2625⟩,⟨Z4058,(R Z7459 u116 116),Z4058,Z4058⟩⟩,⟨⟨Z485,(R Z5227 u93 93),Z485,Z485⟩,⟨(R u84 Z1422 84),(R (R Z5743 u102 102) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6806 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4262⟩,⟨⟨Z702,(R (R Z5339 u93 93) u127 127),Z702,Z702⟩,⟨(R Z1787 u36 36),(R Z5986 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3382,Z6968,Z3382,Z3382⟩,(R Z4402 u93 93)⟩,⟨⟨Z917,(R Z5454 u102 102),Z917,Z917⟩,⟨(R (R Z2318 u46 46) u61 61),Z6284,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3645,Z7188,Z3645,Z3645⟩,(R Z4621 u112 112)⟩⟩,⟨⟨⟨Z268,Z4985,Z268,Z268⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5603 u102 102),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u54 Z2722 54),Z6708,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4089,(R Z7617 u99 99),Z4089,Z4089⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5262 u102 102),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 Z1539 126),(R Z5778 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z3058 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4294⟩,⟨⟨(R u12 Z770 12),(R (R Z5369 u102 102) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨Z3451,Z7008,Z3451,Z3451⟩,Z4435⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5484 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2404,Z6352,Z2404,Z2404⟩,⟨Z3722,Z7227,Z3722,Z3722⟩,(R Z4653 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4706 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5516 u93 93),Z1079,Z1079⟩,⟨Z2507,(R Z6466 u99 99),Z2507,Z2507⟩,⟨Z3817,Z7301,Z3817,Z3817⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5041 u112 112) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5637 u112 112) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6751 u68 68),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4195,(R (R Z7757 u28 28) u116 116),Z4195,Z4195⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5299 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5831 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z3209 126),(R Z6894 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4342 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5398 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2128 121),Z6148,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3550,Z7056,Z3550,Z3550⟩,(R (R Z4537 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z2573 54),Z6532,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3875,(R Z7416 u99 99),Z3875,Z3875⟩⟩,⟨⟨Z436,(R Z5208 u93 93),Z436,Z436⟩,⟨Z1373,(R (R Z5724 u102 102) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2955 121),(R Z6776 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩,⟨⟨Z683,Z5321,Z683,Z683⟩,⟨Z1654,(R Z5868 u127 127),Z1654,Z1654⟩,⟨Z3333,Z6926,Z3333,Z3333⟩,(R Z4372 u93 93)⟩,⟨⟨Z899,(R Z5425 u93 93),Z899,Z899⟩,⟨(R u108 Z2222 108),Z6232,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3608,Z7104,Z3608,Z3608⟩,Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4962 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2652,(R Z6596 u116 116),Z2652,Z2652⟩,⟨Z4064,(R Z7473 u99 99),Z4064,Z4064⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5234 u93 93) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1429 84),(R (R Z5752 u102 102) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z3020 57),(R Z6815 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4274⟩,⟨⟨(R u7 Z710 7),Z5344,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5996 u68 68),Z1791,Z1791⟩,⟨Z3388,(R Z6975 u99 99),Z3388,Z3388⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z941 u20 20),(R (R Z5463 u102 102) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2336,Z6298,Z2336,Z2336⟩,⟨Z3663,(R Z7192 u28 28),Z3663,Z3663⟩,Z4632⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5004 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u120 Z1223 120),Z5609,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2745 u61 61),(R Z6715 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4094 u112 112),(R (R Z7645 u28 28) u99 99),(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5267 u102 102) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1545 126),(R Z5792 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z3071,(R Z6855 u68 68),Z3071,Z3071⟩,Z4308⟩,⟨⟨(R u12 Z776 12),(R Z5375 u112 112),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u7 Z1993 7),(R Z6064 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3458,Z7024,Z3458,Z3458⟩,(R Z4442 u112 112)⟩,⟨⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z5493 u112 112) u127 127),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z2411,Z6368,Z2411,Z2411⟩,⟨Z3739,(R Z7241 u99 99),Z3739,Z3739⟩,(R (R Z4660 u112 112) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23122 ok23122)
