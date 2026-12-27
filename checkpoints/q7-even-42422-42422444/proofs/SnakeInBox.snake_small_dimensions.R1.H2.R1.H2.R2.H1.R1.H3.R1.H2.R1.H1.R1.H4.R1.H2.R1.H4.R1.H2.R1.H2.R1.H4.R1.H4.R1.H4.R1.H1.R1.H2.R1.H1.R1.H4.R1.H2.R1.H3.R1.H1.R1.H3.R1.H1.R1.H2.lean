import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s31197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822230220953321111580) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 119853210615880) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 891809487940616214) (lf 16040730831) (lf 16040730831)) (lf 3178801)) (node (node (lf 385031) (lf 810740299956912168) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 7674512142180183867400) (lf 7449600047) (lf 7449600047)) (node (lf 14564376728) (lf 1044949473497317408) (lf 14564376728) (lf 14564376728)) (lf 3482023)) (node (node (lf 954862087250813074) (lf 8412670155297269645356) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120606745) (lf 972888579313844232) (lf 8120606745) (lf 8120606745)) (node (lf 127558718603460) (lf 972891880533131312) (lf 127558718603460) (lf 127558718603460)) (lf 954863185621057590)) (node (node (lf 2214846487) (lf 837769591081353270) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 891794094777614356) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 810731502253277208))) (node (node (node (lf 1409359877) (lf 7527109337371195686940) (lf 1409359877) (lf 1409359877)) (node (lf 792726454291169416) (lf 8412697194487219961932) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912791199888) (lf 1071965570347876374) (lf 114912791199888) (lf 114912791199888)) (lf 3522875)) (node (node (lf 1187857) (lf 1053934678895558696) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 6051225685288554807304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 745557) (lf 7674737337554715590692) (lf 745557) (lf 745557)) (lf 3359103)) (node (node (lf 2214797333) (lf 7822239241346715402292) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454618) (lf 7231790286609372577804) (lf 104466155454618) (lf 104466155454618)) (node (lf 15235342503) (lf 127557845893182) (lf 15235342503) (lf 15235342503)) (lf 112156629106699)) (node (node (lf 1318945) (lf 918834385984782390) (lf 1318945) (lf 1318945)) (node (lf 1477224663142137864) (lf 1044926382947483668) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3187075) (lf 981868287690866712))) (node (node (node (lf 40134926016521) (lf 8633995046589074866204) (lf 40134926016521) (lf 40134926016521)) (node (lf 128654538801323) (lf 981901275053113428) (lf 128654538801323) (lf 128654538801323)) (node (lf 14698569875) (lf 972891879056736282) (lf 14698569875) (lf 14698569875)) (lf 3162443)) (node (node (lf 11879456905) (lf 8412697174696010661928) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 6125057697579801018376) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 972885282792177702) (lf 6376054815) (lf 6376054815)) (lf 1026904286984699928)) (node (node (lf 85231410240267290920763402) (lf 981883680853655604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819243169) (lf 7674539165976971395084) (lf 12819243169) (lf 12819243169)) (node (lf 1630363545429098538) (lf 127557845991498) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 6346382606463792283672)) (node (node (lf 1351717) (lf 1053942375477149750) (lf 1351717) (lf 1351717)) (node (lf 1053955576194228418) (lf 8781541973183208931348) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3211535) (lf 963853889584152600))) (node (node (node (lf 80999653353768227677749252) (lf 1026906485001322524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1026940569861783642) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 7231979448788838760480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3514795)) (node (node (lf 29139004497941) (lf 8043600165833586163756) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 7674638242969750470664) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 7674737340853250474026) (lf 7181475939) (lf 7181475939)) (lf 954855489039663144)) (node (node (lf 1286173) (lf 954862085102796852) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 972874285930905612) (lf 15235375299) (lf 15235375299)) (lf 131407344681134) (lf 8412471985918548705304)) (node (node (lf 1368103) (lf 1026922976333529146) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 747687700647411734) (lf 112713499443340) (lf 112713499443340)) (lf 3211553) (lf 7822176177757792567324)))) (node (node (node (node (lf 155659) (lf 8633886960198017777692) (lf 155659) (lf 155659)) (node (lf 2751766537) (lf 128649974775880) (lf 2751766537) (lf 2751766537)) (node (lf 14966972615) (lf 891817184522125334) (lf 14966972615) (lf 14966972615)) (lf 3391797)) (node (node (lf 81605370723245044590002182) (lf 7896026211044618059816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 738665108095549448) (lf 16040468655) (lf 16040468655)) (node (lf 6376087579) (lf 1071975469308297248) (lf 6376087579) (lf 6376087579)) (lf 3473779)) (node (node (lf 47832447000599) (lf 963864884700430380) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405189058061467672) (lf 8781587002582412951560) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 127558718357668) (lf 127557845778480) (lf 127558718357668) (lf 127558718357668)) (lf 100064618807350)) (node (node (lf 4228112411) (lf 837769594302578742) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 1071938082556788756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974935) (lf 6863008534118911098904))) (node (node (node (lf 2483134469) (lf 837755300651417628) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915941000) (lf 1053954470105055308) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 127557308121110) (lf 1728595) (lf 1728595)) (lf 3309887)) (node (node (lf 5435957261) (lf 918826689403387944) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 7305604282303086018568) (lf 97318390276241) (lf 97318390276241)) (node (lf 794701) (lf 1044949473765752868) (lf 794701) (lf 794701)) (lf 3473791)) (node (node (lf 119307817394325) (lf 8412535051706494795828) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576148511) (lf 972858892767887372) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577519783) (lf 8781541999571487998020) (lf 16577519783) (lf 16577519783)) (lf 116557293224020)) (node (node (lf 10625756950164750401552) (lf 954863183003811894) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 99740291233317385788735498) (lf 8781415872393642328084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 83570937364504))) (node (node (node (lf 79791760605864921497911300) (lf 954848889352650780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8634103163766457532500) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 8781650062872800903194) (lf 119311307530389) (lf 119311307530389)) (lf 3490133)) (node (node (lf 14027202705) (lf 1053934678895755304) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 7674584199774221926408) (lf 3557072917) (lf 3557072917)) (node (lf 122610177982670) (lf 972891879862042662) (lf 122610177982670) (lf 122610177982670)) (lf 819740903148535836)) (node (node (lf 102815008792731) (lf 98964100153396) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752126112) (lf 972865489837752332) (lf 12752126112) (lf 12752126112)) (node (lf 129207851638955) (lf 1071975472529522768) (lf 129207851638955) (lf 129207851638955)) (lf 7526974227183351070744)) (node (node (lf 55528894341157) (lf 954865381221662778) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 999917874464931860) (lf 44535388921925) (lf 44535388921925)) (lf 3326223) (lf 8634058094784834912280))) (node (node (node (lf 112710479126669) (lf 7895981175048344272936) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119165653132) (lf 128650914381920) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804653084887) (lf 7305793446681575456800) (lf 135804653084887) (lf 135804653084887)) (lf 3457381)) (node (node (lf 86321931657363) (lf 7822257251347178405932) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 7305766411889671651336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925347) (lf 8781587021274110623786) (lf 1925347) (lf 1925347)) (lf 954857684640038923)) (node (node (lf 1946378261) (lf 8634040095779488186420) (lf 1946378261) (lf 1946378261)) (node (lf 55530505183301) (lf 7674737324360576057356) (lf 55530505183301) (lf 55530505183301)) (lf 202317522141232) (lf 6715389545532692463640)) (node (node (lf 10846928735012546469894) (lf 981896874993221704) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5436465223) (lf 909817289648668694) (lf 5436465223) (lf 5436465223)) (lf 3162407) (lf 756690507358601244)))) (node (node (node (node (lf 548883) (lf 7822239228152575868956) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 8043735291414593568844) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 891820483057057814) (lf 1712209) (lf 1712209)) (lf 3178809)) (node (node (lf 1695889) (lf 8633895973994342301736) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 882780298318888968) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 1044926384021225508) (lf 122610245066907) (lf 122610245066907)) (lf 3424633)) (node (node (lf 84023517546408279848181766) (lf 981879284820557868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629402) (lf 666609712141336588) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577847529) (lf 7674737351848366751806) (lf 16577847529) (lf 16577847529)) (lf 112159246352456)) (node (node (lf 6375858207) (lf 981884780365283382) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 7674566191972782178324) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023607) (lf 819738701508034584))) (node (node (node (lf 188423) (lf 85768350007324) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8043744303011894837332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 130856380121110) (lf 14430150867) (lf 14430150867)) (lf 3162439)) (node (node (lf 3288604689) (lf 8043735271623384268840) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 6051252706886319079432) (lf 1466419) (lf 1466419)) (node (lf 630813) (lf 7674638259462424887334) (lf 630813) (lf 630813)) (lf 702645113813434392)) (node (node (lf 972865490711117960) (lf 7527109350565335220276) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11732412989545260630046) (lf 792710503452557324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108013066850189478) (lf 127557845942340) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 119855827910746)) (node (node (lf 88521223381137) (lf 8043744286519220420662) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 7674638249566820237332) (lf 120410282221763) (lf 120410282221763)) (lf 3227913) (lf 8412634115505134338072))) (node (node (node (lf 83572548509830) (lf 8043744272225569259548) (lf 83572548509830) (lf 83572548509830)) (node (lf 26941055082509) (lf 8412697199984778100822) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708308) (lf 1044926383752790048) (lf 118761551708308) (lf 118761551708308)) (lf 3473755)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 7231871349203642138632) (lf 12148162708) (lf 12148162708)) (node (lf 122609909481630) (lf 127557845696550) (lf 122609909481630) (lf 122609909481630)) (lf 963856091224653852)) (node (node (lf 120409073885339) (lf 8412634130898297126964) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 6494019602851450667020) (lf 13356277955) (lf 13356277955)) (lf 129207784521898) (lf 702645112806801432)) (node (node (lf 125905692598437) (lf 918836585008037946) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167947789) (lf 792721498568917014) (lf 5167947789) (lf 5167947789)) (lf 3277079) (lf 83570937561112))) (node (node (node (lf 112160656195725) (lf 6715425583125804515368) (lf 112160656195725) (lf 112160656195725)) (node (lf 3288719399) (lf 6272523563778688778248) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621101266) (lf 8781532972581023940640) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3441003)) (node (node (lf 117108525670547) (lf 94564443029548) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421737) (lf 8781505937789120135176) (lf 3691421737) (lf 3691421737)) (node (lf 55531981545509) (lf 972881984928333872) (lf 55531981545509) (lf 55531981545509)) (lf 98965106786356)) (node (node (lf 86322065875085) (lf 8634058110177997701172) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 8191291194421656813580) (lf 117111747289283) (lf 117111747289283)) (lf 1666396739890462770) (lf 774702705234247704)) (node (node (lf 12282306727) (lf 981901273039798344) (lf 12282306727) (lf 12282306727)) (node (lf 6375989323) (lf 118758396182550) (lf 6375989323) (lf 6375989323)) (lf 3309863) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597575) (lf 8412535038512355262492) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 954875279242330188) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448841) (lf 936857579513495574) (lf 5436448841) (lf 5436448841)) (lf 3359035)) (node (node (lf 1433759) (lf 954855485617012776) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 118756382785544) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 972874287541518372) (lf 122060489244826) (lf 122060489244826)) (lf 3539321)) (node (node (lf 1677910037) (lf 1026915281094344748) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 6124985642184786214924) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577798311) (lf 972891881472655422) (lf 16577798311) (lf 16577798311)) (lf 125353386082376)) (node (node (lf 12819095707) (lf 100063611781174) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 6272631656766815633428) (lf 44535120437257) (lf 44535120437257)) (lf 210014640652382) (lf 837753098406936600))) (node (node (node (lf 1368199) (lf 7822338307344378200092) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 963886876543598676) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 6494019610548032061466) (lf 14698602707) (lf 14698602707)) (lf 3293511)) (node (node (lf 10805715085) (lf 954855488033030184) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 7305631303900850290696) (lf 12282405043) (lf 12282405043)) (node (lf 6510338135) (lf 972881984257245222) (lf 6510338135) (lf 6510338135)) (lf 83571943997464)) (node (node (lf 972865490711117960) (lf 837768494790950964) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292335) (lf 936825693675896844) (lf 12819292335) (lf 12819292335)) (node (lf 15638233256) (lf 999917877820375110) (lf 15638233256) (lf 15638233256)) (lf 128651921014880)) (node (node (lf 725166411895472272) (lf 8412697182392592056374) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509461699) (lf 7305793440084505690132) (lf 129206509461699) (lf 129206509461699)) (lf 3178765) (lf 8412670144302153367576))) (node (node (node (lf 221195) (lf 981870488727535644) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1026940568519573594) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761367) (lf 7231916398394055458848) (lf 1761367) (lf 1761367)) (lf 3342687)) (node (node (lf 12013756563) (lf 8412526040109193527340) (lf 12013756563) (lf 12013756563)) (node (lf 3691405335) (lf 1044926382142177288) (lf 3691405335) (lf 3691405335)) (node (lf 53332689952801) (lf 7674638261661448142890) (lf 53332689952801) (lf 53332689952801)) (lf 85770967646236)) (node (node (lf 981871590655615122) (lf 8043735278220454035508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13624729795) (lf 8781415867995595816972) (lf 13624729795) (lf 13624729795)) (lf 909391) (lf 756688305114120216)) (node (node (lf 125355869667493) (lf 954865383637680186) (lf 125355869667493) (lf 125355869667493)) (node (lf 114912724033677) (lf 118757993480214) (lf 114912724033677) (lf 114912724033677)) (lf 3244315) (lf 6346436651858344083484))) (node (node (node (lf 253969) (lf 7896017203845363302440) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 7674476113383164837896) (lf 4228243499) (lf 4228243499)) (node (lf 119311441764505) (lf 1044943975939096608) (lf 119311441764505) (lf 119311441764505)) (lf 3375473)) (node (node (lf 117110136316053) (lf 918828890037256236) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120623145) (lf 1044942874816839688) (lf 8120623145) (lf 8120623145)) (node (lf 195719848296484) (lf 7674737344151785357360) (lf 195719848296484) (lf 195719848296484)) (lf 98965106982964)) (node (node (lf 86321998758028) (lf 98964100350004) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924366530) (lf 1071975467966119948) (lf 116561924366530) (lf 116561924366530)) (lf 1859795) (lf 810731500642664472)) (node (node (lf 26940786663461) (lf 116556286296136) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 891806189405683734) (lf 7449862223) (lf 7449862223)) (lf 3391789) (lf 774704905868115996))))) (node (node (node (node (node (lf 155653) (lf 8043591149838238384156) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 1053962166686400584) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 936845484885409814) (lf 13893198023) (lf 13893198023)) (lf 3211569)) (node (node (lf 385055) (lf 819747495990444072) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 972858892499451912) (lf 11879702699) (lf 11879702699)) (node (lf 14564360344) (lf 8781587015776552484896) (lf 14564360344) (lf 14564360344)) (lf 3359091)) (node (node (lf 954862087519248530) (lf 8634031084182186917932) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120508441) (lf 972891877848776712) (lf 8120508441) (lf 8120508441)) (node (lf 127558718603428) (lf 8191291214212866113584) (lf 127558718603428) (lf 127558718603428)) (lf 963870384875814966)) (node (node (lf 4228128799) (lf 7822257256844736544822) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 936830091722407956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991351) (lf 8412526029114077249560))) (node (node (node (lf 2483101701) (lf 7822257242551085383708) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957412) (lf 8634058123372137234508) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912791199888) (lf 936859778536783894) (lf 114912791199888) (lf 114912791199888)) (lf 3162431)) (node (node (lf 1140957193) (lf 92367030386728) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 6125012661583527231496) (lf 11879702701) (lf 11879702701)) (node (lf 745549) (lf 972886382169604132) (lf 745549) (lf 745549)) (lf 3383707)) (node (node (lf 1677893641) (lf 7896026217641687826484) (lf 1677893641) (lf 1677893641)) (node (lf 104466155389082) (lf 7305577262904345001996) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577847495) (lf 1071975471321563198) (lf 16577847495) (lf 16577847495)) (lf 981901273039798279)) (node (node (lf 10625473221738958618640) (lf 8412634131997808754742) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 6494019607249497178132) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 83569326751768))) (node (node (node (lf 40134926082057) (lf 918820093944234012) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 1026937269984690260) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1744981) (lf 8781587012478017601562) (lf 1744981) (lf 1744981)) (lf 3195211)) (node (node (lf 14026940553) (lf 8634058103580927934504) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 6272631650169745866760) (lf 12550824083) (lf 12550824083)) (node (lf 105784551419033653416149022) (lf 7674737338654227218470) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 83571944390680)) (node (node (lf 85232590831888008332066826) (lf 98962489540660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564849) (lf 972862191302819852) (lf 1564849) (lf 1564849)) (node (lf 1630363545428901930) (lf 8781650089261079969866) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 6715317487938654404632)) (node (node (lf 29140078370853) (lf 100063611977782) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398221003) (lf 972891878654083092) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3244303) (lf 8412679151501408124952))) (node (node (node (lf 81000833945388945089052676) (lf 1053928082765594652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 1053962167626055770) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110882003) (lf 7305766425083811184672) (lf 122610110882003) (lf 122610110882003)) (lf 3375461)) (node (node (lf 46731190542357) (lf 819749696624312364) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 972874285662470152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876195) (lf 8781541985277836836906) (lf 1876195) (lf 1876195)) (lf 92368037216296)) (node (node (lf 18143888236565) (lf 8043744285419708792884) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 8781442889593360089100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449747505) (lf 8633832914803465977880)) (node (node (lf 88858040197222780681601030) (lf 102262635233338) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968211596) (lf 765702099425329174) (lf 114362968211596) (lf 114362968211596)) (lf 3244321) (lf 8043537106642709839900)))) (node (node (node (node (lf 286731) (lf 810733702887145500) (lf 286731) (lf 286731)) (node (lf 3288670217) (lf 8053850184) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 936853181466918934) (lf 16040714439) (lf 16040714439)) (lf 3424565)) (node (node (lf 1187975) (lf 8043600163634562908200) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 747672307484508168) (lf 11745452199) (lf 11745452199)) (node (lf 6107521051) (lf 1044957170078826528) (lf 6107521051) (lf 6107521051)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 963864886311043116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 999917873659625480) (lf 1531963) (lf 1531963)) (node (lf 16040927459) (lf 1071975470382039088) (lf 16040927459) (lf 16040927459)) (lf 954865384644313146)) (node (node (lf 6375596059) (lf 918834384642572342) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 972862191839690772) (lf 13893165251) (lf 13893165251)) (lf 974903) (lf 819738699897421848))) (node (node (node (lf 4630618117) (lf 918820090991411228) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 112158239883340) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1071971067906097174) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 2214731785) (lf 8412634124301227360296) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 7674539163777948139528) (lf 11879686289) (lf 11879686289)) (node (lf 794653) (lf 999917875538673700) (lf 794653) (lf 794653)) (lf 3506559)) (node (node (lf 119307280490633) (lf 8633895980591412068404) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 8191020978444014092300) (lf 4228341815) (lf 4228341815)) (node (lf 1108016365787955398) (lf 972891881875308612) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 981902375571374166)) (node (node (lf 88521357631641) (lf 8412670160794827784246) (lf 88521357631641) (lf 88521357631641)) (node (lf 113813212455107) (lf 7010555462912068419604) (lf 113813212455107) (lf 113813212455107)) (lf 3482023) (lf 7822338305145354944536))) (node (node (node (lf 79791760605869320014209030) (lf 8412670146501176623132) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 1026937271326900308) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 972867690203217952) (lf 117112149942421) (lf 117112149942421)) (lf 3359063)) (node (node (lf 7674638256168252833928) (lf 92367030583336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 972867688592605192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1004422578034032798) (lf 8191291208715307974694) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 918820090991050759)) (node (node (lf 120407194837147) (lf 7822338320538517733428) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 8781370831999322030092) (lf 1597507) (lf 1597507)) (node (lf 130857656139978) (lf 127558248759390) (lf 130857656139978) (lf 130857656139978)) (lf 7822122132363240767512)) (node (node (lf 88253503491431971867082756) (lf 981886979388538938) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 127557845549076) (lf 44535388921869) (lf 44535388921869)) (lf 3162391) (lf 981868289704280088))) (node (node (node (lf 112711552868493) (lf 774711501327269928) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634421388) (lf 1053967665184194660) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804250415303) (lf 7674728328156437577760) (lf 135804250415303) (lf 135804250415303)) (lf 3539301)) (node (node (lf 99516071190675) (lf 837764095133827116) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252682399922) (lf 7674701293364533772296) (lf 135252682399922) (lf 135252682399922)) (node (lf 1859779) (lf 999917875941326890) (lf 1859779) (lf 1859779)) (lf 94567060668460)) (node (node (lf 18143888187405) (lf 963869284357554228) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 8781541968785162420236) (lf 55531042054213) (lf 55531042054213)) (lf 24696717360) (lf 7527046284777389129752)) (node (node (lf 10846928735012479320070) (lf 112156629106760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 936838887815544854) (lf 6376005711) (lf 6376005711)) (lf 3211559) (lf 6641602571436743295004)))) (node (node (node (node (lf 548899) (lf 7896026204447548293148) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 954875277631717452) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412361) (lf 909834881834975254) (lf 53331750412361) (lf 53331750412361)) (lf 3227961)) (node (node (lf 1302663) (lf 819747499211669544) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 891787497707847688) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 7674611236765148987428) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 1026915279752134700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 5682263784414951669772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040927431) (lf 972886383914434622) (lf 16040927431) (lf 16040927431)) (lf 116557292929096)) (node (node (lf 10805829787) (lf 100062001168438) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 972865490374623252) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871) (lf 8412535036313332006936))) (node (node (node (lf 319495) (lf 1026906483658915868) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 963886874932985940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 127558247759894) (lf 14698586323) (lf 14698586323)) (lf 3211591)) (node (node (lf 5436088337) (lf 954855486422417448) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 6125039683181291503624) (lf 3691421747) (lf 3691421747)) (node (lf 12839366270349736509468) (lf 972874287675736102) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 756688309341978648)) (node (node (lf 118757994471572) (lf 7822257255745224917044) (lf 118757994471572) (lf 118757994471572)) (node (lf 12819325111) (lf 882782497342144524) (lf 12819325111) (lf 12819325111)) (node (lf 1108016365787725990) (lf 1071975471724216388) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 1053962168632688730)) (node (node (lf 10805813401) (lf 963870382258569270) (lf 10805813401) (lf 10805813401)) (node (lf 129206375243971) (lf 972874286467776532) (lf 129206375243971) (lf 129206375243971)) (lf 3260681) (lf 918817894920978456))) (node (node (node (lf 92368641532038) (lf 981870487116922908) (lf 92368641532038) (lf 92368641532038)) (node (lf 1351106279510458404) (lf 981902374564741206) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972894631594852500) (lf 6494019613846566944800) (lf 972894631594852500) (lf 972894631594852500)) (lf 3490139)) (node (node (lf 10403094675) (lf 7822230229749414133804) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 7305658325498614562824) (lf 99517749035156) (lf 99517749035156)) (node (lf 1004422578034032798) (lf 1071984265803972646) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 85770967449628)) (node (node (lf 120409073901723) (lf 8633995059783214399540) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 7231889365801174908940) (lf 13624713411) (lf 13624713411)) (lf 1071985919098699946) (lf 6346436649659320827928)) (node (node (lf 125906229469349) (lf 8043735281518988918842) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 882793492458504214) (lf 114912724082885) (lf 114912724082885)) (lf 3293463) (lf 8634103130781108699160))) (node (node (node (lf 112161729937549) (lf 810740296735686696) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228259887) (lf 6493884492663606050824) (lf 4228259887) (lf 4228259887)) (node (lf 1108004270019068102) (lf 7674737335355692335136) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3457387)) (node (node (lf 117110136283283) (lf 1053936877918814252) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421721) (lf 7453367386077380771848) (lf 3691421721) (lf 3691421721)) (node (lf 195719848542276) (lf 7305793455477668479024) (lf 195719848542276) (lf 195719848542276)) (lf 954862086109429812)) (node (node (lf 88521223348365) (lf 981883682867068980) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 8781587004781436207116) (lf 125907840311491) (lf 125907840311491)) (lf 2023651) (lf 8633850929201975492632)) (node (node (lf 12282355879) (lf 116554675683400) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 999890383049900054) (lf 7449731147) (lf 7449731147)) (lf 3326247) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597587) (lf 8633895967397272535068) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 8043744298613848326220) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223437) (lf 118760543928342) (lf 6510223437) (lf 6510223437)) (lf 3391803)) (node (node (lf 1695903) (lf 981877083783888936) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 127552475807752) (lf 3288703017) (lf 3288703017)) (node (lf 122060489179290) (lf 1044931881579446308) (lf 122060489179290) (lf 122060489179290)) (lf 3187075)) (node (node (lf 18143619768329) (lf 6863008549512073887796) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 6272559594774731063308) (lf 105015911211163) (lf 105015911211163)) (node (lf 15637995687) (lf 8191291221909447508030) (lf 15637995687) (lf 15637995687)) (lf 128651921014856)) (node (node (lf 14966579355) (lf 7822338321638029361206) (lf 14966579355) (lf 14966579355)) (node (lf 1477224663142154308) (lf 972867689397911572) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 210014640652350) (lf 837753101628162072))) (node (node (node (lf 1630343) (lf 8043699236229295472668) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 981901273442500692) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134467) (lf 972874286870429722) (lf 14430134467) (lf 14430134467)) (lf 3342663)) (node (node (lf 11879456909) (lf 8412679160297501147176) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 7674566185375712411656) (lf 12550840499) (lf 12550840499)) (node (lf 6510338127) (lf 1044939578295173158) (lf 6510338127) (lf 6510338127)) (lf 963853892201398296)) (node (node (lf 1269787) (lf 918833285130944564) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 118756651221004) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 127557845958726) (lf 1925227) (lf 1925227)) (lf 9060679776)) (node (node (lf 2617548835) (lf 8634058111277509328950) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 8191237155624174780436) (lf 129207314800843) (lf 129207314800843)) (lf 3195149) (lf 8634031073187070640152))) (node (node (node (lf 352267) (lf 1026906483659112476) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1053962166686449754) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 7305703374689027883040) (lf 52232641470535) (lf 52232641470535)) (lf 3408225)) (node (node (lf 14161240211) (lf 810742498980167724) (lf 14161240211) (lf 14161240211)) (node (lf 4228309031) (lf 6494019600652427411464) (lf 4228309031) (lf 4228309031)) (node (lf 6510223393) (lf 972874287944171562) (lf 6510223393) (lf 6510223393)) (lf 810740300963545128)) (node (node (lf 981886983952629915) (lf 954862083492184116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14161600707) (lf 7010555458514021908492) (lf 14161600707) (lf 14161600707)) (lf 909359) (lf 7822176175558769311768)) (node (node (lf 125356406538405) (lf 963872582892437562) (lf 125356406538405) (lf 125356406538405)) (node (lf 114362968260804) (lf 999887084514967574) (lf 114362968260804) (lf 114362968260804)) (lf 3293467) (lf 6641584557038233780252))) (node (node (node (lf 385041) (lf 8043591156435308150824) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 972854494452875272) (lf 7449468971) (lf 7449468971)) (node (lf 14564376788) (lf 8781541979780278698016) (lf 14564376788) (lf 14564376788)) (lf 3408241)) (node (node (lf 117110136348821) (lf 7896161321232462676012) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623129) (lf 972886380290555912) (lf 8120623129) (lf 8120623129)) (node (lf 128108474425509) (lf 972886382974910512) (lf 128108474425509) (lf 128108474425509)) (lf 1053941277911760948)) (node (node (lf 87971467526284) (lf 8634103146174271488052) (lf 87971467526284) (lf 87971467526284)) (node (lf 125358017388738) (lf 1044957168736649228) (lf 125358017388738) (lf 125358017388738)) (lf 1859763) (lf 7527082313574408159256)) (node (node (lf 2751782949) (lf 981902372551442504) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 1071950177184858134) (lf 14027448523) (lf 14027448523)) (lf 3440941) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 286725) (lf 810733701276532764) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 119854821228616) (lf 3288670245) (lf 3288670245)) (node (lf 14966972619) (lf 118759067353110) (lf 14966972619) (lf 14966972619)) (lf 3244337)) (node (node (lf 647199) (lf 7527091329569755938856) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1044916486537379848) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 999917875270238240) (lf 1794139) (lf 1794139)) (lf 3391859)) (node (node (lf 954862087519273109) (lf 954857687056285740) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1405152774043533336) (lf 8191291192222633558024) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1044961022799544484) (lf 8781587024572645507120) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 100064618610742)) (node (node (lf 6375612447) (lf 837769592691966006) (lf 6375612447) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 118757188091924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8121147479) (lf 8633886957998994522136))) (node (node (node (lf 4630585349) (lf 8043618171436002656284) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 981896877006602316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027440272) (lf 118761215098902) (lf 14027440272) (lf 14027440272)) (lf 3244351)) (node (node (lf 2214731789) (lf 7822338313941447966760) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 6272586614173472079880) (lf 11879702697) (lf 11879702697)) (node (lf 745501) (lf 1044943976207532068) (lf 745501) (lf 745501)) (lf 3408255)) (node (node (lf 2214797321) (lf 8043600170231632674868) (lf 2214797321) (lf 2214797321)) (node (lf 102816283967642) (lf 7453151215494289850380) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577847463) (lf 972886384317087812) (lf 16577847463) (lf 16577847463)) (lf 981901273039798283)) (node (node (lf 10625756950164884652056) (lf 918834387595395126) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99739700883462732043010058) (lf 7305676346494193844244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3252619) (lf 1026904284635660312))) (node (node (node (lf 79790579942186610048679940) (lf 7896161312436369653788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344107691) (lf 1053958868151566420) (lf 128655344107691) (lf 128655344107691)) (node (lf 5704818709) (lf 999917874867585050) (lf 5704818709) (lf 5704818709)) (lf 3342667)) (node (node (lf 11879587985) (lf 981877085797302312) (lf 11879587985) (lf 11879587985)) (node (lf 837769598330101906) (lf 6493992579054663139336) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 122610245099727) (lf 972886382303821862) (lf 122610245099727) (lf 122610245099727)) (lf 756690508365234204)) (node (node (lf 85232590957989897410068490) (lf 1026919677798449204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564833) (lf 6493974566855176880140) (lf 1564833) (lf 1564833)) (node (lf 1630361895557480490) (lf 999917878491463760) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 6862891440528599253016)) (node (node (lf 55528357437477) (lf 1026920778652483638) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398212802) (lf 1044949472692011028) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3260687) (lf 981868288093667352))) (node (node (node (lf 81000834017446539126980612) (lf 6715389554328785485864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1053967664244621408) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311441748167) (lf 7674701306558673305632) (lf 119311441748167) (lf 119311441748167)) (lf 3391845)) (node (node (lf 46732801155093) (lf 8633895976193365557292) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 1044931879700398088) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772459235) (lf 972891880130478122) (lf 15772459235) (lf 15772459235)) (lf 92368037412904)) (node (node (lf 18143888236557) (lf 963869282746941492) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 7674728317161321299980) (lf 1613893) (lf 1613893)) (lf 24696963152) (lf 756688308335345688)) (node (node (lf 10846892702916925472774) (lf 1026922977675739194) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 855774093314916374) (lf 1695823) (lf 1695823)) (lf 3277089) (lf 756690505747988508)))) (node (node (node (node (lf 548875) (lf 819740898920677404) (lf 548875) (lf 548875)) (node (lf 97318121824421) (lf 125352379449416) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 118760006991894) (lf 16040845519) (lf 16040845519)) (lf 3473717)) (node (node (lf 1302673) (lf 819747497601056808) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 765686706262425608) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 7010510435711887654948) (lf 52232909840411) (lf 52232909840411)) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 981879283209945132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 127557845450760) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638225095) (lf 7305793463174249873470) (lf 15638225095) (lf 15638225095)) (lf 102263641866298)) (node (node (lf 4228112407) (lf 954863182198407222) (lf 4228112407) (lf 4228112407)) (node (lf 14430036163) (lf 7231844334202947633172) (lf 14430036163) (lf 14430036163)) (lf 7986667575) (lf 7527091320773662916632))) (node (node (node (lf 1105927) (lf 954848888547246108) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 1026932873280389196) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 122060286967830) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 3288473609) (lf 918826691014000680) (lf 3288473609) (lf 3288473609)) (node (lf 11879653521) (lf 1044919785072312328) (lf 11879653521) (lf 11879653521)) (node (lf 696397) (lf 127557845680164) (lf 696397) (lf 696397)) (lf 3539327)) (node (node (lf 119307817394313) (lf 819754096281436212) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341807) (lf 1044916486805815308) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365787955366) (lf 1044949475913236548) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 117656804655190)) (node (node (lf 10805829789) (lf 8634031089679745056822) (lf 10805829789) (lf 10805829789)) (node (lf 120410416455883) (lf 7231916391796985692180) (lf 120410416455883) (lf 120410416455883)) (lf 3514795) (lf 8043699234030272217112))) (node (node (node (lf 92919001391241) (lf 8634031075386093895708) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 1053958869091172436) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1044925284241145888) (lf 119311307415701) (lf 119311307415701)) (lf 3424599)) (node (node (lf 1204243) (lf 1026913082071089192) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1044925282630533128) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610177982622) (lf 1044949473899970598) (lf 122610177982622) (lf 122610177982622)) (lf 918820090991050763)) (node (node (lf 102814874558611) (lf 8043699249423435006004) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 7674584201973245181964) (lf 4765294659) (lf 4765294659)) (node (lf 130857656139946) (lf 1071978771601277022) (lf 130857656139946) (lf 130857656139946)) (lf 702645111196188696)) (node (node (lf 88255274378863047984037892) (lf 102261024423994) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 1044957169273520148) (lf 42336231399437) (lf 42336231399437)) (lf 3211543) (lf 1026904284635856920))) (node (node (node (lf 112711552966797) (lf 8633850937998068514856) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 972885282389524512) (lf 122609976631495) (lf 122609976631495)) (lf 3359083)) (node (node (lf 117108257235091) (lf 954857684640268332) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252212596902) (lf 972881982243979272) (lf 135252212596902) (lf 135252212596902)) (node (lf 15772442819) (lf 127557845729322) (lf 15772442819) (lf 15772442819)) (lf 819754097288069172)) (node (node (lf 88521223397525) (lf 981883681256456244) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 7674755338759085572108) (lf 55531042086981) (lf 55531042086981)) (lf 974947) (lf 7822194189957278826520)) (node (node (lf 100617059377319) (lf 1026932871938015304) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449747535) (lf 891803990382395414) (lf 7449747535) (lf 7449747535)) (lf 3227943) (lf 6715389547731715719196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043600157037493141532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 8412670172889455689804) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465225) (lf 936856480001851414) (lf 5436465225) (lf 5436465225)) (lf 3277113)) (node (node (lf 1433735) (lf 837761896110571560) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 909801896485765128) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 972870989006585892) (lf 120410684874907) (lf 120410684874907)) (lf 3473785)) (node (node (lf 1253401) (lf 1053936877919010860) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 5903624713299868942348) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16040927399) (lf 1044943977952362558) (lf 16040927399) (lf 16040927399)) (lf 119855827861576)) (node (node (lf 12819112095) (lf 1026920777310076982) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 1044923084412551188) (lf 40136939708425) (lf 40136939708425)) (lf 25233924214) (lf 8633895965198249279512))) (node (node (node (lf 581639) (lf 1053928081825792028) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8412679184486756958292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 972865490777276442) (lf 14295916739) (lf 14295916739)) (lf 3227975)) (node (node (lf 5436219409) (lf 8412670153098246389800) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 7010483398720960593928) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1044931881713664038) (lf 1826911) (lf 1826911)) (lf 810731504870522904)) (node (node (lf 118757524668552) (lf 837768493180338228) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819325103) (lf 891789696731103244) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365385072806) (lf 972891882009526342) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 119855828107354)) (node (node (lf 10805813393) (lf 963870383869182006) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 8781442893991406600212) (lf 129207314784459) (lf 129207314784459)) (lf 3293449) (lf 8043735262827291246616))) (node (node (node (lf 92369178402950) (lf 8412697168098940895260) (lf 92369178402950) (lf 92369178402950)) (node (lf 1351106279510458380) (lf 1026938369496318038) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 117112082825364) (lf 8781415878990712094752) (lf 117112082825364) (lf 117112082825364)) (lf 3178845)) (node (node (lf 12013707411) (lf 8043591158634331406380) (lf 12013707411) (lf 12013707411)) (node (lf 12148048020) (lf 7674593206973476683784) (lf 12148048020) (lf 12148048020)) (node (lf 6510338129) (lf 7231916403891613597738) (lf 6510338129) (lf 6510338129)) (lf 85768349646859)) (node (node (lf 120409073868947) (lf 918833288083767348) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 7674611223571009454092) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 6641584554839210524696)) (node (node (lf 125906229502117) (lf 954865382027067450) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 891800691847462934) (lf 114912724082829) (lf 114912724082829)) (lf 3326231) (lf 1026904285978066968))) (node (node (node (lf 918828892453732493) (lf 7527082322370501181480) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449485359) (lf 7231754255613330292744) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621101254) (lf 972886381901168672) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3539307)) (node (node (lf 99516339658901) (lf 94566053642284) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623157) (lf 7674728314962298044424) (lf 8120623157) (lf 8120623157)) (node (lf 195719848542244) (lf 7674728336952530599984) (lf 195719848542244) (lf 195719848542244)) (lf 963869285364187188)) (node (node (lf 87971467575444) (lf 1026919677798645812) (lf 87971467575444) (lf 87971467575444)) (node (lf 125908377182403) (lf 999917873928060940) (lf 125908377182403) (lf 125908377182403)) (lf 2023635) (lf 774702706844860440)) (node (node (lf 819750800968704134) (lf 1026937269984591944) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6375989319) (lf 127554489204758) (lf 6375989319) (lf 6375989319)) (lf 3162411) (lf 774704904257503260)))) (node (node (node (node (lf 13020315782) (lf 819740902141902876) (lf 13020315782) (lf 13020315782)) (node (lf 128104447385737) (lf 963882476886474828) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 999907975236206614) (lf 6510223433) (lf 6510223433)) (lf 3440955)) (node (node (lf 1695919) (lf 92365419773992) (lf 1695919) (lf 1695919)) (node (lf 3288702993) (lf 1071931485487022088) (lf 3288702993) (lf 3288702993)) (node (lf 120410617757850) (lf 1044939578160955428) (lf 120410617757850) (lf 120410617757850)) (lf 3219847)) (node (node (lf 2214797335) (lf 819754093060210740) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 6493920523659648335884) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040878279) (lf 1044949475510583358) (lf 16040878279) (lf 16040878279)) (lf 9060679752)) (node (node (lf 14966841503) (lf 7896125297933001785398) (lf 14966841503) (lf 14966841503)) (node (lf 1477220814650114056) (lf 1044925283435839508) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 210014640521278) (lf 918817891968155672))) (node (node (node (lf 1122313) (lf 918820092333621276) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 8412697198885266473044) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134419) (lf 972881983451938842) (lf 14430134419) (lf 14430134419)) (lf 3457353)) (node (node (lf 14026940557) (lf 963862687287787560) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 972865489569316872) (lf 12148170899) (lf 12148170899)) (node (lf 6376087639) (lf 7305793449980110340134) (lf 6376087639) (lf 6376087639)) (lf 981868290710913048)) (node (node (lf 50031738724379) (lf 954862082686779444) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 1071933684510277644) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030076604459) (lf 1071975471858434118) (lf 61030076604459) (lf 61030076604459)) (lf 128651921129578)) (node (node (lf 2885984291) (lf 981884782378696758) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 8781532965983954173972) (lf 129207314768067) (lf 129207314768067)) (lf 3260685) (lf 954846691940007960))) (node (node (node (lf 614411) (lf 1053928081825988636) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 119854821277786) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 972874287273082912) (lf 47834326425623) (lf 47834326425623)) (lf 3473761)) (node (node (lf 945853788618653843) (lf 819749695013699628) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4228309015) (lf 7674611221371986198536) (lf 4228309015) (lf 4228309015)) (node (lf 1585320401457250336) (lf 7305793452179133595690) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 819747500218302504)) (node (node (lf 981886983818403986) (lf 8412670159695316156468) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235342531) (lf 7231916387398939181068) (lf 15235342531) (lf 15235342531)) (lf 16040943823) (lf 8043537104443686584344)) (node (node (lf 125356406571173) (lf 981886979791339578) (lf 125356406571173) (lf 125356406571173)) (node (lf 936861435992506508) (lf 127554086502422) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326235) (lf 6715371533333206204444))) (node (node (node (lf 647185) (lf 810740298346299432) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 666607513118081032) (lf 4228243495) (lf 4228243495)) (node (lf 119311374647448) (lf 972891879459389472) (lf 119311374647448) (lf 119311374647448)) (lf 3441009)) (node (node (lf 810733705035423890) (lf 8043735273822407524396) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3557105689) (lf 1044943974328483848) (lf 3557105689) (lf 3557105689)) (node (lf 125909316706469) (lf 8781541988576371720240) (lf 125909316706469) (lf 125909316706469)) (lf 98965107179572)) (node (node (lf 1302559) (lf 1026919679140855860) (lf 1302559) (lf 1302559)) (node (lf 125358554259650) (lf 720657306387398676) (lf 125358554259650) (lf 125358554259650)) (lf 1728691) (lf 7822230218754297856024)) (node (node (lf 22542605918217) (lf 117654187327560) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 855780690384781334) (lf 14027448519) (lf 14027448519)) (lf 3457325) (lf 810733699665920028))))) (node (node (node (node (node (lf 548869) (lf 8412526031313100505116) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 125351037239368) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1071953475719790614) (lf 16040714443) (lf 16040714443)) (lf 3375413)) (node (node (lf 647215) (lf 7822239234749645635624) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 720650709317632008) (lf 12819243183) (lf 12819243183)) (node (lf 6376087627) (lf 127557845647392) (lf 6376087627) (lf 6376087627)) (lf 3424627)) (node (node (lf 47830836387863) (lf 8043744281021662281772) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405189058061565992) (lf 1044949471886704648) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 125909249589412) (lf 999917876343980080) (lf 125909249589412) (lf 125909249589412)) (lf 100062001020939)) (node (node (lf 2080595991) (lf 8633913996089433210934) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512367419398) (lf 127553281114132) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8121147447) (lf 810731503863889944))) (node (node (node (lf 1409392645) (lf 837755299040804892) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957384) (lf 1026932871938179148) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027423888) (lf 999913472794427414) (lf 14027423888) (lf 14027423888)) (lf 3277119)) (node (node (lf 3288473613) (lf 8043699242826365239336) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 7010456377123196321800) (lf 11879686313) (lf 11879686313)) (node (lf 794709) (lf 972891879727824932) (lf 794709) (lf 794709)) (lf 3441023)) (node (node (lf 88520954912905) (lf 819754094670823476) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 7674512144379207122956) (lf 1564735) (lf 1564735)) (node (lf 16040648871) (lf 1044943978355015748) (lf 16040648871) (lf 16040648871)) (lf 116557293027412)) (node (node (lf 10625756950164884619280) (lf 8043735279319965663286) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291233317385855918090) (lf 972870987932844052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3318163) (lf 1053925882802536472))) (node (node (node (lf 79791760533807327459983364) (lf 8043735265026314502172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128655344124075) (lf 116556286394452) (lf 128655344124075) (lf 128655344124075)) (node (lf 1531270608053633044) (lf 127557845598234) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391829)) (node (node (lf 14027071633) (lf 1026913080728879144) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 7010501413119470108680) (lf 1482805) (lf 1482805)) (node (lf 122610245099679) (lf 972888581327110182) (lf 122610245099679) (lf 122610245099679)) (lf 810733703893778460)) (node (node (lf 87421711769747) (lf 1053941275965325364) (lf 87421711769747) (lf 87421711769747)) (node (lf 1450145) (lf 7674566187574735667212) (lf 1450145) (lf 1450145)) (node (lf 131407411765419) (lf 127557846040656) (lf 131407411765419) (lf 131407411765419)) (lf 702645109585575960)) (node (node (lf 55528894308389) (lf 1053942376416755766) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 8781587009179482718228) (lf 1679437) (lf 1679437)) (lf 3293455) (lf 8412697165899917639704))) (node (node (node (lf 95118293082253) (lf 7822194198753371848744) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470540) (lf 125352379449440) (lf 96768634470540) (lf 96768634470540)) (node (lf 122610110881991) (lf 1044939577892519968) (lf 122610110881991) (lf 122610110881991)) (lf 3424613)) (node (node (lf 46732801187861) (lf 819749698234925100) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465887019174) (lf 7231979435594699227144) (lf 104465887019174) (lf 104465887019174)) (node (lf 15369789635) (lf 8191291210914331230250) (lf 15369789635) (lf 15369789635)) (lf 954857684640038919)) (node (node (lf 15944730714125) (lf 8412679166894570913844) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 8781532961585907662860) (lf 46734412161093) (lf 46734412161093)) (lf 24696963120) (lf 6641602569237720039448)) (node (node (lf 10846928731713944436742) (lf 954875276826345544) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436465227) (lf 891802890870751254) (lf 5436465227) (lf 5436465227)) (lf 3195173) (lf 8412471988117571960860)))) (node (node (node (node (lf 286739) (lf 7527091322972686172188) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 7896161338824648720460) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 127556100014102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3522869)) (node (node (lf 1433745) (lf 8412535045109425029160) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 855758700152012808) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287405265141786) (lf 972868789983297572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408249)) (node (node (lf 84023517546404981246148614) (lf 8634058105779951190060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 1071975467697684488) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15638225063) (lf 7674728344649111994430) (lf 15638225063) (lf 15638225063)) (lf 102263642062906)) (node (node (lf 6375596055) (lf 963870381587365942) (lf 6375596055) (lf 6375596055)) (node (lf 14430101703) (lf 7305631310497920057364) (lf 14430101703) (lf 14430101703)) (lf 2023639) (lf 8043600154838469885976))) (node (node (node (lf 73735) (lf 981870486714122268) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1053954471044661324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 15571025942) (lf 5839151171) (lf 5839151171)) (lf 3178821)) (node (node (lf 5435957257) (lf 7896161319033439420456) (lf 5435957257) (lf 5435957257)) (node (lf 797232803100295312) (lf 8781343808202534502408) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 696349) (lf 1044957170347261988) (lf 696349) (lf 696349)) (lf 9060483083)) (node (node (lf 87971199090824) (lf 837768491569725492) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228341791) (lf 8781316788803793485836) (lf 4228341791) (lf 4228341791)) (node (lf 1071984269831225510) (lf 999917877686157380) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 117656804851798)) (node (node (lf 10805829785) (lf 954863184614424630) (lf 10805829785) (lf 10805829785)) (node (lf 129206509478091) (lf 7305703368091958116372) (lf 129206509478091) (lf 129206509478091)) (lf 3178761) (lf 918817893310365720))) (node (node (node (lf 756688309946753158) (lf 954848890963263516) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 24741897609229) (lf 981902372954128470) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551708356) (lf 972868789714862112) (lf 118761551708356) (lf 118761551708356)) (lf 3490135)) (node (node (lf 1543675923) (lf 1053934679835361320) (lf 1543675923) (lf 1543675923)) (node (lf 12148162724) (lf 7010510420318724866056) (lf 12148162724) (lf 12148162724)) (node (lf 122610177917086) (lf 999917875672891430) (lf 122610177917086) (lf 122610177917086)) (lf 954848891969896476)) (node (node (lf 120407060603027) (lf 918833286473154612) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 972867688861040652) (lf 5033746499) (lf 5033746499)) (node (lf 130857655943338) (lf 130857454731374) (lf 130857655943338) (lf 130857655943338)) (lf 8412417942723020161048)) (node (node (lf 99517413531813) (lf 102262635036730) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 891797393312530454) (lf 44535388872717) (lf 44535388872717)) (lf 3227927) (lf 1053925882802733080))) (node (node (node (lf 94568470151309) (lf 774711502937882664) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288719403) (lf 6051162634893771505672) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962176198) (lf 8191237162221244547104) (lf 999917878962176198) (lf 999917878962176198)) (lf 3391851)) (node (node (lf 99516339626131) (lf 981879282807144492) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252682399910) (lf 1044939576281907208) (lf 135252682399910) (lf 135252682399910)) (node (lf 1876069) (lf 1071975469979385898) (lf 1876069) (lf 1876069)) (lf 837768495797583924)) (node (node (lf 88521223397517) (lf 8412697181293080428596) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 972891878117212172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 811059) (lf 8043555118842196099096)) (node (node (lf 11745435815) (lf 112158239719496) (lf 11745435815) (lf 11745435815)) (node (lf 5302214727) (lf 936839987327189014) (lf 5302214727) (lf 5302214727)) (lf 3260711) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204359) (lf 819740900531290140) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 8634031101774372962380) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 127556502716438) (lf 6510223439) (lf 6510223439)) (lf 3309881)) (node (node (lf 1695879) (lf 8633913988392851816488) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 936823494652641288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060489244874) (lf 7674638258362913259556) (lf 122060489244874) (lf 122060489244874)) (lf 3506553)) (node (node (lf 18143619768341) (lf 94566053838892) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 6051198665889813790732) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577798343) (lf 8781541996272953114686) (lf 16577798343) (lf 16577798343)) (lf 9060483144)) (node (node (lf 14966595743) (lf 1053942375476953142) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 8781370836397368541204) (lf 44535120453641) (lf 44535120453641)) (lf 7449862207) (lf 819738703118647320))) (node (node (node (lf 1122439) (lf 85769960620060) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 8634040113371674230868) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 972868789312208922) (lf 14295916691) (lf 14295916691)) (lf 3260743)) (node (node (lf 9731940489) (lf 8634031081983163662376) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 7231844327605877866504) (lf 3959873587) (lf 3959873587)) (node (lf 6510338139) (lf 7674701309857208188966) (lf 6510338139) (lf 6510338139)) (lf 819738704125280280)) (node (node (lf 118757994471560) (lf 8633913994989921583156) (lf 118757994471560) (lf 118757994471560)) (node (lf 12819325087) (lf 909804095509020684) (lf 12819325087) (lf 12819325087)) (node (lf 15638241449) (lf 1044949476047454278) (lf 15638241449) (lf 15638241449)) (lf 125353386082400)) (node (node (lf 10805780625) (lf 981884780768084022) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439491) (lf 1044939577087213588) (lf 120410416439491) (lf 120410416439491)) (lf 3326217) (lf 954846690329395224))) (node (node (node (lf 106507) (lf 8634058096983858167836) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 117655798022230) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551593620) (lf 7010555469509138186272) (lf 118761551593620) (lf 118761551593620)) (lf 3318163)) (node (node (lf 14161191059) (lf 810742497369554988) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 972868788104249352) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 7305703380186586021930) (lf 6510338081) (lf 6510338081)) (lf 1026906486007955484)) (node (node (lf 837756402579759250) (lf 7896161325630509187124) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235326147) (lf 972870987395973132) (lf 15235326147) (lf 15235326147)) (lf 909419) (lf 6715371531134182948888)) (node (node (lf 98967590600869) (lf 8412670162993851039802) (lf 98967590600869) (lf 98967590600869)) (node (lf 112713566560397) (lf 936836688792256534) (lf 112713566560397) (lf 112713566560397)) (lf 3195163) (lf 1053925883742339096))) (node (node (node (lf 112161730035853) (lf 7822230227550390878248) (lf 112161730035853) (lf 112161730035853)) (node (lf 3154468903) (lf 7453115184498247565320) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951430) (lf 8191246169420499304480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 117108525703317) (lf 918828888426643500) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691323417) (lf 972885280778911752) (lf 3691323417) (lf 3691323417)) (node (lf 1603336999258325028) (lf 972885283463266352) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 981883683873701940)) (node (node (lf 87971467575436) (lf 1053941275965521972) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377247941) (lf 127557845483532) (lf 125908377247941) (lf 125908377247941)) (lf 2023603) (lf 6715425574329711493144)) (node (node (lf 1384489) (lf 1053958868151468104) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 792726996127137814) (lf 7449731143) (lf 7449731143)) (lf 3195179) (lf 8633850931400998748188)))) (node (node (node (node (lf 872488965) (lf 837755297430192156) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 981896875395989580) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027440332) (lf 127556636950550) (lf 14027440332) (lf 14027440332)) (lf 3473723)) (node (node (lf 927837191354318982) (lf 1026913080728682536) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288670225) (lf 5903651732698609958920) (lf 3288670225) (lf 3288670225)) (node (lf 794715) (lf 7305793448880598712356) (lf 794715) (lf 794715)) (lf 3416479)) (node (node (lf 1677910025) (lf 7527091336166825705524) (lf 1677910025) (lf 1677910025)) (node (lf 104466155454634) (lf 7010429357724455305228) (lf 104466155454634) (lf 104466155454634)) (node (lf 16040878247) (lf 8781587032269226901566) (lf 16040878247) (lf 16040878247)) (lf 112156629106695)) (node (node (lf 999903581619609754) (lf 8043699250522946633782) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1477224663142154248) (lf 972868788909555732) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 210014103650366) (lf 954846689523990552))) (node (node (node (lf 40133852274697) (lf 8412634117704157593628) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266259734699) (lf 8634058127770183745620) (lf 102266259734699) (lf 102266259734699)) (node (lf 14698569923) (lf 8781559990880253329434) (lf 14698569923) (lf 14698569923)) (lf 3490121)) (node (node (lf 10805715081) (lf 981877084186689576) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 1044923083607244808) (lf 12550856883) (lf 12550856883)) (node (lf 6376054863) (lf 7674728331454972461094) (lf 6376054863) (lf 6376054863)) (lf 83571944194072)) (node (node (lf 50031738740763) (lf 963869282075738164) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 6272586616372495335436) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1630363545429098570) (lf 999917878088810570) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 6198808653873847435288)) (node (node (lf 2886000675) (lf 1026920777310273590) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300482) (lf 7674737328758622568468) (lf 981897982156300482) (lf 981897982156300482)) (lf 3162383) (lf 8043744270026546003992))) (node (node (node (lf 1155085) (lf 85769960816668) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8634103167064992415834) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 8781442900588476366880) (lf 52232641372183) (lf 52232641372183)) (lf 3490145)) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 972870987127537672) (lf 3691307031) (lf 3691307031)) (node (lf 1859683) (lf 7674728333653995716650) (lf 1859683) (lf 1859683)) (lf 92368037019688)) (node (node (lf 981886983952621714) (lf 8634031088580233429044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161633475) (lf 7305703363693911605260) (lf 14161633475) (lf 14161633475)) (lf 16040943791) (lf 756688306724732952)) (node (node (lf 1026919682631073957) (lf 981886981401952314) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114362968260748) (lf 1071944679626637334) (lf 114362968260748) (lf 114362968260748)) (lf 3178785) (lf 7527028272577902870556))) (node (node (node (lf 385035) (lf 8412526037910170271784) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (node (lf 119311374647448) (lf 8191291205416773091360) (lf 119311374647448) (lf 119311374647448)) (lf 3457393)) (node (node (lf 954848893111279762) (lf 954857685445673004) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120606761) (lf 7674755336560062316552) (lf 8120606761) (lf 8120606761)) (node (lf 128108474179749) (lf 972888581998198832) (lf 128108474179749) (lf 128108474179749)) (lf 100064618414134)) (node (node (lf 2214846491) (lf 1053941276905127988) (lf 2214846491) (lf 2214846491)) (node (lf 125358554316997) (lf 792714901499068436) (lf 125358554316997) (lf 125358554316997)) (lf 135255098540210) (lf 8043591147639215128600)) (node (node (lf 3288670247) (lf 117655797940296) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 882802288551657494) (lf 14966989007) (lf 14966989007)) (lf 3522861) (lf 7527082315773431414812))))))
set_option maxRecDepth 524288 in
private def p31197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3992316c69b0c81188631686208c1f18b430745ff8c5a17fa32fc6610cbd194e33086528c931984324463f8cc218fa32cc6810ce518f6340863c8caf1a0433445a38d46168a32ac6a30cd918ae31586588c2f195c30b46158cee18522f2c6770bc9179e34e85e68ae31a242b845a38d0615c2259c655096500562d180149caf02ac0178e569d3b0c340c482790661377e0198dde9bff03440188dfe9d3702dc0274d658076359274cc0c71af107d601c81f4872300ec1c84d8586b2361274bc0c31ae93a5605b8dfc9caf395c0224e9389da00722fec6810bf938be0568e2e9d2313942a84e1981620a822fac5f5046117de70c85f69c9f062472a8e4f034539560c4803305c23952730c2011cc1189670986249d1f133c2688e8d88721272314c6570c5139860568e608be30b7c2f849078972241a322c62b0c89045e067811702153a2e0cd8e829c0f033c7034053806e014a744c40d1ce9171605f8dfc811317140444e8781923a161fe809e9d0703242e7c3ff013d170e22f8a1a8b5316a403245bf805e022401785bf0b861a6c34585af0b9e011408581f705ae07d2740c05b1c6539fe31885ae8b4f00bc02e85a71cd539f672781a69ccf0d3c7334e0b9c1602226efc2771bbd39ee0648e769cf318cc321c69d0c8539de141809e9c230224708810c8c6b02242df85c30d361a2c2d78635008e001c1c14e7580720a1404f4e71831201647384e7385c217c2738c0d11cdf0b847194e6b87ce00bc1a78e6a9cdb00bc735c397070917262e480889cd300bc08d810c9ccf14f41d44e5182363942732c5bf0111398e6f081e49cc3047c2f846858d3e1a142b84e5f805e07f401180449cbb16c43024df1823602ac10082710be300bc70d86570be2078c00780051be1386e01785b50ba6386a705ce0b03d1189e33b86269be702246f981a69cb7384c2ec463b8c5618ea2d4c5a90111396612f81d68b8317040444e579c6e068a72ac0d10215392601c8e48845f016c1174e538d4a186e34f861a9ca300bc05581810346042c727ce130bc5393601b80c100a5392e05d826100dd16b62d686489c930a140fa4d9784c205ea348c6930d21171e2e380888c9f193c33086aa8c8f1a7c32345f58bea365c1504e4783e20ba2722c58909721672721c199067d014601b80509c830adc19583109c1302e470446a18d461a846e44e3f8802027a71ec40d099d38ee05b806e9c7306fc0f545ed8d1617b271bc5e30b631a2c2d84e2f806608047174e358236068a719c0310112384408946198d461862718c09b067d38be01080448b771a742dd4e2d9aae198a6f5c5711bd6198a711c05b006606fc71182310bd6383e34e85f69c17383c2f645e98066388a2d4c5bf0d3616e22d3c63b011216a42e445a18bd217c42d085a70b5e18e47054e2b8b860222705ce0b009138a604483850b86389e34586349c4b17c432b86389c4706fc0f24051822a0142710c34f08be0e2270fc11f1c0538760688e0c8b4b00c4056820b023e02242df85c30b4216942d785cf1c370114001810a9c331a743014e1787f6027a70ace110111383670680889c271a2c2e74e118b9e383e34585c29c1b17146c6810a9c17001c1c24e0982e601ba703c03105920464182810b0c22172e34d85ca9c0b00c401180ab0236380e0228ddd811237742d74e018c62177a6f6cded0bd137fe0c3810a9bfb00dc0284dfb8d3617a2027c037009d175e34e85d68c631a6c3184df98bd21a6c2ef4df7834637d60448df39bba177a2e8c5d10cee17ba6f8c10b008a37be2e58ded8d3616ba6f5c6a30d0537a605886009bcf169c2f84de58d4a19be34f866e9bc702cc0d14de18be202242d385c69bbf06fc0f14601854202243008ddd8d3616fa6edc08d1bb3023c19f4dd780720a440fa4055806e015233fc6a90ace16ae2d5867e9bab160c2cd8dd39ab216526e8c41107b5373e0e982ce9b6b36d430c45ad8b5a1a5a6e6c04d026d372e03483e29b93160c2ce46098d3e18226e3c0f51b8b0ae41684dc38aae35226e0c58b0b3936fe07a8dbd85760b426ddc0f702e936e621884791b6f03dc2284db58d46181a6d9c0f905a11a1e34385708c971a8c3254db184820c8a305c6930c1536be0da806902ed36b6146823e9b570a2c1204da986ee0f6a6d3c3b507b5109e2cc85650d421a8c33c441f883e02442134da580360de26d1c321064a36861468240843300dc0608219009d367e01b821d00a9367616680d501f911d61ac84749b37100c1ac83c49b3317a46cbc69b0c0136560468091099d188e34d86229b27024404d81b89b2300dc05f812700a1363e31b8d8d8cee17426c5c50d0a2e15fa6c4c2bb059d361e04b801c9b0b00ec20183909b07103404f4d81832e132a6bfc01b06aa0d5c08182cd0afd35f605f8037025a01426bdc129090535e61ff84249aef00dc060821900a535d601b821d00a535ce075801c88eb100c1df446f88ea15d42374d7187fe109404684ce9acf065c0dc44cd86a6359a264c4cd013613226b7c3fd084935b601b80c300a535ae0cb83ff099d35a601b80c300a1359e1e983fb077d35961fe83909ac710ec21e801c9ac31a3c332c69f0cc9357e0f882ec9abb15f42ba819905d5356e06b80db02e935663468d578d461a826aac0db02b1354e21a84370039354620c841d1455) (ReplayFast.packedGroup 6 0x3cf679e82ce9fe300e415c82ec97af00dc5eb8a97023a2aea5ebc125023e2f5a7f7c03b00723fb627185309fd70dac65e4fe999960b7c6134fe7812e022c2124fe58b6618dc1cb8383000e011a7f1c5470a9214aa776c1831dd93f86138869c8be3047c2f84fdf8b4207927eec1bb1fb709fc0f24fd9889e04027ebc55d09d214aa7eac3d71fa70d4c1df4df7830637da248c49102bd3f4624681449f9f061c06881129f9b063406781191db13f2e0458fc986a600727e3c27703d50a7e0c68112853b0eb47704231806a017429e81bf04620a7434e4231853608c4707829f0b813f1609d83a309353f0e09d83109f833f047e1874f01ca212a7e1c0e101ce1ee27e0c783100e038c4ae4fbf88623ef62c9857e9f770dac7dcc4e109e53ede0ca8f709f6b01cc0bb4fb3876a0f8279fcf3f0a013ec61d783de9e97155c2708f4b0a7d3ebe15e80f305a53dee2ab8f7b1f5b138433186550a7d3eae03682669f530a642b34fa78cc219f27d2c1cf04c5323616e8c8c967310642b24b339f4a2ce41e48b329f4b0f2c1e68c149f4712d424d4fa19aae166a7cfc5550b353e762bd82ce8c93192434b85949f37195c3064f9989c213d27cbc01f0089142e285857e9f2b16ac2b24f938cb2187a2dac3050c2e16d25a4c16716913e466f7810a9cf30fbc1a783891cf20ea27c7c3f3069e0e227c6c0d11c213e2e05d825d00e53e260cc831b02ad3e1e0628195013d3e160628f83832e027a65ac28304b608fa572c01b1ed2354c07f4ad995b22b941018cb49f0302fc0274ad983fe082c56c4f7f8d421a327bec4391e253dee27084f69ef3159c7bbc5ab0d293b8e77183829eeb00ec2374f73818e02e45934e7f87d20e5c73f83869ee30a3404f4f6f819e03445894f6d81b2057a708c0311c213dae0c381411cb604327b4c4eb1ecf16442bf4f658122023c2b045f7855601ac133422f84de0a842fb822e9c2b060470a81109ec70c6c6d646ab8a820c9c329c22b063d194632986ab0ca219642ab853f1ec315b42cc4f5f817601ca6acc333057e0c7a2cecd590b393d76036817a9eb70a1c19f4f5985ba2fc27abc0f505a13d5621c84989ea7034c0ab4f518aae166a7a7c3271c893d36219844e9e9713cc33086709e9301b41354f4783820b3a7a2c3d5083d3d0e2d5856a9e830f5c79fc35306f13cf62bd85069e7710cc2284f398d1e3c5279bc43308a93cbe2c184e5076a125c797854a9e6b0ddc22a4f338b2611da798c1d305a93cbe2aa8f2d896a1662795c5790a020d541bc4f2988621142793c1511e4b0ed424e4f2386ee141a790c59305d53c7e11d83249e3b155c2a14f1b89ca152a78cc6910b293c5e1da84969e2b160c2ca4f1382a21262788c1cf1d853c3e273801c9e1b10cc24b4f0b81f60b4a784c23b0a993c1e27285029e0b0aec18f4f03856a0c4a780c0fb05a93bfe27085449c870a3418d8e429dfb00cc31c8e271bce38ac00581e49df701741f986409df302e404f4ef79b5e027a77ac5bb0c653bce1c28e7f9cfe01225adc27505022d6a236c409032611b424884ca9de3065c06385ce9ddf00c422f83f11b1e044a030c0270062029403081170b73172c2dc406182d60182776c27306613bae274854a9dd309cc773c5c70c520cc2772c025072a0e14771ce7f008d3b862628edf8872125a76ec4911aa93b6e048808f09d2158276cc2dd02153b5e06c82bb02ad3b1e0608ec69dab0634170810a9da713fc1bd452381a6064c0b6815680cb02a401583cf00c9147606a80d70a3a148c2bf4ed185c23a72767c35d06b615fa72ac2e11caa17440f14ecd87b601ca765c2031bbd3b2635183789d8f087c0294ec58376397c6f681e29d870ae41674ec1825637f275fc21b055d3af6272850083130c340c481409d770cdc04f45bd8b7a018275cc287033a3a0a6c1c19d1b053ade07f810501aa0b3a75ac5611d6713a42a84eb18d460df2757c3510721360e14a8d829d5b13a42984eab85be37fc754c5d103d13a9e1ff84d09ccb39946ef4ea585be37fa751c2b5061d3a861e780629d3f0d4423383909d0f0d441bc4e7188be044a736c459099539a6046833e9ccf0d341c2429d853a19a2732c5ef0c2a0c12731c2df1bbe17446ff4e3989fe0df2711c5cb1bfd388605b80529c1705fc2dec5bd0bca068a702c35106f917d602d824b0be937c609180448beb06f42fa46a386ae0d542bf469f808a37bc6ff42ef823637fa173c2e70aee0bba2dfc0390b7d17d613785f48b53015c2d4469d8066398a34dc0331c15169e1f785a68b4300d42d0469383023812345c58f08e11a2602e8e668d0f09f47384683806a38e21f8c3f11c41045e0c081168d0300ec7434677830239a2339c1811be119b61f48e6c8cd309dc7114049805e0122022c02f0089011e0178046809700bc025414180b205020f1c03303c5019602b80648463016c118414380b2050a0a2c05902890e1601a838480c3015c0304383806a0e0a1c4c03507110e1e01a838683cf00cc0f341eb806607aa0f2c03303c907a601981e8822700c4089410d80620432087c031021d04460188110821700c408543a580ba0e921d3c05d074d018e02b8062846b016c11a43a980ba0ea2119c05b0465199e34986868c9b1a4c32646618d26199a2fcc69f0bf1005634580148c271a2c30946418d36)) (q (ReplayFast.packedGroup 6 0x2942510c4a9093e28828b1d1630946127c515516394ba12a451251618ade0b2a8afc213009d457607b8480a2b7298424f8a66a2b302ec0375157897a12dc52b515590b22974252885e90b3127c2558858a2a7253c251896ca2a3163c240514f803a0d4c1f1817108a945364b7849f12e9200e4018805094a25b2401c49f0956200a8a5c3010f25452617a9147937e127c4dc488f85ea0bfc44751459ac21652330c2bf1f7d182e2bd831e89ef182c33082cb226a13da8a1c36508a9450617989a4a26f10cc89b513f85ea268289ec4ab0db144ee70483e2a273163c2bf5137889e0d4c1bd513586ca037c22a513392f212ac4054843a266210c254885ea26712c42558a2a907f44cc25484ab107d44ce51384b110b51ffe3ff894f096220123ffc4a909561ffa898c9a7093e26a247ec8fd093e23fa423c847093e12944244847947612ac423512f8a7e379480848e583922392890c4af224144b616c8460a2570bec3c15129836605ea893c2f5133d449625084a714b5448e06f82caa24312842538852a23f0bd4471511d85ea26da88dc2f511c143ee19981f121f5446643f82f91251445e25084a712d9445625084ad094e287a889c09d0481444625c8598a21f129c40b510d85ea26a283cc15120f212642be8da10641442e15f91098b220bb2883cd59066644166d5906ea2070bd44d5510185ea266a87fc2f511c943f615f8333064143ee2c8906e907343e487d88390952212287dc4ab0962284a87cc4ad094e12bc41e50f79ac23c5287ac22920ae09aa879c13b1ea943c615f8f68a1df0d6420183c0a1db15f419050eb87f61092874c58f0a69439e078801ca1cb0bfc44850e3878a0fec1f150e181da037286fc557097a413286ec01b0789294625c8a50a1b709741a446718ce219847dc50d98036091c04e83c4a1af006c08050d58f960bcc4de50c980324322869c2a704d5434621d801ca19f42e44bc50cd8356027a865c14902ed432604b83c4a18f10940638176a18b0bd44dd50c3851e091a860c59105d142fe1b28500a17b031c21250bb880e158285cc49f12e542de33790b58cf61592859c2a703a209aa858c27d0be128c625b84b9146142be21e857ea15b0be449350ab86020bfc3b150a9855609aa853c557209915163388544a14b155c6ea50a38cb21aa42cd50a18326027a84fc2f5137d427653482f5138138560188e14a137096c1a4509985f21dda84bc2f506020bfc3ab509583420d22849c41d0ad54246029812ea11f0a2c123508d85ea26b2845c72905ea1c02844ce530b35421e39f82f90e85421625c904ca04b0a3c2b0423184de08c27f2c0af1fc917c610185f09cff02bc73f4eef831e3bba72ac27d1ca939861388e608b4f02bc2d34d278822349a7e8d0251a753a860c58fd0815302a47504f87850e3e1a841c19709a13dae0688f6a9d7f032475f4ed9831a3b62344c3ef0d111a0e13d868287e300d41f85081841e075a822c19b208940f60cd903c80c7009c03141178062045a248c19b09213b760cd8edca0ff0a2c11f4cdf99c2337c1ca8adca0fb0f0c1e0843306a6115283dc151093541e60a884990afa0c9283bc40d20eb0a3c04f4e9f88123a7a839c1c904ad41c60a89052a0df0afc17446358c6a00040068ee29be315ec2984ded815a3f7a010c2df023e080c06780211be2042c041807903d237b40224df18042080c2e98d8d1bce16cc0f4807b1be137be6f78046a0db15f4176506b85760c82834c20d1c913f7e8038fdea0cf06ec0fd81e29f8f103461ac19d099d2d260df8fc682c7058c5a48c3495072df454c81191505349e1cb8d26a0cb1644271852aa0c70c9412d8da2a0c32c34811d0231a75417e27c8fa70acd41766ea86c28923036c248505b8ba2044282cc1bb04fa078a82bc0b700e1415610d825b09fe0762829c433093141460cd8f52a09f1a8c00e504d8b06374c2cc504b86a23592824c27d05b61a6a823c12501560112822c4050926133a821c4ed0766152a820c23b04c9179e2f385ea970b2a0c08f8b84a05740ac1ca8397182931ae0dd8c6aa07f1214265503d8926056281dc181016238425a1c16b0b7b02942de416382d6058c5a15039807611bc04b80931e76133a81bc45f021940d617387049a4f349c1cc8d369ce70634739406382d6029403150338af21152818c483090240be218845495772adc55d8393157140b601d80390b1e14c2815c037152240a61c98a969eef3ddc2b2502785c219ca31fc03b0af215cc23b439b8c7e0e6a812c3951a61408e1cb8d46a04306fc34e45e984ee17a2762c1fd1d89180e2f3860298d707e47f043cd95fe0f3453c4c6998d20e5c635501f8c6e389c6c68e2b0012043280ec4e30a05406e2bc857308e518fe31f8696a03314e42718506a02f190c2f54e7384fa39ca299c58f200114be29985730a5d38e600c8e38a02b172c085501388623cd2808c5830b31403e1da854aa01b01b41f14f8d830e3e32805c1c909f1402620e8704a00f004c0028ef29ff300dc7fc5005883a1afa772c34d1dc9400e0fc81fd15c53fee04b8093007613447fd84cea00300ec21884729fff06e45c94ffd806e2c2a7fdc43908e53fe65be8ff9024229f608e8a7c9ff32df401b8a7f950e046453f4b7d824a048c08f8b7c9fef07ac2e881129feb05440ba4ff383aa) (ReplayFast.packedGroup 6 0x466418f51d1803a361c01c803b012a158429a51cfa33e465417a86b6a39b127c52051cb836604ca7a1cf430d2947261c8852ea38f00dc09a51c5818e372a8e0c4c92346465c5e48ccf185a046416f8776a353022c8e04db19b6246a41f151c385ea1c126d8c3e107b605bc212809d1b61453e17a8768944b2894273914ea383025c864842507b5438e1208095233d433e10e8136944b438c0348a2507b6109404b919e944b43248cf46a1806e00e41134487a36e1a84243843320e2054424e84051449121e24386a106ee433a8dfc41b083a24ea8dec92523270bec3bf515d924e0bec3c04c3f889e457422a46a1890e30fc219907102a2115425a849d01e203ec6d182bf0d42464c8dc51bb8a6214ac0f78560a327464c4a490a7128d464e20e91bb214e24b42ab9192a37712a44a951b9a35e25e2350cda30762466435086fca36f0aec8dac0fb05a1465e25c84b712c530fe24391970862115407d8c3f219f433c4a691aea367106c2b251af929e25dc4a185571e2a45fe20c8f76987f465c2188455187e140479180fb22fd46a61d58424987f10c422a80f109ce30fc6c380930c7f133c31f5197a352121c07d9197235d46c60ba8179036a01ca8d7c94d234546b60d08299069146a622b91a9090146ae0ca8174a353465c8cd51a781760aba8cdc1b302f6466c0395197a34e465c8d48481089d46a62be84351b4605c487151a781ee06cc22a817b0af201a47918501234b35d409751a392da25944bb90df12f12536254849f129946868cc8320a33f466400e814d1b45467604884caa33702dc0975199858600726cdcd9b08ed1eb6254849f0f59267e254849f133d465e8188456a1c7438c1f0516f84560c8a4d9c5850b0e26ca4f4c3630039121e243843302a212748388405144a115488984d11b460afc0788db9096a27a48b79195003a0ec425491410f65465638482f30d8545be6d182bf0d423e2e17a83011c3b12a43c64da985ea0c043ca46a18762007404a8f151b621a3419386a093d3121c838843302a21274202911309a236e44f44a2586ee286e1a983c093d3368c15f848f0fa2194617989c2891f0bd43284487891e121c50d8a251446458c24f89e8944b121c25a916f144a429c52e4a25891e121c50d8f8b22c5286e6b88da8891700c470e44878916121c50d849f1449464625c85890aae16628c5c7cb1b72294a512c4a906ee289250dc48b06ee286c24349e993d2155c20d869093d327a4399c557083a1a42245d18b0e66121c8b1848f1b520f842088a630aae464439a848b137a464e2c58426a32312e424783e10e6a294c24590d59b7243528c7c2f30f95462e24f8486a2eb155c2b24733890e1ccc50dc49f1446155c82684b9060212a450d8db90f591f2618087c8a25303dc894511d8b2207c427185370a591cce24784871b520f84208849f0e66155c2b286791aae404417a83010972462c3c78db913611cce399848b2189439e2ab90109c8f16447234487890e439a348c5650cfa1a4478a50e794ba45a488e4d43866641ba61fc57909ce439c22a4487890e3e2c1bb9162890f45bc7c5848f22c636a41f080bd189210442ab848702e2404c61f858914ad31262008424987f404c8ab8426891743f40b8918c890f121c6a18489187d121e243848b18913e2e8ba837705ea0c0425189a10f5e356419980f7036605ec7c58348a2eb123c8c782f50602128c8c091750f5d463e1f082f50602462c382879101ee46366a98454a31743f46ac833302de09041418348a2df296c8b78a68a3130b0c2bf516fa2de0ddc8c2c4a3145145be17a8301138245d43e7516d8a6214b4893c40b0721123e2478405208a133c889c099033a36c2247c2c7091d3e562c9906e891f45b4247911320e212a424f8f95224e458a7cac55706ee45bc28381c1230a36e481780df23120acc17a82cb140a3e543065189937a461e180878ea30b155c8c2858b05ea294c25c8427083a28128c2c9bd210a26c2889d0712225460e17987d0a30326dc25189a0891f123c21890711b36163c23b514fa302141a328c3010f21123e8389113091e447452e448fa2da41c42ab91130746128c8a7832723060f0c50e809d085a12f46d886510276123a8c1d07106ee45bc79191818a0245fe29b81d6a29f128c8a7913f22c5453e1bb84e30a0214dc8a782f505e2232a8a7cdd51385444e6ac914f22260f0a8b7c57922dd453e86490fd1ab20534120808f013a0f141af8425229d44161998d590b264412426c84d148945f68bf84a7109b12ac426516da2da45f48c084a71499460625382f522d226b28bed17d22da45fe52284af10b945f683c916d22f745ec51fc4a7093e28fa8bdd125148945de2548a2ea2db45b4838917722f329a42558862a2ef45b4838916b09560bd48b4881aa2cb4594420c4ab095221027cac41d1f2945b68b6917122da29a28b8c49f14c545b68b5917122ee0d9424f890f22da297a8bbd16b05ea0c0424f885713761f248bacd59066603dc6d584550aea41ba8b8d16b14460ddc17a917122de141c28081d70422442c8b9c49f137545c68648d52a2df0ddc22a90c90af60d846d183c501a6026c1fd914f02b145b687b900aa2d70bd44e091699ab20ccc6d582e6944712a424f8a2290af12ac24f8856a2cf355c7a75165945212c442e4a51896e))) (q (q (ReplayFast.packedGroup 6 0x7146b0464da18a255c3268db9240a462c3e4864d220a4314326920512ae36e48c5858312c6238417d876ea18b1934882920b0c9a48144ab8db90efe462c17d892492af482c8c5864d12ae481486282f5220a26ea862c64d220a462c2c1920b12ae481487f495984e602d43004957a40a256490289711e2a1a3c3328fbb128119368c5920b0c9a47f48628956a1ff258c88d4957a32e429c4b8464da316482c4ab864d218b45a4862911b1f47160c4b1c1c91ac119368cb916912e213844ac89630856160c492919f0d4a1a9c342864d2259255e8c5920b02a20c84192895702a243f47d190ff04560c9c0a88efe9f47054487e85830392129c6b0908c92af054487e822b094e24844ab895f097247ea77fcf150d1e1a343378d571dfe37241d18fa2a317127c8c551fb89c237928c5c667241647ec9028973231644144de518b88b20bcc8c551fb8cce482c8fe891114c6294c4b981c9097247ec8b489bca3f7162427082b3233e1a9435391fb0d09482e8da84a7241548362c285871361482e3338f5722d2482c3dd82fb1359482e33392098b063d1c6b04667890e199c903ca6723bb129c52551cd9e2612d48cf46678cce473490391dd0afa1cec0a8849d095a47b451552078cce4774902c1511b45480e0d991f8a2df1bf46d7809f066a45bc6f252018aae15028ffc59305d9473625386669f2b10ec7b44667948e3e544b08667135e47fc87e4667949a473427081510cce0c84191857d04563c4c25a8de48ccf05443948327066e0cd42548a191b5e027c1d6829d093a28e421486670d4e39127caca471f2a47326f2c557233e37942a046718ce247c28ffc151239935862ca8d611f313e867d08678943b12f450e51fd8866444a8fdc42909ed199e159858d0ccd47e609d81749ec33d842a051f7894e44c28fac4a711f9241e25b89068f7f12dc25c87bea147428c8f851f3811a026c21283c507b547c62708540a2270544789849d222643228f7c1c92016095c2ff866aa3db0ec48cc4a3d894e127c51e51eb894e127c4f851e9894e127c4ac51e7896a3c4a8f1c4050995477e351837aa3a311c42398409099d44fe0808174a2030a4c0fa45ad81221342243c5ad090e3e560a8913e9e87026c2104dd1864e08ac782490f87463742477c29b11873d0c78a463f880a0f0a243cf950576373c31f9101090e296c501890f1186160c2ca86950b5623ba243c63f090e127c2508a44a20318fc2438733949a129c534463f8c7e44047ca82bb1b9e1ccc45f91d11219226e14d85668e673e54399889a91df0a6c849489b8576373c477889b23a33c542ab829b1ef11a462ab8690a20318fc2438a41094e2972355c43b0afd18fe7ca82bb1b9e121c31f849f094222cc1818f570f6d18fe7ca82bb1b9e440448b873b119618fc2ab829b0ace1aac8ab858f1ac615fa880cf950576373c25b9101083a155c3558564a2030aec47a88a30aae0a6c88051b987460d941ed513f8576368a880c5670d5719ec33c866f1aae16642cf856d0d5516b689f84870b5a44044a5c4a70952252a89fc5ad237244062d684872202443688684a7227d467e2ab858b0b3144fe2548a18a21b291c2568a2aa2033e542d6910d02a243f424384a709524402886d10d1f2a054487e85ad095a44fa886cf9502a243f4243910ca31310141e0511581be05d2282c4e30a09284688a8a109f2b16b47ca8487129a438e4ad84a112d93e568b485ad090e44547ca507980be05ea7cacf95093e269c17a8a409f2b44345234a119f2a12a424f8a109f2b284c2518a3a944b138c7b346a193ce12a44f9463f89ce467a2d6c5ad0c7e14dc8ef850106e6368c871919906861a822d6c63f23be289424385ad087212741d881d721c6141c1a28f4102ed16b624385ad23a936c62c5859a8b5b18fc8ef81d70a0e0dcc512858f1f2a10a4871834502ea037c1b28db11e2a16b42234db18c7e477c0eb850706e6438c19384871b6247aa7cad18923a136c687e8f948c7f289424381510292053431f8db10a020dcc6c3919f078a133c0458f75084a120c83c83de9f2b121c8f34db18a6e47a4512863f1b6205442438f95222e25644af896112b647662ab84b720993e560a884871f2a47568ee91d8913b0bfc44e51a98536094a7caca2506e647542c784871f2a41bc8f14f959f2a479a6d8c1510a0e075c10d91a90692467c0b791c51b6147a629b832702a2121c8f4911723d7257c8528960a3d30ccc0a891e923ba478e25391e2a3d30ccc24391e7135e0bc445c51e785fe479617a88868c7f05340a4815109ce361c31f919ea3c70bfc8f0c2f51119477e2bd8da2a3bb129c2508a5ca3b7127c45950e3a1c60c8a8ecd1cd148d41e60b8816f025e00dc8cf4a25944a054483c911309a20eb4204840d093a15d42bc857d064a36ac29a51c187fe0eb41ed51a3868a0c827bfcf7f1e29432620284d0944b121c512847b21920dcc8ed91a3002e47628d1c373233d43262438a2508f60dcc86491dd2346465c26491cb23be0d148ea91c0a3bf2f240bd8c8507b204846a2841d0ef1477619991d52215476e0d9834502da040400b91a0a3b300dc09b8100a3af00dc09b50c9944a45a41b990c8a39f351c64384d91a954326243847b2396467c871808b012e432421291cf07be3fe40b783450645475601c8dab23a7) (ReplayFast.packedGroup 6 0xf0400e51a1803a05348d0523b88760d8a91cc15f01260072355c5930d5548de8ec817aa46b0ae47b45233845a094a918c375086a1152857c58f215d32560af817696af06741904b4f969e336c5b0824f19312d3e5a7824b04a22d5a5a7cb4f049a3252917d1bd1f7948b627383730a014276297909d1b0943fe0a790fea4570a0c1214fbd88723ef28e4d09d239148a614182890a99489e141823e9e8702347a140a9805602a2912c2f705fa24b25c2cb850246046454c52238332057a44cc2ff113148861468246a3f747ec46d43bf86be0efa90fc0fb08aa48762be82d0a33b02348ce50c9a192127290dcc87161a3424617867319a1486622f8f8ca42f057c0ba521587620f6a909c2b91f7933d65708cf5072a33e21e0c441029e0f04908d18909390f0624b84990782053c6c3520f813e4836263814b093147de00e91cd23ed482e2c89209a37a15fa902c351239947ee49c822d12fd47de07782d0a3db164c8574f9d9f3a140a169c5030af6139c16991d981de00728e6c2bd003916762c18f15064e16728dec2c1003946d66768d21061a311a8c7c433093a05c479d4a538972294a519ca311465460e0a7849c835713240d584d0a2e705bc09741ab829606ac0ba51718b2610f4160857ea2df222c25b888ca2d7354c00e80f108a1452e0bd81790356057a8a4c06d07bd44be07a82d4a25b15f4174512b9e6611ea51dcdfd044128ce51984bd14751efe3df87c5097a1f0231ac0350c69447e1bc810105721a8a88dc14b0939444e729859e81ab035406b857ea20b036c0bc464d8b061932866c1b12199440e0338176a1ff110424c50df896a413275dc3351d7543160a48322a16b019c1558266a13f3d5c3cf509d8b1e14b260ac2411e09304660a8a91072e3042846c2f120f30bcc3b2507185e223127bcc1511ef13e8e0a8849c9ef315f48f6849c9e2707240e3886e9dff138429f4a5f9bfa089a528c2fb0f7528d62ab8f791e2915c61b6857092f7037c83c46678cca42d2326c5890b1626d22b8c36b13dd121e2b884870c9a299c4bd84870ae21934533866712ea0bd48b489be93670bd44ba497b85760afc84f89748ccf15c4326848714ce45a47ab89bf05f61f32326c571090e199c24f84a714be292424385710cce29ac219815120e21274202864d01f625ec77f92048dd7054487e466794a226cc15f82bb0cce15c42438a35094e26cc15f82bb0cce15c424386ea94a326cc15f82bb0afa199c2b88487222645248a649b38ae2121c902849f136626e48828571240a121c3338a51214d26ce3338571090e48144d982f5229928d66dc873c936746d42b88487240a28f23c2ca350972429a39ec73d229624a239ec2f522551bae881895c8d4f0bec3dc4667890e15c4353897d0dd615f415f915b0ae2121c4e28667222636e417987d48dd715c4243920522b51a9e15d90fe8ae315c415d82bf0dd61a9c84e89768d4f1cf435386eb0ae20afc7d1911e8e7b1a9c39e86eb0ae20aec86f86eb0ae20aec353873d0afa47ec88946a78dd615c415d89790afa1cf415f89c30e760b0c3539163003a0dc422a80f723051a9e3758571057e270c2be82b109c21cf415d8979122e072427b86a723991cf633386eb0ae20afc3c2873d05ea257e4d48957894226da3c2c6eb0ae20aec4ad91170e7b199c2b8857d13663c4a375c5710dd6255c3c2873d1dfe0afc4af4eff857e15f40a88f13093a101432680f71b511cf637591710dd61cf42b882c30afa054424e801d09520ec451747858dd615c43c282bb12c7127c4b847858ae20aec375897f12ae15f48898db90f09257e17a917292af15c415f86eb0cce255c253908c92af15c437582bb094e257a3c2c9570f091bae2b882bf0dd6258c88d8eff1f4636e48624effa2363bfc3758571057e0bd48fb511b8ae20aec15f86eb12c63bfc88d8db9093e46f288dceff0ae20aec8f44d9b8c7e366a86ac2fb0ef13bfe0a885710afa12741d189631efa12d437584e10aae44ba4d9c4b5214d258e4d985710afa444c37582bf12c6476488d4963a3b248344b149b38ae20aec2be9113232e429c375ceff0dd626cc3338571057e127c86a4eff8ae20aec85c86eb9366199c2b882bf05760b0c158857d20e2054424e84b5098e131432680df1dfe44b4375801d076212a447c512d83920b2c904860c9dff1384496916f095225524d9c57105760afc333857d222642e4161849f22c61cd44de801d06e2115407b918e8c9b11540bc83d720f915c6896864d0ae245ac53445719366441477f89b31b7215c4326848f225926ce2b8864d225a45a488f81c9136635822b8c64d1dfe44b42b88db90fa244143284571a25a193448b81c9240a297452b842d22d2270c2c684e1056615c4904c6571f3147f62c7857f231713ac00e4effa25a1934333916b1dfe199c896864d0b06462c25089631219462e2c1896311fd3bfe3338151064a08ac19083271dfd44b6326918b225a46d44bb512da316481432691fd225a437e86f91fb9b7247ea86fc96d21be25928fed1b5231744b4326918b12ee45a47ab89c10f9f0bec3e7518b8c9a462c4ad912d214a445c1938151064147ee3c082fb22d2249a8c5d2092259453e1b88454a25b193487f89788c9f193c23050ffa36a199a862c301229d193624f864c92af0bec882892a8f93)) (q (ReplayFast.packedGroup 6 0x175c6f3814116920c2c67582ff1cc208fc36282a71a0d1af607b802d093e0c0435e442d9ffa162401c86fd0dee10b46678c2d0c9e1bb437786c701ee1ce2377c6f70126005c0b08159188a04f487e86ee8e2f025c04984d1007600e400b843309321c5c39d85891ffa2f3c37e8d39199e30b422e864f0dda2f5469680fc97ab30b46db816d1bba1ad25e7cffd086612640168bcf17aa1b646db816d185a1b0c6eec11b19092f5600b816101fa00e46678c2d05be34b43844bcf9ffa162401d80391a72333c616845d0c9e12ac01c84330932024c00b8bcf1b6e055c88586c8979f30b400b80fd02da05c46428b750236060400f82ff1cad1cee21986f50e5e2f3c3688db70e752f3e21986f50932005c0b08bcf01f91c5e21980970126134424c802d002e12e437a871702c203f45e7872e8e2f10cc25c86d11b6e1c9c1808716960b0adc7e1473b86021aea386c58f17aa1cec38682f5012e024c2688581160a16762ce8bf8979f34b45e74b05960a3dfa613c55520992c1637f8097011600e401b8595084a402434a8c2719962c142d5818d1cc215aa696c093006e005c5fc833302ae30760d980f7025d2fe601c82e68d9f129c25586ce97e70bd418086b697db0ad41884bd58b1e2f5425c802c97ab1cec38682f50b221c0a5e7c2f50e052e063768b358b3a0b9a39dc02d0b1e1bd425c80970126134438680391efe1c16193870505ce1bb239cc11f0d69193e3828dc905be193a39bc0ab034638dc0234731872a34b2396c02d097212dc395472789721aea386c58f0e191c5e25c872e8e1b025c04984d1005a022c01c872f0e3a12e42c88709084a10747f4470580720b7416d8bf28df312ac36446e3836604da35fc4a70e011a662c98ff08a6712d47bf402d805a1cb439d870d03821a6429984790d7e0bec18087051d861be234cd28b0dc61cc438b85370e6e00b4396873b007600e4393836b0d3243a426f84bf09e61c1432b85870da71a542ca4699806e025c045928b0dc61cc4212853700320df401d87170e6e1c9c1b58c110da61a62386c039007600b4396870d21d2155494586e30e6214dc39b87170b1e1cec8268f15096a1a3c23b8665086213e41b587268e1b4a2c37187310a6e1cdc39d84e9097e1c32398c73b005a1cb42c7928b0dc600e401b902d1fde089427484bf0e6e0704386c7390e0a161c6b045a38b563ea2016d28b0dc600e401b802d0da6168c1138299007614bc2aa873b0b0a19f62b38f190cf91b4e01c832705ba40d22d1c5a30df24a2c37185370e6e1cec2c285950d1e1994369802d007600e434c85350aee16443828f7f02120b7c22f86bf1b663faa369c4df0af63d1c27a46998d321cea2d1c73b007600e42d187050b220b9c25f83270d5f14d434cc5551ba9168e17a873a897f00e422dc57b0ae60bb2016c73b005a1afc17d83010e0a4a1437c402d8e7600e401684bf0df20bd438282e706660c9c38682b50e76161401d80390b2a3dfc6ea868d08b615542d184df250112fe01686990e76161494586e3012e022c25f81291e620b5439b81c10e2e10942ca902b09831a3c1b29274897f1a6422c8037025e03e423d402d8d321cec01b802d05ea1be425f8bf9025d12fe94586e30126022c01d8017025206cc5c08dbd05aa1b4c0ab81cf179e01bc0b38b34805b00ec01b8a93022a2fb422c86af012e024c01c802d0e0a0b9c398812f17020d042688c01183a02b41388e2f097e13046ee473180721c1417381150d3200ec094873117a92fe607a80f925111cc601d8037152602ac3828bed08b24a2c3578097012600b419984d1183a061425f81a70bc6177c2d885ed0c82397c6ef827117ce2fe465a8c008d33116439d8097012600e401b86990d7e2e1454c82fb024a0c043828bd90df20b9c1998ff109a2148c2ba8c2d093212f43984699806e04dc09a86990e4e470c07a84af0da5470e00b81b302051a6601b813501be04dc39d80f90df2470c39d928b0dc600e401b82e706660d043868221056a0704165860f0d323c525f6c03b00722fb401b8a8b012e022c38b8397084a2fba7f5c7270e2e00ec01c80190e6e0df47f5528b8e760bfc18182f90df21afc38282b91b8e36cc944c6d3095e1c9a943d1f1038208ac13252858b223fc2941cf090476182a940c5910a6949fe6e281da9cc30b7c730512180da0f82423d121108d430e2a390c29c1b00c47064ee983063ba280fc031203d49f616d90589c4b3e3c71281e8a4f70e640128046a4f317bc2d980451fcb00140f24ee382363f941cb8d8d0cee00440018ee29f1b01647c6527785560a8c04f52758cca13e2939c1cf059d49c60638e3ea4df070427c526d839e36227c2c2891f0949ae13582690546091a934d26906020c0c43b52698efa0bfc3ad50a980ce42a2933c09901361582932c54d20fe14d2931d229055d3f467e88b0ca4c346f48f6525f88f604ca92ec5750aee037292dc3770a0149662c881f122d9495e05b8072a2a725348a9525589ce0dd428052539f921272928c3510a01325604681b11929493e2bd857305d549360c185bc8a4b14942bf524b892e1274770819b013d1a8635084a7095a27aa924c5910a6148262c88d532411491e219843702bd4916074817aa487064c0af524182f648fe0bb80d302012976160815e94a7455c5298a5ca47b) (q (ReplayFast.packedGroup 6 0x727c2c40d1f092f6e1da907a96af10342028eea8317066c5ab417f830e05fc0c58bda8c0700bc01880351525072e056826f037a008c12582070542180c0e54feb9fd2081c7f550e188660afc0aa90e0a3ff10c42c98472a3870cac15b830ea313103481a512d81a6035c24c50f985b643e2885c28f24e143e613e81e8a1db15d489650c18b1e1ce400e50b787ee3f7a756c1f104452e4e756856097172ca45c58165172542560e181c512f93fa60118fe8a0bf008c0235035852a1582816c11d024a2a62812c20124f13ff6068810c8e6f05fc39b4ff1849a09bc1504fef89fe07727f5ce5d05413fa610380449f870c9c84a4a1b87f6286a7b3c2b7062129f60cd8156824304840d08b7d14f92cfe02d8059167d08be0de824b045d3d1e00d837a8d47006c16286a29cfb060473e4f198302047473ece7d02152f8616d8be09df3030c0274ecb8a02076a71bc3fb07c1374e14581f497ab02346fe469d801a004c34e459989c62f522acce95044112ee2ac84bb0b31334e14c856a987b03e416a4bc98e7230f2424d1cd003a03ac168473989d60e3429843618af2126424e836123111cb62ab86671f311b5620c83690aca3e9c27945a393c20cac4df425384a61b5440287e503a6216c0e08cd30b46073c418885f0b0600b46f688491aa61ce42ab885d09d21cb239cc85f0b06374c808859b096a0c9c1a485951ac21a3c42e86650c3619bc274854d09ea2f242b78739104d1cb6396874d05f6205c15c8f669bdb0dac696d14509f1334e2d181d310b6070401682990436083442f852f19a6155c696885d102e13a4775854d05f60d6465a874d003a03ac6de4cd38b06334c2b3867b0cf219946ab84f50b36137c16d852d0b22205a2d1c55503a6216c0e781c11062217c2c18dd30b360c9c76585a3011a026c212806f1c6e0a641a48ded035e08443a682e705f6205a71bce3720bd37b6046885f069206bc3a68a5f05f637b2765c55f1ac221722d1c85f0aaa3b2c2ca83490b461a52765c02d24e216546b0868f10ba19942ae84f91df238de1b2836907c620f236ac2530fca217c17a88170daa34b46ea832703e2217c17a82e7102d38be0f882e69a5b15542ab885d03e21644274852c8dab00b410885910daa15542ab885d09d23bac29a83591b0a30f68de91fe8dab160c6e9859b0ab70c9c17343d19aa6113a129c7e510be160c696885b1c5e156c14c82a7055a0a943fa86d5102e3b0c40281c907a2356411582530bf73c642fd43d18fea0f4433d85670aaa155c42e823f0a990f460e486650bf2402c7cc825906ca217402f83d1107a0f8c21283af07c11b5642f8583005a0bec17a874d100a0b3c16a8d89057a15f407c8827047e0074424832b0daa186c720884721f204ec1d8849c8dab19ec35285671ea215542a6885c8ab71f9442f8e2f1c6e156c11086d5102e0bec17a874d100a0b3c16a8d890afa03e40938c3d06911b5617383270666209c36a885f0b0616548528dd50d1e21742aa861b0a9a08ac751455b8fca07c42ad46d59d8620122adc85f0daa00b440b82fb05ea1d3440282cf05aa36242be80f9104e0cac2ad8c3d867e06740cc8499108d156e1a48127035e06dc29181290452027c28d83e5187a2bb46ea8f7f19e2303468980ad0ab6486271bc1ef044238dc40b8e7186720b9a71bc85f05ea201416a8d891b22209c1a4832b051a0a542a68e369c5f217c2bd82cf100a0bd440b8e2f0af615cc174832709d238de852885c9c5f1f9442f857b059e201417a8ded83e2205a4acc3eb032225626eec1af1a870cec1a44d2da03a14dc3f2439b873616525eac5370a052f3e0e98ec2979300b47828dbd20d608ac069819323e200740ac885d087e1cee1de84968e7308ac185907f061e0c9c19588170572430239ac1b306911cbe27086570cb24a1c27a453fa16e14fa396cdb301f215ec15e84551f92152a0d5c0f71b7206aa395c2711bd91c5e11e8237090d031e0c980c71c2d1c160c981568def075c6de8dac8deb0b7c76545cf818600dc0ce85ce8ddf0a2c04f45b9831e39c2031c0630b72045a36cc54720491b4605e83d500e11b1e272854c8d7b107438e413d806e3072002c005027a025c04984d1005a1af4363802d00721b4417383270b3a00b2368c2f5006e2fcc09781b30df11af6002813d012e024c268802d0d7a1b1e25c859d00721c1235ec02d05ea11745f986bf01ee1be22cec4b91efd117625c859c800b04f4002870d08ba1bd2327c4e91e11117604b809309a200e423d848105ea1c0c17382ed1a5a0c9c2be84990e5a3dfa216c41d17ad04f6002813d022a12020a0c2f30e1104f601686c3027a129c39480f7227904f6361802d006e04bc0d9913c800b025c04984d1005a001401b813500722e143938ffd199e30b40108bc8812b05448764005802e00140808103006e1b8a002c717000a1bd4397872b06021aec07b84a50da1001638b872d012e024c268870d0072005c7fe80050e6a025436180f70db205646168ccf188a0b7c09e87091a861c3a04ac11f185900162168ffd0b12024c01d8039002e34e46678c2d08ba193c04a816101fa056408a8c451bfe174c6f382ff1d56079c03d80050d3d02562c48039199e30b401d8d3908ba193c2168ffd012a024c00b86bd01fa056408a8c45030e03446ff85cd0ba6) (ReplayFast.packedGroup 6 0x109281bc0b1015a188e96d8b1486630a64020933b06622c8c995851b04510cc699d93310b96010481b8b1f265629b4998862302fa2c5c9888330a06f05f40cc819d16223dbc81b8b2aa66316bc9988a6d26774c2c020533180822cb410a8211163a2c5c0568fe8a65708445964feb842a2cb2198c0ad04e63fac198824904962c6c185907ea647047c536433d823a2c52020c08d00a60cf4588804116510cf658a8195163e065c59593032619010698e8a6d023602ac0be93312656010400080030046383458b827504f64c8c58e833d1635010608d8041265602ac0be933b008a00247c8533ba66a00bc020817d01564cac34f8e0316260a040cc8b1ea673013c536404183ee02340208115009e4cde99a8a6c808307dc046805300814ca60fb808d00a54c6e1fb8b2e80832c445968515165e146c59183f714da4ca40208b2b033a065c98d8b1480832c8c22f8b2f02fa0b5c08885d50c764cbc1c48041001a0044706828106762c7a6c7cd8f02214cd608f8b10a667049458a533187ee0fe41f98b2316564a1c592532f88be0e1a996c5af0b963b62995c2d7265302640fa531b83ee29b498d9323965a29b405593230a362c8c28a8b2f07ee3b9459084ff24fd4c9e12d82aea64b47b41c85323834241a41a4433da0d20cf465a53219d5e2c8298fc27b263b4c0c597531b84122c5a951c0af024a4a8a98cc563262f2cb410a8b1ca5af084c9614e898376079c98b85ee9cab030496b44db9caa2c9c01a92d9162a060408e83e901664c5458c82dd262e3a2470985e309b6069a744d2d9162a060401a81110216117c0048f6f165602240cd827305022c7459780c11d114c5e96c8b15016604740c08d8d0bca044408581a308be03347b78161165640f45928d9f16594c5616e81bb03f609f40f185ef0bda363471580090215395616e92d9162a04740c09315163206ec0fd827d03c639542f78b131b1a044422c845f1656066c7535315965a085c6b6531384260d22988c2dd16214c3e22c84d0a61b165c597530b842e2cb2754cea902213fde0c6803105c2002c7158e33001f17b400781ea801700240058ff69fc3016c0df8fe103ee08040298a6ca61309b4142828716322c7c0df82e11f9f07ac2e88fce83fb2cbc04783ed07f22c9c0f2cd79165506f60de827703fa0792983c26f04963faa982cb11023e0442981c51516594c060ce8547093a134a97fc5f116314bf629d8246a5f7003c0f252f9806e030404f52d585ae4b545884627861605840ab42798306016c13c80891bee189c0b08e9d06622c4c1858156a5eb016c13c8e2a9cf709c413b8b1d1cf62c6a977c50f1659367e01a83e700ba02cc97a8ec7163a4bcc96986410bbe367c20e92eea5eb02cc01a83e700ba3b1c58e92f325ea4b4c71552f7881a158297ac3e7069e389c1c24d9f87ce01746cf52f180ba2cb47638b1d25e64b7458a80b307d200d40c2864125e14bce13882751632145459752f1a5ba2c5426c818500ba2cb47638b1d01660fa42ef92ef1b3f01546cf81f7042e2c5c58c81bb1fc14bbe08a81a6a5db063c58852eb88be2c422e7c3f50b9e2caa974c00f03c54b9e2b18b2ea5cb41140bc52e38ac62c9a970c0af00914b7e1a08b1ea5bb0e5c96dca6d25b335f459452d78426014a96ac11d1bfd408602d9020a5a7060458852d180b6017458d8b2507f63dc2967ce97165907e60fc8201165a2c5c53685631d2e2c9a6cccd9903d14b3605a827f04024b2e1cb90b694370f4c50d45cf87d2173c59352c99cc22c42963cb1f068a2c52962c20f03b14b0e2b18b1ca5830d341fb83888a17144428552bf80ce05ea95ec0f71ea54aee2288db71ea54ae695c8af7072e34aa95cc393072a2c0a95bc0ff1b8911ae1038cac88cb11ac232857e97b32af408f8bd89c6b02ac71a4767a37a3c82072c767256e1fc407287eaa56f038407188d28ecf1db43a080e70ecd2f4e092811f17a54ad60678e0ca567064c0cb8498a563080c0254e99837639525bec92711c607244df47e1894e12ac3f04a7f81b2055a090cb7d024229fa57cc39707262be26f8cf3f06fd2e2e2189138958b074c2cc4a739d320f7a0b1c163171508be05a822e94e315dc2bd852a94df07c4113424f94e2093c537824b14e5093e126824f15892b6e2bb8df0958711341be4a7194e22b0c1288ada9573047455c5033839e44ba413c37720663c8a411d2b1104e129c41152b1895612bc4ea52af803610fc53ec49d14fa125a8a2d1451f714ab62ab85830b2a28d43978694909f213c253885e909712ac253884a904b4ab44ee84ab10494ab6252849f104d468e1f183df06ca0e8c7a55185836603dc7ae4f7986e20ec41f04a5b82a23de48d18176944712a4258882690bb288c8c28a5a817702ec038485790ae21742528a5aa557073c13252a98a6a36142a552a79c4204ba952c2df1cf94a8e26c8185034d4a8614a854ca53f0ebc2a5529d92420be443b529b85fe42b294cc4931b01221e17f8886a52f0bfc3b04deb9bd613ca94ac2f512b918be318862ea5271e1c0e487d4a523213c072880a827306cc09c528f856a08b4189528d89d21532945c36b0f450aa6154826a8e5f0a6439752898a6a375c171857ea50f119c6c2528181aa007293cc43308a2414624e9051092d49d605f81b8a4c30ddc227507ba4c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10475c80c9163e39d41708b18853f0b7c58c41fd83fa10245958b1107ca063c1fe8b271d12033400a8403164a01747068115012237f499141fd9622005400d8041072211646c58b2703fa29b496c862b01862c540298dfd030207dc0f781151d522c620fec1fd163a006c1c8843d08b22c440668b2908ce2cac0c781131b1a047c81b8b11002a409458c85250a4e03645978b1307f23e320fecd8b164e005c020829f01921a041f381fc9b17006c1c88d8b21632cac2338b289b173a2400d8391087a11645888015019a063c1f58e3300b2002c5898b1901b2149214fcb11019a006c6c58285050e0a0c58c8b1f16360e4422c829f1da317445a44d8b9622005406680170082027c97c80a1018a29b458a811b0302383402c8b1301b2036c6c58b2c8bb7176c3148ed098d740dc6358b170ac64b3c5935063a5ba42dc536505f840629b2750c341162902061f280cd081610342038b2316562c942468ea1069e02027c3c49907893c6600b804101423a2404f8401164d3a766bb8a6c8bbb2d5c2ecc04109a114a62e386291d39149629085290afd02061d4830b25f901ee02085b902264c3c5954015802a020459740158a4a15547758275163a005413685d90a4a09ec58d854904ea2c741408b1f0aaa17745918015010e020c03d80cd05ae0b04172857f162211042958f191d8e29b278cc11f1dca042c5908d8d099a41542d98b27162e0e5c82f45dd802a149c597826d002e01042ee8b250806027c00a8275163a3c6415681f49e33177459284030a4a09ec58d854900360b049924e7b8a4e2cba315c01701863a122eec3a30a4a00542938eea8a4b00541368081165e09d458e85250bb33fac0fa4525802a0204597827b1636423c1408333163d130e1cb92f114d90206981801480ff147c292401584da2c6413f8b2f002a158458c8277163609f458f807f0636006c00b9199002a09fc597804101022cac261843d01b9130e980844109a5020658c8277163609fc5978547164a14ec13e8b1f00fe0c6c589830b04e22c7400a80171f0e2c5473d8b27010e020c066801b09b2123475085dd0c8a18ac1d484c3069e11648938b2280ff2c641388b1d008209b400a827d163e005c04f827716360aac6d64015802e2c6473d8b2704e22c7413e8b1f04fe2cbc03d826d019a01042068b2b002a0cfc1a082d7162a136478c8b10802b09fc5978407164a102c591834f081a2cac00b8277163609c458e827d163e021c040807f019a006c185919906362c4c2468ea10bb2177432283a90a76418c58b81bb002a008c5368ec7165939ee13f8b2f0082100473d4fcf84fe117c7e74f6f87da0fdc5938681164539f60c680311d1216bc004864104fa38fe9818b189bdf06340188e89023637d471f85af0b6218c42e5810b001200446f74e3f9d12011c1cb8051164537d60c680311d120004003800302161754709863b1bdf19b45918527165e0fb41408e2a89b700cc744820305b6377c2f692f508270634588433185060cc21f3c2891c7d06461fb803504f6016c1f38191046708cc58f43e787ee09ec02d80351d12172431d8397265e2c42119ce8906822c540c28df5254501261428215055e09242aa850f070210145928e6b0c66383c321851900922c6c13d853d0d12169c119830b065e04fc58f8b1309224a22024c405164a39ac31d85b7072e3a2412d8b170046082402441e7818635e20cacb1900a3146c596404182fa010458c92db164e3a240ca83e714da4b6458a81e7165606740cd8b11163e2c4c7b7827d05c201640288e0d082639f2028c3e714da023402841e787ce29b4046805116224b6c59383eb07ce29b40f3819921622c7a0f3c04116320f9c53684db04e22c746bb8b1703762c4c16f8ea503f6174c6f381e689b72c4c02c8f6f25b62c9c1f58e8900822c640be82df1c190f9e0ca92db164e3a2426d8b2300822c6404d839916522c845968eaf1d3e144c22c8b2b165e2c4499b933504fe3fdc7c68b1f03322c4a0cad2db164e06541f38b2507d62cac26d8b23250e2ca20cad2db164e3a240ca8b151bde2c7c588811d033a2cac26c81991ede01049528b189bdf37bc5368b112163010458c92db164e3a24858817d04fa0b84994869aa1634b6c5938e8909b62c8c0208b190136017402c807f164a2c4c1ac819916222c7c7fb8459072137be0ca8b1525b62c9c7448041163242c402c800100122c4c0cc8b11163e046c6f78ed4a1632cb426d8b2326624b6c5938e8909b62c8c0208b19006605f404d933504fe38ac2d8927b008e2c840018351072211647088b10832b4b6c5938e8900822c640be92d9032a29b458890b1163d3a2605780b30c45136e26d8b1097ab080c7ef44dba5b62c9c1f48041163205f499d8b150166136c22f8b2b033a066c58f8b131ede09f417080591c1a045408d8bd514d9136e96d8b2726762c5405983e909b62c7c0cc8b131d1204747c64e8980822c641388b1d25b62c9c99d8b1507d202cc7718a6d00822c646bb8b1703f60b7c74444dba5b62c9c99d8b1507d202cc7718a6d011a2cb46ba84db162d4cee96d8b2707d2010458c92d90326065c0ca8a6d16262cac58f80af08be1a1a99bc3f516460fe4998c513165d0cc612d8ebe808301041988b1525b24cda198c041023a2c42020c04106624c5a96dc09b011a) (ReplayFast.packedGroup 6 0x2c74047807b16322c440188015019a38ac70685ed022a07f4597828f1636377c0fb8201267107f600a81f903d1043e03d8b19162200c400a82831636016c6f08b488113045402a8a6c80f7002c595807b05162c6c1498b2f00b600541428b1d206e2c440188291163e06342e4864501b60274066804101122c5473684c281b7020458981951646121424986891649022603d828b1636016c00a8285163a40dc588803105222c7c0c685c90c8a0a4c597809d00162cac0408b13032a2c8c04484590b7e360459284850d11022603d8285163a40dc5888291163e06341458b1b00b60a4c597808f00162cac0408b13002a033470881151ace4b0c0a78d6b164d01ee0408b1301b603642e7807b03fa002c5958145032a2c8c58880cd0b7229b41cb83870c6e18ec6c685b7011207d416b811f021d02260ca8b23072e2c440fb811f009501ee0fe800b16560204589819516462c4400a845907ce041c03d8b2f0b7229b408d8b150b7e169c592407b96220f9c083810900162cac0a28195164600c400a80cd061a10340448d8d00f50f9e0fe80811626036c06c83e714da16e42e7c07f165d16e60408b1301b6006c00b92d703ea4bbc90543e7832a2c8c588845903fa002c5958145002a03342dc83e70302063496345c1881a420a2dfc405253116e60058b2b01022c4c020805d164a1014294c49309950f9e01885c90b7e18ec003866c83fb002c595814501022c4c0ca8b23162200c400a80cd0036005c0208b271de20ffc58a809f0302030c536811b03fa1164265848509262c9402e834f0b8216fc321802500460e945908b17078e3b4c59641fd80162cac0408b13032a2c8c5888015019a384431a805d072a2c9459084930999051600b804101423a2404f83ff164d002e0058b19028a0a440fe82d703ea0f9c81b931687cf0204589814503fa0b5c0058b190522036c06c807f1c862c6c02d8b2f03ea2c440c781951646117c0188015019a005c70885c9263218ec59383f1164a04740638b1483fb002c58c814505222c440c781951646117c00a80cd0b72175431d81fd1c6600360068388828b002c58c8b1f2622051481b8b1d050a07f20a2cb1f032a2c8c0668b11262216e4709800b1632063c22f8031002a38cc97a8b1b05160c34986400ba54a051458e819516460f9c588818f08be005406681fd001638ca1f3c19516462c440668283050e2c6c58f82e11da216e21d4d2df16290c360408b130036016c02e8b1b061a2c920a2cb11031e0654591845f002a033481b814514da4b6458a83e7165e0ea4261c11d1c210ea602d805d16362c941d490c287cf40dc588818f032a2c8c22f801503f204821d4c081162606545918b11019a0c2c18d8b1f05c216e43128eec828b40dc0a2430d880e151c1238155078905165888015031e17c2090cefd0d3a0e22040c08107ce2cbc0908b191622061c00a804105123c640a292f90be229b20a2c3e7165e2c440c38059032a2c8c018801507ca101c20684010b922c945958b270c760d3c22f84c307050206588812116320b7c58e814502422c640ca8b231622005c0208081163e0c341f283e90b9e027c7b98a6d0ce62c52186cb1d206e0f9c5978b11030e01640ca8b23002a03340208e3308b2117c595840d09a102060a2903707ce2cbc0908b191622061c02c8195164600c400a801700820c342e086870a523b9c2eb864308b2117c58d830b16560204123809f0a76151c592834f075212148ce430d832a2c8c588801700820f941f4809f164e030c7b98a6d204e2c520a2d03707ce2cbc0908b191622061c0ca8b23019a010414a828f163e2c6c170830d0bb614a40a283f5090a38f459543e782422c64588818700b20654591801507ee17743118b1d206e31ac1f38a6d05c23e3458f46238bba02740ca8b2302422c645888187019a0104141828716362c7c0df9309061a0b847e784590d062cac2f585d7207e05122eec12116322c442ee82df03f91776588812116320b7c1f3c19516460fdc5888187002a016401885c90c76171c6f3812116320334706869b03d607e400981bb163a0e1458b80431d3907f60ca8b231622033400b804101423a2404f8b2707fe0fec5958eef1649048609d81951646005c02085dd052249740908b1d03fa07d416b82c101ba110421e83e707ca0fd404f919d16550f9e588818700b200540668e0d0b4a047431141fd82422c7409d85dd05224974588818700b206545918031002a4c0c59781fd26160fdc1088a6d0c822c5c2d7811f1fd104860908feb1c91048602c8b11030e005409d85dd0522497401881951646048459383e90112363496a8ea0824304ec2ee829124ba01640ca8b231622005400b804101923ae41f3809f165607f41f292191d8e0d04090525d832a2c8c58880cd002e01040508e89206e3c6404f8b27163a07f41ff83fb042a39245958b2505ae3bba2eec13b24ba2cb42ee9037163a085472482c105d517765888b1f165a14545979311032a2c8c1fb8187002a01640668e3308b2117c595852916363b9c18585dd211d3b9e5888059030e00540188ee68a532c4402c8187002a00c429441fda4ba29c4295857901b906560fe8194a54b0b7c5884f8d850e0a3458e8b1b206e080481041fd96220b7c0fe4ea984062c626c5cb1f1ee22c6a315cb11002e)) (q (ReplayFast.packedGroup 6 0x64458d81bd013e0a241438b2f163e0fb426d41bd84ee016c0a28b27163a00540068a6d005e0f9420484db04662caa0c8c1bd03222c720d3c145164e2c7400a803b001a29b402081a6837b05145938b1d002a00ec596800d14da01040fb821b042a2c5c58c81a7834e16bc6fd81bd1fba2c6c597840b1ced069e0068a6d1d124cd472f4145963a35bc00ac015084a00545918041164e051459281a7163639dc73a8b19162200345368e6b0c7616dc1cb8e89039a169c13e8b1f06823fe495841cd830206341d441a7828a2c945918b27002a01040d38e751631069e0068a6d1cd618e46f382030bd105165938015008239d458c8b23028a2cbc0d386d91635069e1f4800d14da0e5c744827717a906461419326828b0034536827f040600345368e8925950126006905e802b2c8c0a2809d00920abc0068a6d068e2c541a1820904062c7c58b8b1904b641a400a8b1a80932c8c0068a6d039a2c9c74483970092101c5928e6b0c7616dc025834726650126591800d14da07345938145165e012459284051656064458d821904b62c5c01181a7068e16cc58a85e52545086604e82ae80930f94591800d14da073459383971d12401c2d08b2f1fb62c6459683a30092103a0e6c14507ca027404b8b2d001a29b402080db1d060fec59782af16562c940e6802500462c8458b81fd89fe14e20e6c24903fa2c640e68b1706622c6c29e8668839b3f742f381cc83fb0d3c0068a6d25d60e2431b8d8d1c920b5c9769304839b09240dd81cd03f313bc29c4145813a025c596800d14da01040fb821b042a2c5c58c8023028a2cbc7ee85f31bf618ec2d781a7164e3a0c1fd8b2b164a079e1f88b10834f0e5c9704145801a29b401180db081a2c9c59592eb1cfd00460a28156801b2cb496c8b15162200c40c081e7164e3a24006821f042e087458e8b19162e047497982df20ce17bc6f38d8d0bca042c0d38009082e171a006c1f9165e00342898b22801b4b6458a8b11023a2c4496c8b1503ce2c9c006845f165611640fc8b2f1b3e2c9420385d8801b4b6458a8b1103ce2c9c7448e4d163a4bcc1f48181203e003481d8011071100367268b1d25e62c440f38b2707d24b6458a81811d12407c00641f99c9a2c7497181e783f2036c5978b1125b22c54061811d03ce2cac1fc8e97162e06040188037008240dc9798d6d042e2c6416f9067262a17b458f92d11c55069e81b81a683f33b1c58e41eb9c860d220cac3e90726399a00ac12501560b5c017800b0082065458e828504f23dbc0f58b2f164e0fa400a41eb819201041f28e74832b0a647e1414586163bb2090c4e50a0d044e58d8f891625036e0448b1d165a10446248f7301862c5453685151632036c588410f8956069a06dc2df0ce503369648a6c81131004040c0c9084901f61e9842080a30a14588811f00a22c8c0209303165e3dbc77280ab1d4101ee0af8b12802729b40098e3e802b149c591401380fa021404385f08017065459180811626002c1fa83ef16564114592400b81022c4c5888015019a005c020800b1656004c06d810f165e0c34206809f00f62c9c7b98e8b01862c5458e8a6d023640ea03dc0db00162cac0878b2f061a05140098b11002a033403d8b150302130a03dc195164601ec58c92dd002e043c597800b16563e1458e808925b21cac5364089821e2cbc03d8b1900162cac00b81f701122c5496c8f8514da080458e408981b6043c597830d00162cac0a28013032a2c8c5888015019a060477180891c21043e0058b2b01b605140098081162606545918b11002a033400b8041021e2c747458b27022607dc0908b1503023b8c53692f9018210140278b25022a0174708412181b6002c595810f163a004c588807b1632051400a8ff725bd044e06d800b1656005c0408b13021e2c747458b27032a2c8c03d8b19028a004c58880150242060458a92d920c5043e0ca8b2300f62c640058b2b01b605140098b11002a005c0fc812103022c5496c8ef114da4b3459340db802601ec58c819516462c4400a80db0226043c5978ff7163e0a1c1468b1d163607e42b185e9164e17cc31d8f8f25822c942668b2082270274009807b1632002c5958b11019a01e47449037164e2c74315828302263b4458d410f802601ec58c8b11002a033414a828f163e2c6c0c682e11d01036e009807b1632002c595808116262c4400a80cd09262c9402e80db021e2cbc14a8b1f031a39ba087c0db01022c4c0058b2b09262c94242801300f62c640ca8b23162200547fb8e79163e14f41468b1a81b70274009800b16562c4406680791d1240dc5938b1d0c560a241418113165e2c6c2e6864301b5004e03d8b1900162cac020845900263a2481b8145164e2c7404e862b05120a0c2658b2f16362d2480b80da802706545918b1108b201ec58c800b1656005400b801303022c5496c85c114da2cbc0878ef1164e4b7410190b6821f02748414013962201ec58c82df162211640058b2b002a03340878013165e0c342e0833d1c19004e087807b1632002c5958081162606545918b1100620054066801703fa38ac706869b1c4e17b408a81f903d62c7400981bb1d160e1458b8b27072e086453641fd80162cac0408b13002e010402e8b25080a124c8ce809e821f002c59580811626010404e810f00ba14a4592410f821e) (ReplayFast.packedGroup 6 0x460068a6d1d52003c0088b1f05024c72008c0110091004e0078007018a2c7413a8b2f04e238fa007cb11000e02840068a6d001e0214020801300a23dca020c05b163a00345368201008e2c62009c00f001a004c5928b1500962c8c5888a6d008e2c6402085af0b9637ec6c2845925f619da009cb11001a0fcc0094041962a011c58c8b11001a29b408d805b000e032c58e800f00962c8c05080450082000c590904b08b240946c68676808f011c007405b801e021458880070142003453680c9164e014697f804b16460fb473d404b962200341fb801380262cba023cb2d0a36145498d8b228023001c2c8808b001a29b400582e30095003e003808b001a29b4005800f008e2c64008804905c60b94025c20b163a413c0288b20809307dc0038015811e07d2008cb11001a29b408f8b11002a041c00a804b0b5e18c4588818f1656003c0238b190092004402d82e305ca033459180071ee6022c0068a6d0016413c5908399069a0e0c22c92c30b822cba066cb11031e2cac0c38b1308da149202dc007002a2c440c38b13001e011c58c804900222c74050800d14da002c02d8b1b260e2c5c9958dd680b706d47c44015801e011c58c80491622001c050800d14da00bc70180030046383458b82d700290126003800b00b6016458d8b131f123d8c1a292be808f00345368b11023e003c58880070142003453680470b5e16cc06685e5162a06040878e34808f012400380a1001a29b4022804b0002011a066cdfb0b962c44003800d14da002c0da86f51d4a044a025c0071622060458a8f73031e2cac050800d14da49ec0258b2125ba2c8c74f8b28808f012400380a1001a29b40178e2b1c0617b47f240119622001c0628b150302032459380a101220034536802f0c82380c2d78003004a012c7088b21072e11647578b22801f2c4400380a1001a29b40178b1f031a011c58e80c5162a046c0088b1905c23b14596800f162d0046588800d14da001c0238b1d018a2c5408d8011163e02848348b1700460334349804500124cb2066c1f71c91011e0088047000e02845888b1f031a033406d8b1905c21a6a06dc011001a29b406d8023162e0056003808f0029036e5888b1f031a0034536802f000e02840668e1e808300345368025008103360088b1f1622001c045800d14da002c02e800100122c947e48b21008e01042d785cb023e3b6203dc2e103c5011e003808f001a29b40fb820103ea2c62020c0070142003453680db008a3dcc9994011963e01ec58c80cd00222c84005805d164a3f2c0034011819a002400082d71622063400380a1001a29b40088b1d019203145938b150732046c7c880468023033402c8b1300120b5c588818d000e0034536800b008204fc7b98b150236042c72885d302c218a4008413f85ae2c440068a6d027e172c08f810a827f003453685af0416036a066c2d71622063400380a1001a29b401786411c56177c70980cd1622063400380a1001a29b4017800b00822c9c7b980c9162a2c741778ee91626189c71a40cd962206340068a6d05ae03342d28b1c819b001c0068a6d16220b5c0628def1629003e0668e2b001e3832066c00701922c9c58880a1001a29b402d80091636042c82a8d8d164216cc93d407b83c20b9a00ad32b03e9001e00a8007164601ec593813f000e2c8c0068a6d028a2c640668b11031a2c7c020803b1ee22c6c0c885af1bf61bd20c8c19100f62c9c0038b23001a29b400a81451632080406d93208323001c59180cd1622063c858413f88164b9a06dc02507324b8203dc0db00f5041e0c08b1480f7069c5928b2f000e2c8c1fe8041007606440e68f71163614f40a28b19037e041c00a8271001a29b4100800b0bd217ac7078643046a0c2c21183c7074e121409f807a8323069c592805d000e2c8c1fe8107007600540a28b1904e200345368201206e01048108d8b020e00540a28b1904e200345368201206e064434d41cd88262c7a0d3c1a7163e001c5918d85020e005481b8145163209c422c8ff71621069e0038b2307fa041c01d8015028a2c6481b80411ee22c6c7f08b29250e2c440c78b2a800f001c083c0850199001e5888007028a0a7a003c0cd034e2c9c0068a6d002a40dc0a28b1904e2080406d8b2f1fbe0e545908007020e3894592807d87f601f2083c1071621001e0a28b19034e2c9c0068a6d002a080413881e91bf616bc2f9863b019a40dc022800725a60e2458a84591622063c59583ff210506f606d8b2e819b00540a28b19001a03320d3c015028a2c64138800d14da080481b839707d23f7a0c8c2e1162105160a28293165e00549718b2d0322146c5914191828a0a4c59783f705160a4458f826d013a00e400a9037001a29b428c850f03de07cc0d38b2500fa2c84012834d072a064477941a7965e0fdc58d805b0532003453683a30a7a154c0c8889111420e5459081a7162e098c125886c834f40dc0068a6d005e002c27f904f03b6076415d8249112e0ca43004191801a082c5364145807201040a28b271c2e2c940d381911645069e0a28b27007201047424191828a2c9c0f28145164e005406d8b2f25da09d41f7805d206e0034536802f1c56389c0f34145965a005428a92e6802b2c745968015028a146c58c4145801a29b41018145164e2c7400a803b001a29b402081a7162e))) (q (q (ReplayFast.packedGroup 6 0x3092119c97f0b9a202411986fb0b923c54347861b0b9e24dc2e889711dbe10e487f8499076204ec720892b237a47f22e8c49f12ed173e4bb85c90b9a20247be8962846708cc4a945cd895625da2e4c4b50b8108ce2548976832f065c11945c78c7606522e1c4e31fda14ac14992f68b8325dc4a3841d12fe3dfc78a83270d2a1a5c2d5865f0ad646b426e45bf89c63c8a2dcc23506f5078e0f18d348b6f15f415f815724a516be27a8f9b0a51169e1d8837307c1062676c8e5b031116960fd82df1f9a174482c45a1a4960eec907458189d2091a2b9c5570cce3ee22a0cfa10ac90fe622683f88a530ad4165451989561fc2278c333057e3c8226dc2b70d09132e0e486650c12458427a44c389be15b47cf854c8923016c2bc8f2488e3004c2964417852a06740bb8417067e05447e34417881a105c06644618cfe167a20bc17702f6034c1999223082e360c2c984611db63ef41718739245d11862c9817702f6034c19992230926124420b8d8302760c9c2aa84b523123b6c289850b056211cc210801d06c61184115904d22260c54236c9d9094e278a230c05b1d220dfa210c44d13d1105e0bb83270aaa4114016841720ba3f9c5eb8dd50d79105e0bd855501ee3f9c1ef8dd52219046e08d81811cad104e21983b520a21152025c4e500b604847d9825f0095103e01d920487972bd41e58af287ff2ccc60943f9a1ae0df21f9cecf07210fc6077918a87df467c7168fb887cf155c8f843a987ea117c1c443a7817e3eda1d0c0d721a10e1e98982e6870b06dc6e6438383da39c21a7c5411f260c3a19ed23500390cc60698158865302e4038430d888210fc00e42ef984e14d2134c55104d2101c7ea42e5847e0914147904285b30ccc175429f886210d492c428d89d60e342954285803a03ac93f4277895e20ba11ac01b01f9064e2028f828137064c11a809b170a0b9c16c829f036a37f204dc09b090109b61368b8302462a5a136c119023e2a0204dc1931e4209dc04d826283270864069904503263c8479982bf06b248e20c9c19302da08d417281e7890207320c9c2e501a608d40ac815d03260afc0f381cc846b0a34069823502ba0afc0f24235851a05b482282e7069205c4069823500720864136820d003a3f2476183591fb23ccc240426d85ce0a1410c924f05de0abc046826c85df00e42c8920b1f9248d487883590a0214ac0ed90c304d10b9617382d902da0b9216cc2e705b20b961a480c122bd0b660c99274853f0d241098e9b02f50a36146809b04c6079a04dd24f0136064c14f82d902ba0afc0f342d9843205ec7ea845509050a7e16091ed09010a3613b82350f7e09dc6a582798336478a13bc2190b263c8423882bf0582066c0af426d8b220bac131c2bf14b908d617380390432493c0f282b9057e0b040af815d013202340cd81930692085428d82af0a723ccc24091bd06a63f646cb85068467364c26842198aea15f417541e79e4212020f2c59105d5078e95c839915f507860648d78839b40b45ec41bf8866160c22a83652289059e15a81c9251e08b48398167059506f62189260834f11e479441918ade137c1bb8f2308aa0704891414586ca0e8c890413f845a470a089c36524dd043e0748f5c820f041c2c88577021e0b3c7ab8791060622346e789bf05a203ec4d481c10b023584256895f1382036c4d0410f8b22041c2c08575124e123c0d9810f01ee264c22a859506ca1a3c34a812f0cca18f401e83a1083226841bb9185137e402c471410f8b22041c4d48575124e123c0d984ad12be268408783490532036c51a89c081b7163c2ba8f251e2e052c06d410f864e3dfc85284b51e2e2702083c2f505f60be4083878110fa06cc2c785810aea043c4ba81130b2a1a5431e91cb08f6115409f8377129d044e29b858f12ca037c07b895b085616042b985950d1e191c85f8446821f0bd417d8781036625942c085750b2a1a3c34a868d0c36191c31e864b021e044c06f80f712b610ac223911709e21a1416c82b708c2479c49a41138226253c09f84ad12b504fe22a894306ca1064097803d0741044e0168175027639040998935029a011c23d410f8b02165434786650aea13e41b2810f08aa256c6f68942821f16042ca868f0cca13e41b28f9912ee15d407b895b06da445c4a78f2502e23eca083c5810aee0b447ab80df01f61edc3af8dcf0f9a19242c787c108564a2c22340db96ae1342066c19d09a1021e11d8550810b3ecc1b8801c80b70ed42a84051a27a00b2025c06f011e02f46d382408093213c25784ab148d011e00e8d53229d01161ed83e1008302f403740138af615cc174401183a21662007c48d0b8500361d78eea80170f5c039400780160b5c0208b19001e001c006931f16360ab46e9400d801a004c0078011000d002e0068013001e001c0058011963a032c13a81bc8017010458c800f00164c7c58d400b808a2c7c0208b1900222c440068a6d00262c5408d80070142002c0238b130d3e008c58b820d04b61bda022c00701922c9c0208b1900222c440068a6d00262c5408d800f010e020c05082811bea2cbc02285af1cfa4052023cf89257e3d8a020c013001e002c13e8277163e2c6c0208b1302f63e22020cb1105be003c13b8b1b000e09c458e8011001a29b40098b150236028434f802500462c8458b90551659) (ReplayFast.packedGroup 6 0x320c06783f71c1a063c2458c7f04df0b8c4b486ab2339065602b820f00aa045400a82d700a6030c0508d77030206546828bb107ee4ad20cac057041e015434e8133022a005416b8053018602847108037032a0fdc1df8249049a009c67441959c2a11648c6847a821700c408a812b1a9231f45b7880901aa0fdc0c080570c82016470a85df1882117c0d18d4502c240f476e836280cb13fc22581da806b02a4007820f00a6015400a80a11aee1a74710803500ca042c0ca86371b1a09bc095856316f109be16b8007022e158c5a5410b80ca083c710801500aa1a746bb80530142003c05480350ac62d9a032c20f002a015434e80530142003c05483e9006e257c2878591022a0b5c048808d00ae0194085812b04de2e340678e0d031a063c6308c6f05c64a242318969233909be1f481811c2a383422c845f019e13445dd410b87d2045416b803713f631b470a845f09a234ba032c19504e618cc27785bb03b209240324035821604ac6858c5d16c233dc0c08057072600d2085c11505ae49fc277810b000e2d145ae85c7022d042e1f4805704e631645d68181256902a601b820f00a6015400a895f018635dc34e8e21021609bc5e88b3118063014095927f16fe13fc0b58bff01523bd40ca4273879e00ac1c9834d032a18bc1b7426f841e09bc6bb869d069200dc1078055002a257c287859115e909be1078053018630c42b18c24821735dc600820f00a6030c61085631831003e107803700aa00544af850f05ae35dc34e8e21001e29b40138249021609bc13a8b6b1a7a31ec030812b178109be67d8c5b16be04ac4b1410b984209d46004027806e083c00a80530b22420415c896900aa371c046907f004e15fc6aa8320801f00dc107805300aa00544af850f0b22003c84082b912d2371c96284ff022a030c050808d1aee1a74710897f25123554013810b04f609d461c8b5119b2314c66a81651c1602a2085c10b02563712085cd0b04de33ba013c20f002a420415c92c50b221bdc6d58a5d1e35003e0418037041e014c02a801512be045416b80c31aee1a747108249004e003c5798273077e134c644812b24fe2e5c27f80cf18e2171c08544d3841e388402a869d00a6030c00a82d704920efc28785911aee134c0958d2305c6297458944d385ae49fc27f84d300c2045c5b385c78b8e1752269c007177a22340ca43bf9a92320c5b9812b00c22f1a007c275004e00dc107805300aa00544af8a810492143c2c882d7018602440468d770d3a388458882e3251225a435583bf13a2202452e835512e20f7418d84d3001d0efe1078053006e015400a895f0a1e164494482e312d2030c0488d771c4204ac93f84ff07c60efc589c33312e12c4613a828116b6315c678806102562eaa013c027050209d4107803700aa00544af850f0b2235dc6028bfd15eb0b8c94486ab1aa611ea013c20f00aa0924041869d1c4230c408a812b17be2cf45c4802716852a06124820f00aa005416b8d770d3a38845408af504f609d46298b5119b601840958ba295eb2bcc1378cef16b23154095806117512bce6858b6318be04ac0308bb4950335dc5408bfb04de301a540cd7704f609d45fb4a6d94da33f413d8cd694db09bc13a8ce287eb063c22f8d8f07e9122e0c0818d18c9016602c848a94bb15fc1af8808940334a41e78b6a92e3152c4b8400f99f633dc6838cff1a0230ec1e4800e93f7164c239901b0afa1aaa4f4cd350ac633ea01ac34d00691aae355907a93a32d8462e8061176500d601a83f71c5125fe2c8897785720baa4b8d08f04cd25a6186857e92cb076c2718eca87ff2ccc1ff8b37079e308a4b1c061175d257e2c890650a56076c275884892a708248234947810e101c784493792f214a44f1492b895212c412941bb890244da03dc1bb00f5225e11d82669123073c16a488d9dea019203dc18d05c2416c03d431983320c6453f40a3814642da436cc93169a093464b484f897a2592417c2df191920a6018803317e9005600a805290430b7c6074809806e4a023e0cbc51852333465485a51a391ce625884ad10591cae27683bd0aa51bee04c808d055d1bd653f866d0126190c8e6444b857237142bf844b1d6114b62bb857b0a591bbe03783de8db30ed477546bd8aaa403a34fc431034e11e431c864906a2113a34ec0bf00a51a6e2af8eea81cf369408140e381463e5a070c0e72522038c070896081cf1ef43a880e70f0d1a4e4e884ab10411a2e4f184ab10511a260558e728d0f129c40246858e1a4002341c4390d1519fe2bb84728ce70bd4119466d81b20572333c32b1b81192e20e8419143d1926076801c80f709f403d43f587ea4cba322c5892221190e1d892ae814f029c7f843a7806e0e9a146c58f051918e623c91fe8c6b163c39c4631880e1b620fdc1fb24f918ae01c86ee865305cc194462980ae2cfa313cda5223d189621c924a8c470b04176460181a645ca118c3f7046117ce17a908c8be30d441ad8454892727ec25c8a008817152c2a8840b20e909e624982788bd7061c7fe45e984c2469a2f3c1af0691179670985ed25d23b522eec35307ae0dea2edc31b011e488c11f80d3257d176614785470481174e2ba906c83c74ae40f18d248ba303c48c545cf81f2069a2e6d0ef1e19170614c84110ad508ce4bb823312d212e42e045c98212)) (q (ReplayFast.packedGroup 6 0x24e17d86dc81170cfc1a44061807600dc8158c110982306200cc45d034a00ec01c80370a66175409e8463086201843868477096a063c113822100323fe433f86848033024c0458019037211547f784ff06f601b49729148831f1b6c18086b280c3371403086dd05f61aca030cdc500c218cc35c406185aa074c0e08dc5006e11541b2806104da0bec80440618d6e0184360413d8a6611740d28063090200140c782d080c704f4016800500c612ac362406385aa074c03145d58a6611740d28039006e1c7437282210b52118c03181d3000916a601680370d86167e20e826c8a6700b422e81a50126022c01c80370a661c7437282210382167c0f384630d86122c07d81b90859079e049808b006e001407d80f90372079c361459f81be167c94280048b3f00e417383330e1e0c9c25f803b07da1a6425a86fd0a52181c6ab85a90b3d14ce22e803b0072175423184310a6618dc3868477096a19fc342830117011a1601c8b350d6d19fe17d82f50d6918de2318093011603ec0dc86990c6e18ee35b900917ad18de016846305f612ac358453388c61ae4299863385f61bfa2eac45d0baa0014049808b006e03ec07c81b903ce1ae22eac02d08ba025c049808b006e001407d80f9037212040e6872709a240146a2445d834a00ec01c803708ba00b423d85d503c6418471c82210c6d11761df845d034a00e401b802d0c6618ec36f8713044e08840e98699038238e438c86ff0b0e12a46b087110e36369c25087148c770efc22e8633007600dc31d81e320c238e4167857d0cfd18ee1df845d0c66120c28785c68c6700b406f81a5002e040c08081b3069218cc31bc4a70dc118ce01c8037044207042c185950d1e182425386f3211614a4199870a8bab129c389445d88ba00dc09781b30b8f1b3c016445d834a00ec01c803709062e1435986b9044e088471c81e2877f1ca41d4c4a70059069601681a50e3a025c0458039084a10741d4834305ce1c2422e820305b60efa22ec03917de0b7465b43a9875200e401b8cb104062b820d2c3030b8e069401682f9094e117438041a5834a171c01c80370c6611ec17c81370baa1c0c105820317f20d0465946338b8e00b417c86bf0a6700ec01c8bf90ba63ccc1938532834b171c31986bb090606947ba85931ff5171e31b863b0d76069417f84bf0b8e1ad231dc463000a0be407c8dc50e05118e23c8463207118de319802d08b2001417c813d01f2371437c4633805a161401c81a50b2a0b9c8b3868c8c5f0fa477245ff81f6063c78545d5806e00e456b8a9923ae07fc16f8ae30e060d045fc45c78072174c90941a585f206920d4c3410399069638483030d6d01e60d48079034916ee01d80390b53155487443a9807200dc10583a88a3f0e54639450f806e112e0d9844a89a708b433844c187322a4a245d1950df9115e07d845688c703e4342444b81ea04ba1fbc039064e0b8417386b687db00ec01c85d31e650efe01c8037159e0b7c54743a983fe2b521c8c03717a62a4408e8ab686df0b7416d8bf4869b208465d427ba01e15e478b4207840e2b5a13cc1b5220506562bf831d047d018e02891c708f20012028cdb305aa06546e2857d057a070423c8063003a04f40168051069a165413d8278869b16142c3870284f71a3c332914309f109e625586d680c722446d9857d229e018c42188911b6615f48a78063032a11e46e282790b0a161c4ce84b1102509e616a88911b6615f48a780630032070441f85950982463213ac2751b660af407c82d5003a48c40ec406580ca2c1c3988d3684eb36cc15e80f9003a17c407c8dc505aa22446d981d504df14e4107c57b0aee14c48808a70832b03e46d9818f8afa11420c6c2110a69045e2a5810b8aa2033e147823e81530da469640659a4e2be457e406381f2466a030c5871a59016615b82b5124d00d64a282f5132900c68cb884f12d900ae2ff9232802b30cc6458b7b00c22f32007c1270691001e01b820f00a6005402a8091000e146c290800f06a246f43558390801f164401b896505723b3c4244007841e014c01b80c3000e005428f800f05721aac2c8896900aa46746e3857f1aa614546e2812b101235fc0138d4b092612dc25089f2804f34c469d83931a8d003e01b820f002a014c003851f1aee030c0ed851512ca003c0eb85910d3a38841a482e304ce18c41ef8ec8801f0dd49044007841e014c02a80c31aee001c007812b13d234f2007c035000e083c7108d77001e2dac2b18b5e801f00d400380a9001e083c029803700aa00544af850f0b22045416b80a10d3a015c0138b8f18f6033c1f68e0d031a063c631826f18ed009e01a8007015200c41078e21002a01546bb80530b2200dc4af850f00ca003c08a82d70142060402c8bc117722ebc1f683cf005616a4124824d004e2e9202cc18100ae033c0318e0d07da280201ac0070152083c029803700aa00544af850f05ae030c6bb869d1c4233e45b48d3518e604ac5df8061049209340138ce0800f083c029803700aa00544af8e210d3a028406182d70b22143c0078065015200d40858115032a2d945a38b73000e0d340c083f7019e045c02c8e0d0baa2d0402e863b16da0e241d4845904f22dc20cac20f00a600dc02a801512be388434e80a101860b5c2c8850f001e019405480350216045402b81951722) (q (ReplayFast.packedGroup 6 0x470c2aa84b5091204ec1159053251a280a09ec035085203ec09e8993106212a421981bf13161c4c4cb413d806a014407d813c88531cbc4ca4277930200d4028827687970a9c2ac90d284ef0bec3cc413d91221cea01ac81f04ee00d41e5898c806b21fc13b8035113204f419585831e2a12b47bf868f096a186c72091c3027608ac24c842909b6138417a893b092208ca09ec2771132128409e4899894e264a01ac277006921fe13b8096906b155c77f427784ee207e4fc8571894e282a13bc87f0ae209da39cc4ab13e515c640f85831e2a1a3c346861b1aae15c44c6832b23863d4411589f70e7213a402d89e68ae322641958dd50aaa3c543468d570b063d4425788350db215c2419c9f5095e20ca44cc4af1019207e4e484af103d21fe43f82771e2a1a3c346861b1aae22644c6832b1c82370409d84b5093215f417d909e91333c54347861b094e264c1958e412386429409d822b0d421244504488d932e1b644c5487f9392129c4e643ed8aae0fb2245d033039e0a9c11490a91bf909de13b848b13f21284502448b911a0bec78a868f0c36122c4e4879f1c8206cc07a91f889173c54347861b10fe390409d84a10f4206cc245487f8942272a13bc27710fe20b2446c98d0942264243fc4af094a27c2427c55d0abe027a201c55d1fae100c775484981ee466a418c993093e2642417c22b00b520ae17d87a290430bec3a34813855a0a9404f405181f2014413a4767923a0c043c5473b8e760bec17c87588e771e2c18188828e630bdc4cc46558cc619548f8472f85f2227c17d87a501f20142394c4310ded1c9e89680fc8e3b112407986f90afd1c6e40684ab13251c6638c84b1095627aa38cc831095220aa1ffc11f02322a121e7c1490d9d0f3679d8451086e024a1e4c1a50aa500b61ff811f005a0f341e483cf14ed024e04981788e2b2c3408f8c2e8e131c243d245c18b824032389cf250e230ed40a781a5022d1a8e351837a8e1f17c456d470da26e3c3214fc579053d1c2e0cc91aa8e130c044a24005800a4632381c00520ed1c0600290a08dff00144fd46fd800a25a2355c0050d5509d600282748d3f001434f4649800a1922205c0050815174600285d08b6f00142db45a1800a1682210c00508410c36002830c850b00141424193800a064a1d0c00507411be6002918a8def00148fe43f1800a0fc2379c00517910cf6002833c8de3001470b4047800a011a376c0050ecd1b96002920a8dc3001452d46df800a3c3a1e8c00507a11b7600290c08db7001488546d7800a474a367c00524ed1b2600292708d8b001442446c3800a48f2360c00523411afe00290cc8c4b001431242d3800a0b4a35dc0051f911ae6002922e8d6f001491b46b5800a47da359c0051d751ac6002916a8d3300148e64685800a46f233fc005233118ee002904e8c6f00145724633800a3dc2305c0051ded181e0028ef08bab00146c145c7800a35ca2ddc0051ac5027e002809e8b5300146a9436d86da1e72231c9ef04da118c5054571895e12b44154533895e129c41840c7800a01b47ae900d2242031c0bc450f913224f2260c89d128512fe26f900e891703d40ba4463883634aa230c32717d910b6216845d86020bd43c5442da1aa247204bc09713010fde274926484ef128413b402b80563e621f6c5ab0e5e159a015c02b0cd50f2e17a893c83530dc40d443bf8476182c0434085800a021204ac0951f450c6e1c8831b1e490ea62068e8e872313a402d426d93f215c4506401d800a0c3439d801c835300141bd8f2502aa00720d2c0051d25056e23c8f3a8283001400e413d85ea250204bc2f5125d024e921817a80c70dc422740618636056a01dc00523b100e68bf8594806f2334180887e805b0f2c53a4019872a32fa00bc82f17c22f92002c0050032018c14c80170d72401446140178032025c040802d000a005c01c803700c20c0417d803b06820b9c376900901f609b201dc037039a3fe4226803a80c3006400b802d000a01841a08ff901f60c043784061800a00e41738632805b00640318037090600b41a381cc805b018c2418019012e020401c86b9200a332461283f706863462002c017000a00b407d83be805b00b403186c3006e12045c24005805a001201dc391007600dc5eb806107260e6455c402d8032018c14c8039005a122c17384bf07da0c9c25a85bb08c100b61df871d002e0064031809701f602042d440178032018c04b80170d8604f438e802d010210b200bc063034a005c04986990032018c04b813d010218cc17d863a827b0d1c00c4017802e018c07e813d00c606a435a8bf3097e05020d4c01700c603f41808063003200e433f8ff903521bb2049c0930009079e1808232828300e4173832700c600ec2c885350aaa417209ec6fd00c61b0c00c80391ff20d04173814081270064049813d05aa086c01c803b15b60b4209ed28500c604f40d2c1a50d61028e13f80a2827b04f417d86c9034b12ac016413d80c6005c0f380fe8127018c0d286e50d6604f404941a986820b9a09ec1a500c61acc00c8039006e04f434c82e7090206a2031c063003200dc1a38136831f07547ce4063831e143c03184790b8d018e0c781a508f603e4031418f831e00641d4834317f10ea61d4908b0de504f60d2813c831f118c002413d831e1b9200ccfe70031) (ReplayFast.packedGroup 6 0x15f41b190bb0a6919ce1b583690f55092e562824a8bf7155486f41138226487a125c2ef0495173e1c685348b4710e437b42ef857216446af424b84ee0bbc2c1824b00a2168c6df8d89038216542ce86731bda21322d1c05108f61a0c07a91ca84970bbc13b84810496121c2fb827705de120412584870576160c2ca868f0cca16a416782d1089e07041b2879909f20dc441f424b8b061654347866f0cca07dc2e785a3135a26ac51a83e71f76358412588de8b47168c52884a70f9d168e39c90a50d4e129c2d145cf83ee16a4227845101f603cc41886bb24f10bbe2c7827705de10b42e786831eae03d4897857b057a07040a085fb071a06cc0bd8749083e0dfc92b807300ca3d940c64749871a163c14e8069234a46ea341c8471072190c36242ef8b1e0bbc2418a1505de0fc440885870b2a1a346ab88470906208c34184b506563722177c3f10862163c3a480fb243e1ad416882d5229e0d4c275838d236211dc25a819b1eda3b848dd821105dd1d262c781f7125620c438e857b057a27ac0a083b10e9120c642b882514ee3c5439c868f0fda19bc214471d8b1e1c744188b8a90ab127c25588548fef245425587f6935726ac25389be9203244c253890089b703ec26d45fb9042452c4ab88fd00be161c2fd8256942b1ad41c68a148fdb1fb425588e293a733b47328cd0904323f44e99125045a20824e9ca3f045a274c24f89d492af44c42538956948728f45214a3f947e291239cc5870b2a1a542d5868f0cde358427090a50aae28d4900832b0e7129de53b91468e93212c17d874909561eba38ec71d05a12a461538228950b49b42434a81a5ee11da53bc2fb14eb1f34255874e936726cc94a4a6d836604ba4d9c4a7136524ee3dc84af0e9d2296046893a8ec31d8445984a91149297e1308f5e944f127c41e4819937e12ac40c418ba0d63c140a48717013d054e0a98a27093615f40c54a2782a612724b4c57912d21b7a4a0c7191282289a52ec84b05ea1ffa18cc31903323d4c1684a5b85ea252e4a5895b095a253a4cdc99b134212b44d449ad9382129c4d6499b8952129c4cd4a33833a11da50ac43b08e528262be847294071a6416749cf833a11ba425c84b095612c44d04811939e26a42558810940312ac25487de93bb0764167484b901e12a440b459d9096167452147e193ba1f84459499d81f648c44ce845093fb138c92d49fb86ea1e624fbc4790862018c32481a68eaf1d5c17a82fb0ea927ce34c89f18f320b423abc87106021d5a4f5c431092e127444c84c714fd09d60e9827493d3160c2cd488385ea220a4f3d267067d277625784a70fc9274604c83371829273e257910e939b023c0f78a5e885b0aec6de80eb0df210b24e5c2ff128923f68fa88fd094224324e4c0d501fd1afe35f817a9003138c7f6835122d91a1e34388010956256a4c0c37513010e1e1c3812e933b10dc0a04543845a4a3c7e28542932f0c3424b499180da42ca4c7d2510281263627387989303138c446496d9eca31224b4c0f108a9259e5ba8c4502ca32120bfc7bf02fd259619d82e6826303a409849638a1208c61b9814082ff311469c8d3f199e341c6758d4d02fe08c20dec4790379257e2188476928312b4521493f92ea0bfc46348bb91760bfc4b3493b835a052c7da492f88724832461c23f0a9d22862199050913b1efc18080308ec3129c25688a88b5b02342d64037913a0c0c01b8760913b4a5c3c14899886615fa446c5a90dc921fe5199010906715f423b48318af213ac3cc8450905b16a4228844f06e21922415c4d103361272410c4a1094e2772406c0f7008d1a1e257868685b30afc16c479981e60502238c2ad06910a1e19c81f306921644143828908e11d9e07881408e3703c400247198952129c50a46d781be14a2355c6850d55167642584af10b50fc66de82bb24da0e8421686f707e213a407980eb0bed10b61d0913884ef1b5c216859d006a1c6413b81b301ee05ec0ba814d025e011c92b47198dae1c4c17a893d094e250a389c993094e263236bc6d7097a014438984ab10561c6a389c82110191b5e01a8dbf1b7a03ec36b84a70f460bec4c946d78f3e0bec4c646d388761bda339c68d1aae1a3c33783e71ba23d422fbc2bb1b4636f4299c0d301fd12f629984bd105916763898583006a19cc01a85f7006a167438c46738dae19cc1f686d28daf160c9368d89038235844cb82f9114119ce33989968bef08ec2fb864f0aba157c75a86b307661b5a39cc22f0ac91cbe35986d68b3b08ec32790b50b391c4e4ca803505ea0bec4a287a5057601447ab88328b3b15742af86b3218a027a26dc5a908a112f6299873889270ef42a54489892612dc25e89fc812f01b40bb4035812e00d441b84ab141500d601a8097139e2664195848912920bcc3d480f71b7206cc4ff81751416391409d86a50c36390209ec32b1aae18646e084b5027a3d9a244c035012e273c5068999065603ec02887a905ee487c16a82d111460d940e082bd112213e4023866323621864582413d8276414a04bc097027a09de38d82f50ffa12ac4a14097806a04f404b827706560bd417d87791b7224fc2ce894284ef1d9c6dc8993131e12e482690a7095220c42aa888c827b09dc09e871a885308b41f3413d827a09de01a82770b0e1654347861b065637547bf90a51c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8740e785c5190e30bc2fb8245023a2d620dcc06f00aa035e024800f01ad058e1bc841f06a2418206bc06f163601bc0dc816303aa035c27e824d08fe090467683f5097909066e982411b423344617828302fe3484170921a87eb0fd48308d851a8214f41a891271a9d0fd650d896d1a820a5e29e8d4e849b01bc3a240d7809206e406b806f08fe058c39d8d31161a3f441cc8d47083e48b46b240d780de371415c80ff01ae28920facdc50a6643f20dcc06f1636058c024806f08fe07d415d81b906fa006c1a880ff1b8a09dc51f8b4b20c106e6024806f08fe058c6988b0d05a206e407f827700363f441cc8d651a8d07d60e08163009201bc23f871503ea4adc00d837d037301bc0b181b9009107d613b85831ac21e4c3dc858d0f8506e623f8715185e0b5c6e282b9256e2d143a280d70a4a493c69d8fd1064e0fd47bf4163809201bc5ad874900de2c6c0b1829700922d6c27f806f163a17dc12284e308fe1d1458f8d93032e05fc0fa856103720b445c2857d0aee0af439d85350e0a1a9c6c2849915be1efc1cc8d448373272428b824c82ff023c0dc4163852e01245ad84ff00de2c742fb824509c611fc3a281cd0692375c18c89e7164e2c94843817f05a2058c2bb80770a6a3614022417f81fe272400d80d7225a145c7c3817e8c2f2c9c96d8dd908490a5e0248b5b09fe392c58080a6849b078c39d41b9813206e2053c3e3107101be024806f014e09347618d8905aa049c045800f00a5093608a82c71aee001c23d8cd11a1207fc5a881cf049a0d246908d9105b636f412289d2849b33446d0861713a5029e0248b5b014e01240378d77043a1a741a48327214901be024800f058e01bc7618d8905aa09340c3cb5d022a04a42918c47185e2c34656818704120a5c68481cb1cc233b46e98cd0852f0d047248d211d323342126c06f00922d6c053c6c510720dcc79e4083860a39943088a8d1c462a92037c115058e2d840e981d508f60a5c09b81b700de2c3404180a71a420d1c684820b16922d342d98cd10c2a0b6c18240a796ee0d046d08dd71a1233b456c80a71cba2d22041c1d5036e01bc5bb811512fe0d046d08d0919da0934041429788f62d840ea804909fe13ec5ae81af036e2d8c5b283450b06165434786530a26145c28d829705763b3c3624297848a0a5c362838b013d194e33781e3214e12d424486c5061a006c1b1849907463b5c0ab86531e392d960db806f083e38dc85e4b63868e2d725b0c04916b62d740078b5f88f62c341a381d91a1202b41058115058e09240418b4d19a209c415086050c260c1430bc2df185d020e056820b058e0b5c18286130c2e30bc3028e1b01060a825aec47b026d2d6e007853896b330bc66882df13a514b62968adb071615825a8c69d00a635dc04880c3069240d42b14b4d83ea0a4c0fa809d217a158a5a5c96d0a5d2d2658680e316ed2d1e1fe8080968b0ae48844b4380a6022e047808d0182022a5a0ca7706e61b121f9c5171d9e361c1f947bd8f7a129c3e84b3f906e12bc4fc4b0f906e12244b34b018a72075475f809d01012b465688ad493cf0a544f34ad39f5a3e62568cad107262b4a00cc01907320e5c65e40198032330a56fcadf161e14f45804b3d823e304459bc399072a306253cc0a514f12cd62ab854096671134598c37115c12cbe2d4844f08a22cb61b887988ac7353c68485631a8d2cae2bd8362927715ec27589f08e8b371495b859101a91636215858d127613841b58deb095e0adc3a24b29845a2412593c09d1c612c960ce80cd013a0cfa591d18925112c8629082ec80a3014461e4b1f9b2642f258ec1d516373adc16a4b198dbe1a147df496986ee25a2429c4a9094612c4429483d8cca19bc7dc91b91dfd1f962198ab906a61272316c4a5094620f2259c8a909621f921d2c4b30c5a0e9258bc7e5094a22fa58ac2bf0c861a12589cf6911c71be437248df91be129c4714817902e12944db4827904e3c8c07686de945314dc280498d933e4602256c98d095a129c5144af581be2bd2588c37700092c161b98a0295fb075457e41b183624afa57ec2cf0af60af452cc2310a0d290e5218a3d0942296242dca59094a216a469c8d3094e235a57cce211d8e09aa499c933094e24d257ac3651e6d2bce2ab8b3895cb13846f54ae18d320b4255cc4332422414a4eac48713a92ade25584af0f6d2a661b992148227044c780486989c62e2a084c10910d129de80c850894a3487c1ba86b49077209c41d8f22947f375c6e98f04944f403435d9148942f076478049c1895627022e0c5c11e91238646f84a111c125662ab8a35214a439c4ac8564931b285c2548a449077139c3b348339e4626344134275944e20ea0ccc5771065014613a805080c3066403049538046254a1e0c01b07810c5e18b9220889310d48a7442188921082134c2690a990a1614281da8de7164c37945b7858216da2d0c4390b4106260688188942b491c95d484d8a6e27f2418c38d0f9f120c239474983a63adc7984739a4da1ce2282c5831ac1092e29b8504801f092c3a4889124da073c1538265211e488400782208e93092c0e78d890e910aa603582a88a630d8c2ba85308e93092c39cc2a70e71173e2c7857b0b9e1a6239cc1cf04ca423c0e782211d2a37f47d2808f048d1a9e6958cf70ac634ca341c57b0aee) (ReplayFast.packedGroup 6 0x21c45083c8897b0ae46e2806f003e01442748637111912361db809e805b0f744d2802d0f2d11fe43184a514c5114e39d88a30e76114c3d4418798222cdc0c3445f823e0c12071cb3d01c5114e39d8730884714e41088b4480df007c03782d51d8636244f98423089a0d4c1a889fb06e2228401a841f20c22d6c8aa442380de063e167857d031e007a0c3d029152501be037801f001e061c5978842881741841a381cd04e501be00f806f014a02ee0ec837513e501be00f806f0175080e2be8ec3089e14e410143178ebe127c3ae40bb859e3624028926b0176099418b824702fe0d2205dc2cf13e615ec76180510e720a8c72480bb0a5a3c8c29c43d186e227ca0c7c187089d01be05281d5003e014439c81870a7201bc0c78dc505a2080e207820e831f075402882cd165a477c1bd859106a2418438a827280df107c825896d00dd061e00f816580a21202052c01f00a212041e8406f86e229c44f84057a43a114a022c64b083a287200fc045014a38ec00f805705aa0b3c2bd806f0aee27240958ec31b123644045880903ee14ec0c38d8506a60ecc1dc83bd0242108c01a818f06920c9c6d680cd0a9a009c5a78555042e0594101866919d5063e10f821315b5061e0528057059e15ec0378d89022d029600f805705aa0114167857b00de15dc4e4812b022a3b0c6c48d910116202415e857d054e4aac86983491f12415c1938f25014a0c648218b2507b615541a881870406352a0c3c1f7042e03fc0c782031a0e30b40c38c4484073754529418f989e2fc46628cc7199e30dc26c845f091a293a07fc18f1991015e022801f00de35dc003821d039e015c6fe85c5011e02341a480ff1b0a13a43a2909d15b60cfc2ec82d10a660c9207fc04500ae37f400f8d770b8a16b410e847f0692030c046808f00de073c0e982031c7613a43a28eeb0aa20cfc7b18dbd093603fc28e802704ee2c3a02bc045003e015c03743c989120d062648d4a86330ecc36240a5884a100482186c480af35dc23d821d009a04540e781d3000e07dc16384e90d8a02941bf8057213a17645ac405789d214c41c580570bce102a02bc6b300ad029627483b320861a6c2a8884f047e0cdc2f340a3814a047c60d8c3101462cea052c11f17e101160528b1b014a007c03784e90e8a1d240e78203008a09dc59f420389d20df41a9855100361a6c11f80ff1b790116022801f014a11fc037831903c636141a08203044d0d062898eea8407078c10885270ac505ae41b84b113dd011600f81cf0382029423f806f09d21d143a48319163e107c1a481cd0c2e09cc0b58dbd139203fc2ba801b01a60df479280450da213241014319814a2c6c00f80a503ee0b1c725820d043611fc38a8c2f19a22d2416f85b484e709dc3d442038f7e259a0fac1210d763a420d7c6bb0aa106166c28550824f108c20086f10791029e2118f430d02100429740a580de2d740db81af0d8a213c821883880af36b42a8401f803e015400f80a7024e0454710869d1aee001c02980c30b5a11ec019cd4b239e2ddc6848d4719a2321c0c283eb00ae09c401980a4814f007c29c80a7024f3b0c16a8d89024d029e00f8e211d2e13fc053418f9a023094620818784e23aaa0b2ccc519820e4c664401f82ca007c58d4165803e3b0c16382d51b12061c00f82cf057a01bc29c81210d763c6c34d855d16ba06dc0d7809e803f007c0b2818f1b7a03fc069834520d5063e0b28203003e01bc0db81af1b7a03ac09481f51d7a1aec0c78f1b047a157404f41f584062d7c0b2cb5d003e11fc0fa8a3f1b7a03fc0e680d302ca41aa126caf716062bec1398a7a840f36142898f1a8407007c6de820303ea03fc51f80d320d60d1423f81cd02cb0d0c0ff8164840714e427d801f057601bc36284bd047a2d740db81af013e15741dc854a831f3af42728e910d8e36146f88407076a0f4c6c090610912352a062c0c524c5007e103818f003e11ec58687150a2e082c1018d0919a20d04834924f0e89063e103847b00de04d4075824d031e3af435d8e91019e3c6a126c01f040e2d7a0b5c74f0ea21d0c3a585871bd9007e103806f08f62d740e6801f031e139475e816b06920c646d68e910d8e36147a08df1080e016c1e980cd049905ae103806f1d7a139465a8e911be2016c423401f88f62d740e68207161a321c00f8d09041605963af84a70eb5007e61781811c962ddc00f81d9049216f40b2816b188e14cc5e54511834a153227ec0650069081e103847b0a72075403784e9068e13f4288854d02fe08fa288c5150a2207fc4e48b850a2f1cfc257875a89fb11ec29c81d500de1b1409a82cd097a0b9441c44bd9d221b1c1af850a840f01bc5ae82070a7213a427f874503aa11fc0378349039a36b46eb86171d2207fc6c281e30eb1081e5ae806f196a11fc29c84e9160213fc74886c70e8a361428881e313922a0c141410990ca04243a94201840e400c56582011931081e6598207191d0fd65658ca7072e328a141c7590f520be43c5424d8f7e41844b3874681070b7c04140e38406399418286150b66038c5a9839916a902960528df283ff09340ff820315c5093656b820b1965090612082df05b63032120cf591971049e0938b428033006456841b98c2e0d22037c06f22f9035e0ea853880df01bc23f80d703722c6c0fb82c7000e)) (q (ReplayFast.packedGroup 6 0x21b2053c5770b9e0e347e3895e805b0334128402584ee228a00fc025003e00b405d80f501de35a40538e9507c61aec1ef40bb804a007c05d817b02663a5205dc1b30b89029e0168025003e03d407780fb1b2201546b48e951bfa023c04682ad069205dc02b81d301ae0bbc00f80251bfa023c0468057039e3d8c0e9821d005a0cfc0848a85004e06940c240579d86362419f4025804a00b60b2847a804b007c0128057005a0dcc35a402d805a007c05d8dc50e2a2c3416b82c7014e30bc0fb845f0c2218542e585b31bfe2d240b88c4681770474012801f00ae02bc1be835306a20d54093802d04e602ec830411d805a1c52053c025014e007c02b80af06fa0d4c1aa8127005a07648a4871501774b6c7538d4b092e1efa057c0fb1661029e00f8057005a0b540778963004a007c2ff802d05aa03bc35d82cf0afa3b0c0938d8900ae0df401a835120c20f6496d8ea7092e057c0bb834704523d2405d4057805a009400f812701ae26746d286bb1e56107c0b18057015e073405340af9b8a007c0b6849d0791015e00f802501ae267401680af024e058c0e9873b00ad02be012801f01ae2674093802d1d863c1c0b18057001e1cea02bc41f00ad00b6012811d005a13fc582402d823a007c09380250a720bbc59786b51c0a0d541ab8353005a073c057811f06ae0d5400d9043035e142c15d82e4823f2d6c3de40af8a72007c012811d05de2cbc70286b506aa0d5c1a9802d042207345c2816d059a1274285904316b60d1412089bd094226ba016c11f039a362429c8127005a0a9c10a8343022e09045ad8796805b362401a8539024e0b1c1a482211e92185c83f811707ea02bc5ad802d083a1f4208fc2d51b122cbc0b68173093a14e4869811716b6475208ec01f004a035c29b8025003e035c4ce837906a2049c27f8ec3083e047414183f501462c0c1048760823b007c01280d709fe0b544ce837906aa369435d81cd02da127450840d789b60dfa057cae31a020e5c67d402d9606072c6724025804a00b4271850080af04743d4402d803e049c012802d015e3b0c6e282b903aa03bc5a283f30a2a078c2c88977064e0ccc1a283f7039a015c3d440af803e00b435a80d707b648546c284c903c612246a28b0b185a34bc69c80af023e18ba06bc025003e3fcc35a84e70a0e074c00d802d08a6078c6c2835b07e60e2c1668b8501ae22942688496823b27fc4cc80c50b9100b600f86e3003e107c012824d25b600b47618dc5179e075407786b516020cf40b58b4503e60c3410c848709920d1491181cd0c161efc1f28d07161634e469780ad1dc900b6012801f083e093496d8ff31e7a1ad40e984fb160205ac2438617023a0d241f0836302e64872012c02d003e115c19880cd02c204246e2834107c605c40b98b0d1a62311c6438025024a1cda1a0c01f08ae00b419880cd0d41042601a8277021240342438da707910cc600f86e3003e115c016824d1fa21c543cf84a70f45093620f8d8507fa0f8409cc069084900b600f802d024f03d409c402d8a72007c17786b5024e00b41ed900d1b0a0ecc0f18487006900b60938539003e0bbc35a84eb0036115c016824d04a309dc084424d83c6361428983f30a960b345ad8b85041b35446e187d6805b049c29c801f05de1ad42758d89006a078c6c285130a36152c1108b5b054e0ab41a18073048200b2093c539003e0bbc35a84eb08ae107c96d81270422073c0b5848716b6185c1208203935e129c4e1416b8766410c1f08069109d049e20f82cf1b1215f408e83e106c601a46b7411da5b6107c00d83b11e8a0eac0af90c68213107c23140cd9a62351c1cc8b0c818b27bc20d8a0a817f0aec6d189d1066102ee5bb8d09195a2c34617825108d60422053cd47014b1e7420d87a280ff30a41cc8c1680af42943d3404595d20e4c5754033a14a1d8a00fc01f00a2015c6fe808d00aa0ab405f85a9090211440798b2f089e02441a480cd0186023c4f98fcb06ea3c34019833f1b1208740b58d4b1a8e10640224033803e014402b80551bfa0ab405f85a90902113c1ba8091069203340618e951d86108c003803300df321c08e8c2e80af015c037801f01760314052807f1f5e3b0c1678d8905aa3c1c114840f0d3200d4913844d054a0ab41b8812720c101fe02b80bb003e02940c780a7044e031403780510b5227cc27689cd03fa0aec03f8eea82d709dc0b541fd847e15420c7c35313e5029e02b82ad054a08340e980a50176007c0c789f306a20dc405341279e86049a053c05115b6029c168844d0815063e02b820d168903160e78a908177015c037801f014a13a405d8faf1b121aec062811681af132405187bf1a8903161538eeb0a2a088205dc01f02ca16a422880a5003e01bc4f983530b520b342858eea8147107420c87ae80af007c02b806f01463c1c05d82d5089a080c16740bb80ae063a051c2d5003e14e44fd812080af007c05180bb003e015c051806f09b205941e88f3b05a2107c1e4840f20c1028e02b801f00a205947a687150f7e0d0202bc1fd003e014425e806f01ae14e427485a9040e27cc1b183b3077a01dc28e8539040e16a427784e90902107c02b81e3049a145c16681cd0a1603140ff80a28a3b374c28a86c68a2f1e8c24f87a089b3007c22680f303aa2cb435d841f06f62c340d283512046) (ReplayFast.packedGroup 6 0x1c2c0ba833f2446023c54c8072819b003c010801f019a0b541688f3120d2173c14485e902f5033600780210d6a007c2dd80bb94a203d403f40af881e141a03fc58f10610086007807f001e112c01085770afa003c00f88310d69024e110851b0f9d008615d82bd0af615dc010800f003e03ec90f8a17031e02bc20791b112be12d40cd815f1dc2024c11380bb237502fe20e84dc817741fc0fe82930aa5024e007921f081e0aec01a818f142e3c042bd8577031a042c007921f015e0d945ad90350692068404980bb0cb6197433285ab022628b45798a6a8177354426e4093938629a41f78a6680430084007807f85a203bc00f80758da61ad2010c07500fe0b34007801f0d6a29b4010407f801e007c07d921f236e285c16880af06f60d4c15282ad057a297c312809280eb003c167801f1e0244bc0108a0280af208412a88fc80670da41b58a12804b155c33840218aee15f4418400f801e3b0c01081d51e22007c6e2802505723e542c982850396093a012c00f00fe007a010c00f0572007c08f8ec305de0762007c00f003e0e34570801f001e0e341c7802100ea02ec05f82cd023e14e4702802525b6109485e808f017a0d24193833f1bae2b640ec85c7112e015c38a8032804b0b3405d85390742015c29280cd03fe009205fc01f071a280a05dc0bb059a04742868521044d02ee114851b044100860078021168e02ec16a82d11c960af420783dd06b2050205dc00f00ea008400f858f071e0e3404080bf1406392c16680bb03aa3ac41f140bb859a163c05d89dc817f003c00f858f00ea2b141f88035017e0b3c758821b00ae033205fc01f001e0e3434c40bb859a16ec271857e814f0244040403f9172129c465400f803e01d4010800f007e02ec05382d08177008403a800f007e007c2c7857d0af60af415d820f0f9e14e427f81412476190c1d983ab017e020405d40bf803e163c05f92890bce0d24267824c817f007c4f39267069238f412640bb841e14e427f8e4b07c500fe00f858f059e15f410787cf168214e2007c01f0b1e01d40108ac507e200d401f81cf014e0b442be857b057a1a643e782e5001e2b6c53881ef017625b418c81fc8177019435d81af0175003e00f83f1039e0b940e0858f031a1554007855112da02ee7b286ee801f0fc43218ac507460ecc007915b15a611fa053c58f059a0e8437b80eb0f9d00fe562801f07e200d42c782c705aa0b3c2be857b057a029c3e786c508ee1bd43218d7101e60a941539159244e00fc05d8a71035e4bda01fc1f7042a02fc0d7803e81e708841a481ef04a102fe152821501074bdc07140758106007c1c6807481070084041801f017e03cc29c820f0e3903ce80982cd10d102fe167883304dd02ee1ee806507660ec405f8034810701440108b2f166640c4079801f08622b141f886f700ea24ec01a82cd06c60ecc1d58739010602ec040821500c902ee0f7858f01762c7c0dc40bb8176257c128c19d067d02ee89d83488107163c218822101c60a945404021803e00846e2808301760ae42c98ecf0b8e072e15c8b21139102ee15c84310a4a4422041c01f00420ae46e28f950b8e093c03fc2b912763efa02bc48308ca0d74362403f822a020a010c02100ae107c00f83f1007e0e3403a807f1406074c1bf80350d8a072a03fc01f0436085428985cf059d01d649d8699171500fe010801f07e2015c15382ad00ea107c01f807f158a0dfc27e407f803e0fc42c782a7055a0a940fb841f058e086c29b8215059e0dfc01a857d0af608fc29a87cf022a1b1434184770106066c427403f8042015c00f893b17160af401f906904361b7201fc021003e24ec5c582bd0282163c50483f100ae0a94153823f055a01d40fb8299083e0b1c16a844d049648ec01a8065042a038c00c8555080e1a0c04f83bd02fa0d0c1a3866d008a18a487c82db0bde18541828307209a3c5434a85ab0ad20fac824803f01662aea010c021107100b6241802c8043015c0288e4905060b4415e8297041e09441688dbd083e00d4207807f07fe028c5e28ccd00422c1a02bc0571071029e6bd847280af107c00f80510662015c6de8f31006a029c6c98b270691029e16a82d10d320e3415e88911b7a029c108907f03de0a3403286bb1d69029e16882bd0af615dc6de80510b9e40bc35d89eb014e0d2408b817f0ac1029e053869880af0cc413982bb059a08840f7805704d60ca40388e690691015e198827305760b34110907f00ee08a434c857701e6007c218841f058e14dc1c681ef0a2a00d4239844d0176015c022851116b6061c16e88e680af257c0ce805686630a0c198433d871a083a198c2d1003e10c414b820f081e115214bc2d5003e10c429c84ff08a90a0e13982cd003e1e642bb8431071a11cc107844d203109ce0798729003d094692a8140849f120c37f424d849a0664168424d9af611ba071c58f0df214d2041c019030e0b7c07180828397120c066402d8a7200b20c2c4670b9905ae6a0829719d9024604e8091055d0596640839718f1058e8308e87019901160b18045072a0e6468841639a1e2b9c1cb8d0c80ff01fc54d412789d2047208fc4e3023900b620f837f0059047685786d3028104262748b8a806700cc3b240d78b1e2c8c23b40bb849e02ec1cc839719e633740e58c9e8177093c67a8cdf0396))) (q (q (ReplayFast.packedGroup 6 0x226200fc01f03fe0db41748077054e0aac53b805306ea307434286b110d2120203bc01f05d207fc03b836d04c616441254263859e3d7c37d84870042491c1318a24859f1b0c1ba8a76849714dc0f8824b059e2002174c07703fe0a6451a84ac859f164429b81f1223a0a947f6838f0ac1007e03b81ff0532007a157c685221109a66ee80f70366188c90b41ff86da07fc53b836d13020db400781ff016b02d43b04201a14a45920ffc5371d5907f608e81410afa0e3423b41f58ffe0bfc167417f886211e42c991d0822704ac0894159860221ca09ac3332441039e847922105d1039650a807e80ef0db4090807709ca0dd444640778b3201da05ac2ff1295024683f90ec80ef04842728f0706da003c6d2807715f220e404880b504d209741a383591b4a039423d8483025e0e8435d912b1e362d5c61a851505cd03966d28137019704040bd40b587920d1c23d8137020244fc0bd814b06a90246854812104d63d0478d884f011b06b46a14077824236942728f0706da164403b922901220abc04681fd1fa60ccc83785151e3502361a092271f96154203bca1106da3c1c03b81211b4a13941a080b5011a120a05ac07706da3c1c2728341114a04846d280b500aa0f740da884f0d8e41fc1008760816b3c1c2728341011b07d439a4077824236942728f0706da003c07380770b22107c0658341016a48a41578343244e023436381570aaa145487690df0931032e6d284e503fa0afc87e857f1aba056205ac4e5024202d423d84831f7a37742db40b59e0e13941a0853b026a0154065817f047e1b1c5a7851501ca07fc5d98bc317362e9c05a85f48197350c1a480cb1b5a213c36341359e0e13941a083dd036e014c09a43dd869207d66d681f48683164415f833321fa41bc2bf8515092a152a0fec4e5068215742af8fd303f90db6007836d00220fcc1ca83dd05fe12a444243f5a14a08ca1f9c00f06da0bd417c801107b10fc60078a5a87df21f4253887686db0fc4007836d07e60f74180898d08660fbc70e848e87e7266c1f8c00f05ea0be42cc83d887df03dc6db83eb822629b21eec91f0952249a1ecc875095221f21e8c14d23610f2649790a900ea1684367823904c90e664438920872b4a6c8f0887c87270be448f4379883246fc4a1436d801e29721b3ca7f00fd0d766d6922706910d6e11d826886b3144c23a8f1a86ab019c427828486a7288c34943418d8e3c6c11f809d1fa50cf643584a710cd0cc636f86fc863313a49544307875e027a182c6551f310bbe45884a7117d0b966e9928c85b7212c17c82ce85ab1f64255886a85a3231c25587e6859f280425942cd8af2152a15ec49f0fc50aee42a885a85731fe42558916852f0c341d8849d092e446c0b882939d4e0f7a136c8610956299a075c0eb04d903d607a8140814b15542b340a381460292144c3271ba903d618680f4823f069408f8140850b069424981408507137c08b4273882220f2137c4a713c109563b884ab0e810946115813b0921093e89b9278849b31a41cc851e84531d4425587d0844f12d42aa827a8447155c3eb420f8f3e0db43d241d989d2045a0e9c08f1475073e87583e08397054421f83bd093906e668b8d1f072e2bc20d7ca4d165227620c7c57d165504b6276811f85ca022a089d257025a05ea085c3bd1c7903d61de836281e72bbc68e83971a2903ae0758a4b06ce0dac51640eb86d20dac50c40c59aa20312049c449012629f41db907c819b129c3a540c19a322bb41cb8d128177366c1b140938036024a057c6430281024e1de8a7c81170ecc2a8407fa192126203ac3bb1dc100b6497848d0c4900861a38176803f459451a8842801f003c00f80211d860ae42c9800705d900860078021005a015471081b301ea05ea016c00f003e1ad4016804d225e35d40038634805b003c00f85c51bfa023c04682ad00ea0d22010c00f003e008403f800f003e373c0e98f310b7615dc2bd8809005a04ac0578472805b27241ba85068043003c00f802d004201fe02a869d00a610b40454021801e007c0e79273054e49b444885770af636444048349004243d413592ab164e0aa474a8633071a04ac4e7402d805a0764007802d000e007c10e807f05a218d434c407f803e163c007802d003e0e84166807f02561b14767847280ff003c016801f1aee36441a48dfd011e023403ac3f1067d00b60078d8905aa36445a182cf001e0b5434c85770afa36446c4801f004200b4111834905220cfc1c68a32805b00846c481f7001e0b5416380c11caa489c6fe811502562d62010c2cf001e0b5434c8d911b12007c10b821f0b9e0d241c68295067e023476089ce801f008415c801f001e3e5435a4021801e007c010802d14a207547f985bb225e0b3c50183510aee1f3a016c00f003e1ad400d802d057601d2016c00f0896003c01086b500fe024c29c80bb001e06b40da8021003e006c0168fab144e1b6c2129043013a091a016c539005a03ec19e82d08177003c00f83490d6a375c31a4093804201fc0078347012602ec016806d0d6d02ee00f807f0a72392431a409381f6365c780407f801e007c35a81cf24e60a9c245843b1e0215dc0494021801e1ad400d801f00420aec3694021801e008435a801f0b76294405d81b300fd02ee00780210d6a006c00f85bb019a0d240dc80bb02f6) (ReplayFast.packedGroup 6 0x7bc85e83e303ba1562158c09d056106860aa805703660fd202bc1a100ae0d9478a868f0cca13cc26f8337067f3c5434a85ab044e403c19385551f520d2219bcf150d1e199427c833705920c1a19bc493060f47a487142df829a03a40ba41a180ae0d942c1914500f708cc17a89ac80af055402b807b07e6160c2ca86950b560b7c19b84650692068414c82ad0292159c2aa8306866f0c9c19b8dd5044e1554274846b0a9a01846d742df80ae0b7c1a482990b06165434a85ab0ace155427492270a990b7e02b83271b5a3754044c555251901ee0aa805700f602240bd817500d2053414ac149034a11aa044c07b02aa015c074846f0aaa0a243608349076602241ed4291875e10041ed407b82aa015c14881750e2213bc0aa8057052205d414a8349053204541cc812f1e2a07dc6bb821f04261a5413b925f0b56116403d833f02fa066c96d87c105be159c20e859721c60b2465742df981e327465d82df1c0d0cfe1528813056308fc1d783db0802153a03dcba1170e2edc03d8b9c852b1c2c721833f052a4a32148c15500ae037c07481a505620d2414c842105210ac602b815501d20c9c6ea85551b5a1442148c4ef04ee3c543478695092616ac84990e280af015c1fa40ff8aae11d478a405782aa03fc0ba813b02f601a402f848709de0e6413b925f00ae0d241938b2713ce1c2c212833f07b60a4424a814f095a00f47bf8f150d2a18f4347861b01c6168c1c082b1073a0e7c188836b09aa275224ad0dd02bd015e78a868f0bf2121c14c821700ad03fe07f83f59e2a112c2ab847481ff037c0aa848701fe12541a48327164e376c21283e302e23c547bf868f096a3d5424983f4895b0774110449582aa0e6414c8495042f24bc14e881281ff13bc13b815501d20454243839903ee11ec2568349164e376c4f38137084a0f8c1ed81711b0a009c10b86f90a6a03fc20e8106895b11ec277811502aa121c1cc81f7053248ac24a84ad029604dc10f8213185e33b46688e63188d12b609b8f5b102635dc10f8213048247046438d4b195a135c5be4399872a129c1cc4495946a45ea249c2f50996238203ec07d217a027420088c2892305d49238454891b02cc727448b836a06b41538fab0472027c1d7912122921b24821837c86ab0d5444b4489854e0d2223fce431f5511d634786651f720d9434a85ab0cde3bfc48785648187030c6e5446fa0860502235c84f060d119e2ae855f109e182c0348467248a057a233c06906fa3eca232c4ed0d810c1e2a6854b0e2e0c1a1d4c4cf1c7a4a7a0a9c3b5201e2f6c0a881530751118e2bc83b51e2e3c940b78a7288a7213c8074421876a045a102d0b50d65068619082c3227d055600781a102aa0bd440141558342108a042d187124901060aa80410109068622f800f09de10840d080bd08a60bd4119830b0409114e21081a108be13bc05e830b040a114a05ec4331e2e3c940d481551af202f4042422f88c608ca102cf150d2a16ac347866f0b0635842ab8a3507ce1594102822e88c70bd4231439987320bd494e4463a1ca08ca22fc00f08c620420d0c00f08be0bd417c81a1072a103e25587da8343003c207845f05ea06849568232834313bc210840f08be0bd4153800f076a11947868277096a3c541138697064e0cac32f8349126a068405f446588be0bd4007868688bf103c22f8f150d2a0fb4229445f88420ed44088f0d096a413421ec5551dd5103e007840f05ea10f41198463086606fc82883a308bd10f6210843d08c70bd4343440f801e118c4088f150d1e103c3f64463884210f4408445f9e2a1a3c3378834881f19bc332840f046610a448d4457a016111426544539382206a225cda90465089e6ea82271efd10f687b83be835310cc0d48da6877f0ed4209836506370a0c2794087876a021c1df85790635108e40b84ab08450af658b84ab057910b6216849f094a1fd2216c90d09561fca211c49f10291086277800f0ffe108417a89a10956203a210c0b9038209dc054c58301510ffe27486e485b70bfc3bc40b981720b6c76181f48727253c17f88a885b702e416d435387260bfc17a888485a7003c39e427586021ec209ec48f22b902e605c801f107d02e61ff883903ee3c5434786950d1a186c2d58d571256106c12482a7027a12ac13a86cd0d9610cc4ac88412082434c1a98265045608e47818ea302760c9c24c849d069202e40c9413d854e09241698f150d1a355c34a85ab03ee1c7c3908a1f12b2459482090d306a6415c09e822103e2212a20dc2d30cca106c2558275081e1fba20dc66511ee287c207c4cb15ea402a205c3010f5d0ffe00787fe87fb213c2a6420f8ce6083a1fbc88f22310e4e1c9887487e7425c3ab830321310f7622885b9089d09d64298274877336e461f42e185c20ee2169c49f0c5907560ea82d2811713b40454063886a018a0c6c18d0a71079616081e4879f03c421043c9801e07721dcc27d0bc901862ed806086db1c9c79d436796ae1b3a1acc22b20e50976274888d00363bac35d83b9000a027c1948d4281370d0c1a3809b04ba4a3204dd12902ee05ec06981a5050a026c2a5435584760efc1919283080e0f3a1a0c9811e990ba620390e8859f1aec4cb42638b2610f48e840dd857e05340748d5b01b9092e855823283ff0dd458c40e58866039203bc43306ce)) (q (ReplayFast.packedGroup 6 0xca422a40af8472213c12e406f803600a40568015011a16442778f150d2a0fb4125840300de13442198f0d1e2e06ea014c01b015a00a412483cb03e207dc16b8e2f08fa3424668827103d217b43028e19082d00a653783cb0b8a12041578028802b006c066801b015a005405782010172099411a84e909d604d43764235886245c41d486e4815f006c05680150b06164416c85950d2a0fb412584e900de10cc03b92b31a8501be44e84c90902352a00aca6f1d2a0f2c717833b067229bc87d859104920b5c13382890b02100c446807709a20e9c11a889d002900a6037841f0146351a00dc0ad0052006c14f8591015e3c8492782c10dda07f42fd828c815f0d0c27881b3050e16446ee90a904ca027c201908f0de500a614f80af015a006c0d98161022a09240cf838508f602d40368c87195a2ddc1a18029249a34821c2c0af00360a7c1c2819f836603dc0d89090803702bc00d869f02050576427928c803702bc08180ad053e02e441684750686006c094c59108e1006e2c8801b08920dc421a90f10c86057409484c9033e0bac36783ab0716063a23ac82d0b223774135826500d611d41a484710252112223ac59106660ce43198403048d11c634282ea870b3d2405a42a9836644a407b92a6853f02bc100c4ef03b502be05681f7054e37742c881f121f63ab453782e70382013419c80af0de6092423d82a919a2091c67685050cd102be15380ad14de07c41738327009a164431190fb1bba0a7c13482a9070a080405780ff10ad0e1607b83850771105e1a28c86879707c4379438582821c3c31d41f98b4200b436140ef81de289a056c0ad03f1098e0d68262841f426c94641038fc20bfc34340ad815a003c27781f102060e1410783cb079f43ec0f885931c5e442422d833b058206da107c483041d087610e838e875303f42244385815a040c1c2838f83e20f2a1c2c0ad09de0e14085c2a7011a10c40f885931c5e442422d833905821a1408581fd071a1aec0c68473079e17540da92be870b040c277821d886243ec0f885931c5e442422d833b05821a146ce81fd071a024c71e818c820713bc87d81f1054e164c1c18ddd05ce188c22d8103036e3d2413280af048e0ea40fe41b7828207f41c6818d1c7a175432181b500d6105a081c4ef054e3774134837f03e2116c2c98623070643ec081810b2152099404f824716ae07f2085c14103fa0e340c6923b02164bda081c2a71bba09a40f8845b0b26188c1c1800f017208740a0810303fa04bc1c681b7032648ea134c38308f218e41c2838f013d04c634282ec815b02b41348131001e13bc24082a708d73eac14a8085051343ec9108e2e84d304c400782690902083e10783011295083e20f84ef06fe083c0518d2a84d302b4277859103e238bc193845b0ba630fc1bd83510d5d04c6056826900da0a2415387350366461423d83331eba05dc0988465a4460a5e14b81408513087c10e8f4884d302b427782a7011a1cd419c83330b2207c43118269051242a413282a9048d0a2623d81b3219d09a62c8873506660ce407b81b104d20aa479b837b0df2091c1a882cf04ca4bdc0c641b181ee06c2056c00f051202b406682af8902018c127c1f1055d0846274888c815b0a2416b80b90422087487d80ad049d0aa64278318849f003c06640ad801e0a9c0fb824909de1204127889d0992333c6838b0b04e202b46cc82a085130a242c881f121f6188c15480af108d0aa614481f10b22188c87d82a71bba114c15492ad10ad0aa618c884f05520d861f08140851320e405c82110b22188c87d82a71bba055c2c8828908ca0d8403b4465a55a2172144c591054e377418c8555109e06dc144847088c738141ed44538866190c47143e181160dc41d9825f07c103363438301156e03343a6444b80da48fc7ae43f5909e00321cfc3f902f50e760a683248397072c09643998766050218dc71b028109ce0a6851082a73c9c2bc815283430b7c2374155801e015a09ed12107661ad200ed0ff00390216036848b2481015e13981a100ae09cc1f982a7027a05540368f490382021214ac0630d6102162c185951ac21a3c225866509f20d9424f8fb3010909ce02b8155036609cc07b8dbb257e160c097859500a61a3c15386650692390c13281c1000a0d9427c427384e6252c052827380ae05540d991850732051e0368177054e11fc244405780ae051c0d0c13d1f1612a43bd82fb123d051e0aa80571092015c4a580a585ea266a02bc147027a09cc0aa8057035a06d424f81a1010b021417a919280af051c2c185950d2a16ac139805702aa13bc14a80bd06360c9c1a486c105320294821431b9baa3dfc2aa889d208619fc084429580ae05540a385830b2a1a542d5813d04e613bc14a8349053215ac20e8276852b0c9c6ea8555052a1c2c078811e852b2c9c6ed8633251909ce0a383f483df155c7a88b3504e61a920a3c05702aa03dc0d9912902ea01a40f7814705be0a520a3c1ef00ae05542c180f7036605d42ca868f0cca44a418d8147008d0c6e277849106ca177418d41ef80ae055407b81b30b06112424381ef06ca124479b91f283df16543478665228a13e411982f511c90686231845280af055402b81a1035a06d40f7833789d211aa0f7c15500ae06cc0d081ad036a0d1c277812d06fa0fcc27782b1013e) (q (ReplayFast.packedGroup 6 0x53c4064015801e013401880cd009a026c18386eb0136013400a894b01fe0764119409b809a00c400a8301013623f478a868f0cca132c80584450f6a127c3db409b809a00c43758301002a026c3b684a70ee1026e18081c901361edc78a868f0cca115a04dc015094e12a43d585831e2a358434787bb0cca0ed414184f4809b0134018809b015202b424f80b18f020c0c43e40ad90f60c0c3bf40a985fe0c0418b409b809a00c400a809b0152235c24f88d481530c043b7849f0ee1026e87d8031009a026c05480b10862005405640b18062013404d80a9002a22747bf8327043202b607f8233025a0ffa054cf150d1e0a1c148889d1efe0c9c10c409b809a00c48a983010f5a102c25187c4809b10cc018801509de01340ef85831e2a1a3c33280a90172026c1df824b016a1f24148840f10f902a6018804d1e2a1a3c2198015016202a414880ac816300c40268433002a03fc125828d076a3c5c240911b231e0a4a056c3d9060601d63c084a90ef50136018801509de013403a809b1e2a1a3c33283bf015a095418080b0815b3c54347866f08660a4411981bf20a20e8c41a409b817a45a203ac04d0062005403a828d015a05a4180809a82d303fc3b940ad9e2a1a3c2198291013703fc1194075809a00c4037c4810529013600a84ef00de3c54347866f0c36199400a86eb086600c40548291009a026c03a80ad085208ca056c0f10dd605040d283bd022d01d627781dd114a3ca40df8f3704660d948d8807509e604ec409856f06220c9c1a481b50e0235f40f68220815302a418088d709522342054c77109521daa026c0150dd6229401885830099026e49a84a91261013621984ef090230fc1bd870d06ca1344056809d081a08fc3954031801e01340188103009a00c40b38f150d1e00c400a84ef009a077c05c843301360bfc14882d481373c54347866f09de026c6ac80bd045602a20b3c2bd05fe200a05ac2d505fe02c63f584ab11ad01360268031108e3c5434786650b0607dc00a80b109e21a1c05a81c902ce094c25788fe82cf129c28c40b59072358427a917d09be1082058c1f7002a43ec78a868f0c3618242fc86650d0e20e441180b104a612bc47f81c90996059c27a816922fa137c4178f02816320e478a868d1aae1a3c3328583094e12ac42287f10c8a07242aa8d6109ea12fc8be404d89de005412e8031009a200c78a868f01620ccc10c8291085902c678a868f0c3607dc21688250522132c2be80b104a605a42308e4681633c543468d570956127c1008850809b3c54347866f09de005412e8031009a026c6ac822b03ba02e405e80a987ce08ca04dcf150d1e19943ff83bf046606fc0768028809b005487d804c80df077405c404d9e2a1a3c21982910cca07dc495841b077e01346ee807f1ea606fc3fb404d9e2a1a542d58299146a15ac48a841d11e500ce1d788c2806300c400a80331e2a1a3c02688fd060e199417f900b09960bbc22291da809b1bac78a868f0cca160c01980310366005427780b5009a0fbc46981c50f9213d411984df00b6403c096846720fe2592026cf150d1e19942c181b3002a0bfc19e81c92016132c6b084f5088a22dc26f833e80670aa4018c5830062005478a868f00660e0c27884ef008e0c1c50888fd0cca06cc265900b0392037c1b28d6114da0e1c8bd804d06760ac404f4047870601bc074814103ba00b4156804680df06cc53681330226077406e4033836600c40b08015006623f408a847b00de438c78a868f0996037c099406f9e2a1a5c32f868d1aae1a542d58583094e127c8f58a3110fe12ec3918725083a3dfc05f82810ad602c46fb4033806207dc00a86eb00663c5434b865f0d1a355c34a85ab0d1e191c2c1806f11fe23c44848ded06d610ac22382c911ad01be25388fb0dd21b9c47488ed1c8a12e425d841d065e0cb405f8de90ad500ce0188583002a00cc054806f01fe16440f8809b046502a678a868d1aae1a3c2fc86650b0606cc0e484cb2016358427a80df088a137c0bd805f04ae0964115829900b61cd451b8f4f148900ce78a868d1aae1a3c332894b0d420724805836b006602a4507820183e2080206ec383125e0a7410b809f008f01340f88220806300540d9858301ee36e478a868f0d1a19946ab80470062212440680dd000a0e1c1b283271b5a45142798f7f0986241c48a40318366011c78a868f01ee36e4424880d086e0e1c148832700623dfa023c1b301ee05d48948db909de3cdc0a785dd1e1a16b4023807285231994265913520150a362188f250396053c0a042878cca132c80580df06ca40c4794425d93ee36e41e480b883b30ed40ec423582a6121a100c55b1c8902b62ca868f0cca4514805823281370c646d38fb3052204e2037c4ef06ca451411981cb06f900a62198453057e2c4a00dc557046500560078015054e006c0378029015a0a642c880b5146a092c20186cf035a112a037c01b002a0a9c0148583053201bc51a824a80df0a6404d85550cf900a600d80cd0036005415384ef0052076c05c806f01fe092a037c4e9046900a6056801b002a0a9c14c85911e2a28d434a824b0b5613a42b385551dd63614295401589de0054014806f016a02be0ed8f4880df005400d8029011a13bc037843103b609941358f49215208ac057824b026a155c338834906ca) (ReplayFast.packedGroup 6 0x4a00ac6fb1bb9004e00a80eb0026010c0158979024a067c03c40eb805604940218015036e03ac37591d481d7010c0158125036e06cc0098015221a475401f806d1eba071c06f80eb094e278c49b85af0c1a138432b81bf14d103ae4ec80eb0b5e18342708657149a06fe27c83651f6506de8c280f7002600542778539018a107c93f8bc5059232a20b4cd5d248d049600a8049002a00ac021801309de4554421802921c2190c29c81db02520d0c23a402b8056049400a80b8824b00ac0218125002a06cc0098f1302d24754375803f0536069c2b3867b0bf2132c4bd8258834f475488685550aae1ccc1da835d0a9d05a600a8139922e129c482412580560054024402b802a004c0158043055244ca066c539193500ae057801300860aa406680150026049415c8f130d1645e414d802a819b004c02182a9002a4554421843302720332092c8cb09561fa2021c015024a004c440818500f200540218125002622040c2816909520a544aa4169802a44ca092c12502d20054092818500860bf400a84a904520a543d941258086069c009801511961d9427785391146107424f8d47118a107c14e8055217a2c340928c86834f004c00a88cb008613bc45e84b90a72228c6a5841d0b5a35e46a340438086120a0b4c01505fa1ef2057c59105b1010e009801509de12040b48185032e010c254849f034e44cc4aa80af12e5069e2548431002a0bf40e387b300ee04e43eb4043802a05a4021819792920bf43d44043802a004c277853903be05a40c28481032e1e1c46d8043038a01545664197893e12a400a82fd038e08a43e587b300ee0a343eb418592f20bf43e841698902004c2778015119605a424f88c5095212ac45687e9015f0a7449786cf015d05a646588a3083a1d94440848109de14e40ef886f039232a420f8ef9159a0494626849f217a0a744624145828a22cc25088be828b127c25388b0826b15cc0a2853e82630a046fb411980d6027a085c1cf083d03ae4b0852913b1037624180eb06fe031420f8d2a8197031420f8bc280df04d4133406385ce0d24847816f04cd01362648a53083e03142408d448027013400a806300de01248ea910d021624bc14e80cb013e0ce400940cb801e36bc0da8069029e032a009c1f1042e0a741a48013036a109406e8e8d02de0f7a085d1d501cf07c4717833b01ce02d60f8845b0b2214d46c2810b0169039e81a840d080e02d62e9849680df018c026801502d202d48aa806f054e0a247d5406fa2aa01bc2778119052a13bc0f8800f0792074c073411983e2003c152829501cf10c407383f90ba21b941c68363217643a2073c593089204c205ac06302d20134007801509de039c1148185016a08741e540b58b260054899917909de441c12281dd05721a2c0e480b5045a2e6408c8be2830b12041b685ad032e37f40e640e78dd601bc2c9821702fe01b47d58f790d0a039a0bfc00f0107077410b85930dd607c411082951d2a35f46fe817702f6023c0a785d1010505a60268015034e210c8b186eb09de05a40c2817f018a0e3c0e0872c834f45dc5344185830a3d341a886c282ff003c0ee83c103e205fc1108dfd1eca038a0bfc1f1125e0ab415283431026189400982e882d310cc2408c3f03761c3479d87e5223616b46fe852309a23a9c0e6840d041a1ea2031c04d002a018c277800f23aa44340248085025b1bac096837d0135018e00a804d00c5042e20484d080c713bc0f8859105da15f4031810b02730ffc274838d076604e2085c1f10b220bb42be9163108605a41c7810b079505a627490fb022e0ef41ff406383e2164427482ed0afa188c0078481089e114410880fd0d76018c1a891630e1a14d488d855d09a104e61b88362823f3cdc07881a501e903fe1d9912081bb0ec435c40b992f201e62538960809b01e400a804d09de02e2041c11f028207f41c68082817b0a9c0f8845b0b26188c4b28e2f09e23d240db86f2817307c4007910d0092475402380dd079e1bca03cc079002a0134277859103e2188c049804923aa06cc036829702f501e602680b9002a04540fb82d70612184c2f1800f0b2207c4311847b017a045427784af0092129c0d98979122e01e40e483c9189502f651c89f912c2291c482841d0392127c52086f90972162439684270d7a293205cc4ef002a024e20f837f08f6024a04dcfb3056204e46d3409381d603146954077883a1cb2026c04d0136005405c80ed01fd013603b8015022a07dc16b83090c2237ec04d80bd054e01346ee81f705ae107c062859103e243ec134862302ae024c2648a531996340c13881e8812710cc0498ab8817b005404d80bd0b2207c431180ff8052455205ec09b002a031420f859103e243ec05e862312ca056c0ab80a880ef005404d8076819b10cc78b83b50b5a35e43774077834e01dc8aa40b9813602e205ec11503ee0b5c18486111bf607c487d896502fe294c2648ccb21f2377c68d8dad19cd02e600a884280ef16440f890fb09d2259403b40b589c2072421990510d160e8c15a822d09ee1512056cf17201e016c79285ad03361c0a054c43300fd026e27780f7013606c40d982a7230a05d46a1873506660ce4923809f08aa3d1c1bd922306ae17c4167840d025e0a1491082651aea001c924409b81ee2124026c449049d00c607b81b302ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec0da804f00c614046d2810102c62e14014c0290f51018e00984e30b2202140d6804d036a005401580af14220d141a3817f05ce01fc0f9851500c605bc04f83bb12e100ae036924100da06d41a282eb058200ac0858a26809b004c2718085009a03dc918888c809b004c0428071016212041a080bf09920a5420f804d1a8a028c01bc41d010500c6916810f0281004e0388013006200dc25380bc8063004c038803105520212070c4830b2600540388da501c213fc0a08f2b071a11ca070c41f203a007c57c80c51786329c58182c904122202042c08500e20382081cdb50a5103860818048810b021403880e10866289458a81f5108503ae6a1834900de0ce408c40e58a2a0b8c10740e180e20382058c0b102b103860b39154817f22745294085810a004c2ce807100261a7c01840bd927e299a01bc145149500c601b8030810b01c40098085127e22ec25c8f150d2a16ac072808d817e10746694085802609b2038c0150022004c0388085017a36e40468940817b0614046c071002a02f40098071010a27dc2ce4085820a004c042808d095203aa042c0130b0602140708557011a1c2420e8f770b2903860f387d2810b0054038812d01c20212096c013025a0232082c0150022004c08280ca82d3164c3114105802a01c40098a6723ba004c15384ab10c23eac14480e1854e3d2414a83e106361a145618f21068a3d7205acf49003d028600f910c80e3005400880710142004c4a040718142005403880b501ee06c415381b30e6a36ec199816907723d1c1bd86bb24460d5c2f88f0d0baa16440f88534816b004c41f80a180e20054050806d054e06cc39a8f5d02ee0ccc07484648143004c2ce859103e243ec311845300260aea038c015002201c2046c9750f9a0c04533407180e2005400982a7011a02847178327019637547bf8555016a2272065ca2d0952299a050c015054e12042358071802a0284038847d020a06140e8801f01c2032a0c2c013107d01c60508015030a0744859801f090201341b685ad00e1061605084810b520f72050c2af002a0a9c1248011020a11f40fb801305ae3f045d981f11c5e2e7c19d827103d217b430282a11c3202847ff417f868a08620acc185119500c601888cc81070c0c0ac402985b61d6200ac0150052020c2608083002a00a4253850f00260054014819f01cb272c44f4083802a23d401488a31292070c0cb8013141a282c253808313f100a60728029002a004c503402981ca00a20abc96924b500a6009801502ae251418087a5094e27d4254802913d9055e00a80e500262832058c0b105fe0c043af4145916a0bfc4ae40eb81d62542096c4ab14ea0c04403412585023bea023c4e50a6e496a00ac013002a07dc02382ff024a02c44ba88d7025a0a6c17f81f71e2a28d434a82330b5615ac44d84190aaa010c1c9412d82ce0aa41834125802a011c20e82ff03ee004c092819f05fe23bc469412591de2362066c827003d011e00a8013008e06145338979122e070c14d80830092475437581b313c6069c2b3867b0bf2182412c897b0a51029e06f817a81070a6c04180c5108615ac894867b00be17e412c4047802a004c20e84a7014e011c024910d23aa24144b086eb0536070c2b5867b0bf246a411581af09ca016a023c015083a12a40968433008e004c05380cd053615ac33d85f90c120514899812512a9051614d81c323520964115805f1ab244a4421868b06ee1b5c22a40cd8572049447c40a783ee14e40ef8919212a0a6c65480a70199011e0098031008e1ecc17e8954825b127c0fb885912e60bf415487ca810707dc0eb8826808f07dc0ab403192fa0bf43ea40158026005401888cb118e21f443580470fc21d840a286eb112a3c543468d5709c602444648f2f0872020a048cf150d1e19bc30d817e8107089c056805b064e0242023c19f119500c600a808300620394009897506021f3412e8047148500c60728083002a004c52a85850b2a1a3c337861b12ea0c043e6891321f627840188a430b3a25040968a6502ff429c2ab84b50a8500c60098029109220fa014c1f10b22188c009817f006200a20bfc80d0575020e00a801301ca299a01fcf23003d00560098083095200fc253841d002a05fc45a87e1028a49a437581b306ba05143b08f150d2a16ac271805b0aca155c45b417f82fe067e0eb801f06ee29da0bfc01304ba00da00ac013010612a401f84a7083a00544578f1509721a5405f85ab19a5005600a8013010612a401f817f03ae007a0bfc08302ae00560098083093e12a401f84a7006e0b4446088b511560054894843300fe3884300880c807f233401f88ad02af0ddc0eb8a7681070394041412586ee0ee205fcf150d2e197c7bf8fc3017d039e2198377187d03960f884e30b2214dc311898f2491020e20e8013010625f478a86950b5615942aa8557046602a627484a9229a403c4a84083802602a424f84ab094e12a40f88965010609a40734083802603ac07283010e9e1f1c04187b881cf28f4023c0470b390396009915b149605fc43040a98026039c253859103e2188c0548a3d0b3a1c64525812d0f0a2922054c1f112ca43ec09280e501524af40ab880d07d5049615d880d1441039e00984a901d60abc51e859d025a039a075c2751459010e272900e80570dcc3424013801e) (ReplayFast.packedGroup 6 0x178c2d88953194901165548f6b1525005e00b8045020200f40878a92808b0414564403d87d2378c7008388802f395c05580030046068c00b85e31ca2389c5f58be71cd62fa201ac4090366027c0d5819b004205d403980e912c6118a00cc00b03660a9c15684091026066c09b80211d3e3b32005c1b3022a0a9c15681f7080a204c0ce819b0042002c7a280d1007a04dc01a821500e200f4943824d0032061c3448044806b06cc202881301a200f409b819b02ea03a40108f45054e0ab40058073054a03ac07a811b006a4a1c032411ba0fe013c2a381a0806b1014409819b033a0c8c15381b3055a008400580d102ea03a407580f503e200d207ac03d001e077411240d183661014409819b033a05d40108f45054e0ab4005800f02fa04540b081f7000a034407a821f1aee04ac284811b1a3233246128c411d32329a08dccad048202865be841d0142265207ac16103661014409817d033a066c0108f4501a204540fb80f5020a043c5478a8b150e04660fd8df91bc5043e0878a9f154e2a8c6f182e10bc5043e0708de3156a3a64559410595aa2bac54b8e99155503d60d9840510260a9c0b0817d033a066c156802100163d140ba80e901a2045407a8ac904362c1a07ac1610202086c07a4101958e2b045448aa1091a2ac207ac225079203ae36f850081a30454109821501a103960708de281a32c1c0688de3157d03462f18e1315de2a6c55680d11db103862f085d70bc6384c06885eb0286116405fc485099102c60da809e80e300140588071017e0bd44c584a91325035e29b8f3e817f01c44f784a9141502f60d9814680e302c4002807104ee00d405a857113f2282c255849f106e28140d980f71fe901c60388005016202f417a8712817b207c038c00f0162213403840b5800a1174002899905e61ea2058c00f1286003c4a48005123a0be4439827705f6003c3bc84ab0ffa02c4253893c8163004429b84e324b62122057c19d0c65029e15381d10169028e09f832b2111028648e81c911b9026e1de86491e6d01c604d800500e1026e17f800511050216002891c80e3266445182f11291015644990791101014e195879a809f121c1214015802a01544de401580260052026c6b306410056473848700e22622009c013010620744e18153002a239c007892d094e26bc0278053009a029a00ac9c3002a00ce25389ae802b004c00a8083103a0ed48a48eeb080201b41b880330d6242f4007839e8027020c40e83b50025005600a83770405020e25589c280fb0da459c8fa709f101c64e3822d0aae26644e1841d0aca155c33d86790c3619bc6ab92011ec246442b784b5096e26d418990f3137901be03685a70ece2c42031c00f1259015624f89c280a70d941bb89c50392402c335860f0a522624255849f009e207437089bc809f017c1b2837707ae26644e2841d0ae647bc4e3822b1d6501364e188e7036a06b4026805f1c12013c1b283771332271420e81c90e5a47bc4e3822b02b9013e79b849f137901364738989138606cc0da81ad0f2e013c1e68179248e11541bb8d7d1332271402689c700fa167a027c1b501be05b402789c506ee042c1f1404f93860724294860d0cb2127c4de8433093a0ed421489c6809b072415a84e10276491c94784f70c3900ce6dc8433187e0d944e180f703663fd44cc9129230a0f5c1bb8f0d138a10740d5840d0ae6027401989c6806f1dd4116879a80570014328402985e2270a00ac3b50096004e0a991210135001e9498774800b003c0158013002a00a400284e3010a140c37980070b2629b435583a1071a3ccc2e18037024e0d9c1718734805301c4014901900e2005404280130056001427185930d5610ec1c6923b1e6600dc202804d0d9e0ef406b8734806f37740cd8261004100a6009802b010a001400a84ff1b7202841b98f49068604a2002c015002600140158593010a138c280802922e207fc31380e08053138c4fe922d0896120c0a086b904c5001600a80710056004c04284e300a6406402a8063083e00dc002848322e22c0c080814117860e3409181e30051001600a8085002600ac03880532032018c27185930cc200140788141071a48ec08e806f125e047c02786cf010614d4318903504ce05cc1a4408383e6423c85a81f880df164c03789650a6a057c2038279109e0f0a037c1f3033218fc6ca819301c900de05880a3006e0312031c06d201a448408583fb011e0aac0da80c701d64904078836080a7004c042801509c600ac27f805322e207fc08080e080a716fc22583471e91013621d923b08ee1014267402b802602142c884e3009a11ec01581b300a640742808801000e04da029c02b0026021400a807100c638840298e4d066606cc271826b00de05ec6ba84ff040e03a407a8c9480a71cd4155805280c70214026847b0dc600aa027c14106620e2c1db818e8057013423d80130b22021400a80710056107c027806300aa058c0e6802880c701c402a8015010a004c02685910056013c20f847b02c20b5c0318343039a028c63e8d01184a2c0c1058e510006046a031c01500260214026859100562844027847b02c2018c0a581e5227d018e1a4841f05ae1b3c0e682e707ca028c28d851518fa34646128b031a92180c0558e51050200246fb404f8026021400a80710b22138c026802b083e)) (q (ReplayFast.packedGroup 6 0x152037c06f05e60bec007880a80df001440e8301001e1fea030c00507e61e1c2f9879680b708dc19a8322809f165400285870eed0126069817101f900f600289a9001e256c17a8a46805325e401488ca807720ac264403589c201b48d184110269009e1da832b004e155413d854f096a08ac6e08e532385008e0028023001e252c0528048806300140aa4023800a00d40118031049200ec0e5803d028100ee0248155009e00ec03089aa809f0124007855700f500ee02780230062092401a8049046a003c02d803b012226b2027c0350092003c17a80230062092411a89330656013c15b823300cb08b40374061804600d40188249046a0194195804913d2009c35280610c3604fa02bc00500ae0fda024c049001e02e202dc927094e2482024c035009200c41248023221a08d42364049806a012488680730e66013c02d4073806208b415a807300dd0126024920680df155c187834f0c4215b4037406194ca129c5244049806a008c0188249221a08d4024846d00621ccc116807f0cea18848e1806080ff1ccc2368429006101ce1958061800a080a02dc005002501260118035221a00f40d2900f00b6008c01a910d0062092411a80ce8077260c2538984806b003c18391d505ea00144ab4031800a01240188023007600d40a9806d1f6600f406d863b001e0b1201dc023009200c401091d502aa290a01ac03502aa080c2c5873300c211b4195803b02763904310806f8d5a3d42030c02302a200ee1018023009200c4036809704f205e40d981ad01be0184037809d05463a3c7d58f49076208ac11b81c1007611b405c8103238501be0c98607229100d601180490062008401a89aa80cb09bc4eb4061804606b40da80490062126c7aa83ad08fa0d1c1a2809f04820a2c7d5405d9f560d1c04b4035804601240188021240e003c4d940318092008c47e8139046a00c400288df02aa161c480832b009e00d459a841105ea2a6435a88d2809f010c2aa80268093443400283f1133501161869183028100f60a784411e4900d648a84a7120500c647484a711d5009e2c5832b0b361a9430d91c304a23902011c049000a117a010c021004613fc890900d07f642f403680231eba025c06981410b4e008427f9121012e40341fd80811f561094030834880473d241a38f5d012e034c36f8a588043008c03681d5245a0084013883b24d61b041a2844a804f48b40a080271eba034c04b4027804e0d1c7d54027804226447c081ad036a48b40a081d5004608ac12d8027013a0a2c1478ad9005e0f14037830d029e43fc03f84b502d200c4241856280630f4c28084df07e6233c6f28892805f10948a44027848e0d14360402395fa008c0138f5d012e034c0178231024100be27f80ff0281009e1a381b5035a3d247d584ff04724484378900c80471394036922d24b600849208347036a06b47d5884f07ea18ac8e44021836600c200cc58b0145005e002873c80170bfc491400985e20be44b54003917a0bd443c40018012087c005821500020a9415681b300e2078425a8003002e00646dc8625025e03a40718555209a475200cca6d01ee11ea00bcc75157a0e5c63e4009836601c40f080010006059455f8c87042635dc095834318a231345ee8b950b4a319a001c00300310006152800b0002087c1098003001210345c988130b1e15d488d84c88013000410f81e10012084c6bb811502c232b46688017043e0d0c69040179a8e060c08c4009801e0a9c03881e10002087c109800907ca35dc08a81610256044c00b896306860b9c41487c1004202cc050841d193a3244383827d1bed005e15282a7001601c410f8003001207841098017029e0d0c17384c91b72255c010c36f0699005e6bb81b3002e04ac0ba4017836604cc01380e901ee361c1ab80170a060dfa00bd043090e013c1a182e7236a09040b5898680130ab40d981e1043e35dc10982a7001e204c0ce819b12ca00840ba807301d204ac4b182411a8e028465640039aee087c15282ad03c2002c153803480030d0c03881e1022a05840fb801707ca10242068009005e02ac01e81830346395c2f185df0002000c0118e130c820a0476c8045185500f6004802f002e103420481b300e20784005811502c206e4060812f01ee11ec22c80650302302c1cb8c088013005c206840907ca06cc152807103c2002c153811502c204bc09b860301ee11ec22c800916122bfc57580d100ba0a040b88a791bed002630180b3007a06046f185e30bbe384c08681110012190407082dd0371038613f8281159e0854079403d952a2a74547805d0261005e0d982a5055a01c40f0800b022a058415381f70356027c0be819b003204dc301847b08b2005c01e806501a202cc6f185df01c22a540928a8e81c3178c709811101c20b7455340d195d62a5c55581891ed62b74185823e80cb07dc72b80ab0006008c0d185e30bbe384c33b8045181604946114045872e2f9c10d8c1e807b06e401e8e570156000c0d185e3008a384c1cb8ed91841011661580e1188500f65848a9d01ca2aba00bc1b3054a0ab404f8137035611ec22c81e100160a9c0cd802100e60f6c0ba80e9003205f408a816103ee499c37c811706161b041a583730792005c10a8045007a019454b8f6b1555019672b8023195101160228e5700ca008c65040659bc6) (ReplayFast.packedGroup 6 0xd9411591ef00fb003c4b9406780ca01e402c91a307be298c03e8fb100ce08f4041809e80cf016403280792346298c7d883df00fa020c033809f0af6157c2a6407d80b236bc0a68fca80f3104426691750aca10f4531406580b217042438065047a01f42aa9043001a3bac03c83d501061bc40748dae810706b4865407980b2372c03c407d80b215942088dcb07b60ecc1d780798d661b02032c059011602242b284111b960f6c1d7872e80c719ec27783c900b201b401a8a630476225c04582990cfe159c78f855504e50166002915500b20bd42114059801e200a02ac035090d01461b58070808b08e491482668067037c063402981ee1afa004c00f03ee011400482f70052010c1548032808b00a4018800905f200a403c403380120be401491328013003c004802901090026004802985fe00a2004c1f7001e011420e80090066001403185830b2a1a4434a868d046616ac6ab808d0972000c21c8f2f09520d4a019c1f7000a003c02b892d00530b1c0fb80050052001417882fd0f2e00cc17881f7000a0144154881c80a301440fb8005095600a2029cdb90045002600481f7093e0112024c49f0171011600280b91385002602282f9001e0022022c005137a0bfc0078924806f001417f82f5111500be00488c48017016443b4009800a02844de400380160024001400b800a002c444402b8026001e3e8800709521eca003c22900561f5401782230fae003c01a8487000e00dc182402b805e1f5c0078043045200843ba848701a20ad40328053005500be114809d0f66003c01187d1093e1f2c1da804906e20112015c0050f2d0056007801380260bcc17d8054802700bc180811500c2005429b8013005501ce0028082805f00bc0028871022a005402a853700dd00be08a80a2805b36e4039802f005a003c0bc806d1b72001407080e322c501ce0088072805b00b407881410862113c1a8858f08e500b606c844d01e200bc05d802d012e471403e40bb834a08ec4a38205064500b6078814101b21134017843101e200b42c786f9071a02ea016c27900b600b2071c15501a5036607d80f10df200141628b8a80fb01b4085900c805f00bc0b681711b720014072807d069100be2188455005e0d5c1a883750892003c2288db9000a03648a8895f03362e2c3518151063a38f453880e304c903662188455005e0d5c1a883750892003c22880051b7245444af819b17161a8c0a88e3d031a29c204ec4a90fa100be21884551b720014017809d06f603640e8807281b309ac132816f03d502766dc80e4805f3d741a38f5d01d205040a780d91f5606d4084824721b2027401740e9829a0502072c2a700e5038e153853881c310cc79b85dd0939037600289c481b71074038400b800a002c4da40d18f360014068878881a7018400880168103020400780d11e72034c002806100221da2069c6090c3619bc069822d027e008c254849f000a05543c6878f001e1e4c219804303224802069c0050956092429d80d10e86121c3c440d185ea003c02140c1865636c2059c0b30fbe128c3f140b3894a12c4453400d8aba003202cc00523c900c6002803100b225d4059801110f902ce856897880b305544bc403192f200c400288d7124e02cc11980c100ea0164067c32b00c9030606080b381663af429b8394806300c44ba40c1804608cc46b84870ffe28d414d884d10f902ce05a91af0166201405a84b1129d02ce059894f016b0ddc01140b38b060f1c05a80b30d8d02e60028394816b02d400f84ff06ca253c2c1894306f20e6c1c081071fc502d64a784e50b06152c059c5550072250a055c4331e6e3ecc20981711e4900ae015805480eb00144c2800f126a0bd44f1404f800a26f2021c787009e1e0c03a80a300861d52052c55709a501267d984331e6e0124792404f89de01ba021c779009e1a542d5884d0efa02942aa801b008612843bf40a58aca10743c040a383ee0182048c005119e024411940a185e225ca048c2f1138d01ee00289c680e7003c030c07300c1019e359831e806b155c01a4063800a018a02ac11500ce0152039c11500ab003c02a4067801e01cc033897d109a008a033c06700e7003c0394067801e01ec033913312f208d485c407b801e01ec039c073095225e203dc07b000a003c496893912f2127c013897280f70014007892d12720cac15b8067046647ec2708557069d019e0079133054e001403d81b500ce0d240bb807d9c86099a03dc00f012224e40078979022a00444be82a700f601f411984e10aae01dc36a81c11e9201ca03ed041112e193c0e0806d0aaa01f40394091801e25e408a8011000a24b42c5832b012201ec20e849f0a8225cc2aa86d91dd64a3406e82390b4206ea048c00f002225f41198005125a0cac4bc82a70b163d442ab86a9214616ac1158fab236601ca03fc0050fa2123c0078780802b001403f801513860014180800f124d0206007806f800a055439e401580fe12a425580230102005425584a900de29440ab8072802b008c03f84a909560204009c49f095612a4002806f134a26f44e28015001e004c0368055138e434c0e0807700f5020603f8005060201bc0aa82d3000a29440ab891e80ff00143c880230f2e05543c984a909561e340ab874280f702d44a44073800a45044aa4055800a0fcc912800507e6))) (q (q (ReplayFast.packedGroup 6 0x5440174055887e00ba025c441005d00fe21c802e8063127c018402d806200fc016849f005d00b627483b50866021c056802d0b1e27aa01fc03109d2127c01783b5072210cc34d8f25015a163c0ca40198002019400c803e808312a4030403f800a018a013c02700b202040118377009600042198f3501be155c00e80f9104e023c0e080410aca19ec30482cb000a0acc01f40418866104454c806a804f003c00580590102009c01180410002155c00184e100e2015479b815b06ca15cc2798f4b083a198c1d1807b1aae3c342c48f2c80ab0164011808101be03b4039808b00aa0502039c0590102009c011800f00820004047800300e2072403b8f9900ce19ac30782cb056601ca020c433010e3c9402081a8804f02340018005007e020402c802700020cac2c581ee807f00fc02b406b8c923cd202ac3b11ef20dc4786806b1af2485201fc4ab007d005e15a82b300a9000e0018016800f000c0034073800601ca048c0030125023e0019132811b000c345408b80060ae2044c0030189021600191568103000c421407f800626d203ec00313b501ee0018a5680f3000c47c406f800628aa033c00310bd0196001893880c7000c49640618006232a02fc003122d015e00189c280ab000c4c4404f8006239a024c0031159011e001890a808b000c46d403f80062072000c023000600fc53491770002010e0078021230a002a000c03f0006003c048800300f6000c534800f00860b5c24f802f0016008c0008848808700fc021800314d2008c24f84a9005e039c5174043807e000c00a8053000d00fe0019178803b000c00e4039a1fe00ba01bc433005d00ce274808f013208f41fe4003800a000a015c497005d007e829802e802f456c00b826c803b00540034017801e037400b80cb046a27944be82b51232033c0138a6a802f032c007800b000a002405e88cc802701b4017808302a2016c13c8097013e0d141d68094801701bc01540038046005c001884d001e000c00580170046007c0e88013003a2974424807f01021e5200ec01305ea010c4248a5c8017005c0018037001e002c2c3807105ea00c42ca86950b56107400b84e5000615942aa8f1b01ae005c007800b0b0e01c417a80310b2a1a542d5841d0006007c0e885650aaa3c6c36380130086139429b9255213a192483f803314b9002e0118017000621340018017001e139401f81d114ba263400e84b5209a155478d8285208a03c48d84003801e002c2c1801700e2165434a868d0b56355c01c8045045e0bd405c8009011a12d425c916f000610e47be8f2f0fba12c41a94045802e003c01c82330b0616543468d570d2a16ac00580710172023425b84b9096a00bc00184391efa3cbc3ff4039801e01c401c86908017003c2c180710016165434a85ab045e45d401cc41d0171002e0078017008e002c01c8377015601240174039801e0d4c00b8061019a13942c1800900e200e42aa86c71e36011472c909d225213fc04d80b2801700240054047801e129c05c4017801e055400b815500ae017c02a804f0046011c000802f05ea055424f89be800344a407b8db9036608d479b85dd1e1a0004592834880bf015402f88490045017e0aa883e80ab01540aa8057809e0bd440c4055809e003c0aa805701a60bd405e89bf0952268a027c155001e24a42c380710b2a1a542d58031083a1a442b282330aaa02a2023c00f00ad011688082e4806b0adc06740338b5248c479a83d1028100be0178059000a0554019800f002600d43c789b9014e01144dd8557136e129c84289a7136206f4424404582aa26e44db899f006f011c011403585ea00cc007800502aa25bc0078031004621344a64033801200dc007887a805f458c0178a610066016401084870066298c2ab8059005e2984010891113be001400c89bc806700bc530803309ca001400789bd12e628a48384033805e02d4530402f805e199401989df006a013c1b284f309f2137c0e0804506b62442027c0350066277c02c804f122201b480688970192042a027c071006a00cc4ef802f0bf2199402c804509f20dac0068a41243e25cc265801301be001c53691290186017c02c86b30d82062c045835912e500d601989df00b201545314033805e19bc02c803314c610a401a8910806700bc30d86090cca016403880331222011427c836506d6290490f89730996001400980df137a001c9018e40808b072403e4033806601f40e081c700c62312019c05900da013c27a84f912e6137c1b28529008a00ca031c05900da434a027c4f906ca04f2017c67b00b200bc02780352242403453184110aca022411c80c7073203c4011404f80c6277c3528911001e25cc15a8065009e033c060808914c501964ef8973122201641158005002626f400391c30c3e17f4839802300be44a2017c06313be0d94032822b005e244403e900b0cc6001430c91c3137900be032822b0cf601e403189df00b200d48a48a63076615240338f490d6a0a9c017406780b245241d9806d06ca070435d84f90cc6186403389bd056e0cac751831512e604ec077817880cf16441ff80d5220901961b2867b00b20194488806d006a099c53182990112159a032c06313be1a940528a630112030402740638cf60164031806500ce017c03683d71222121c042808b0aa219fc1ce81a4810b) (ReplayFast.packedGroup 4 0x2124003402d8026121c011800f0059002e00780530015006e0098487010e006a017c0db00bd0096009805f004a12a403c401b80b2006c3b391b0804b004c2438005009e017c00f802101b612dc0a6858b084e1554237401f80b2007a010c02102ea007407b8022804306cc00e401f8026121c010801f00e6011c03d840d0599008638b8325064615ec950401f8026121c00d801f02ee05d4360867f02820c9401c804b05be02bc2d6807b000e02dc2a480d508d2073200fc1ad0161006e02a806b00f5004e00d80130036016403280250036016402d8279007e00843598405003e0242012c01b00b20c842be802e8037127c00d849f001201841538021000601340218fab000200f41158051004900be02d827900f600bc0c9840502ee1acc86d8322807f00fc031802e809b08ec0368fab06860d52010c02100b201f4026840500cb01ec02a804b0281013602c805b04f2027c02686b3010615f42bd82c30646097c03d86bb0a0d018e0318065013d0086010808680fb01640238039005e0d7c0a0404780b20202022c07f008e04fc03e401980320112043c49f0037128c037401980360062015c037005501c620a8070805f12640174081893600ba03dc49d005d01de1da802e80e70eec017406b877a00ba032c4c5005d018e263802e80b3)) (q (ReplayFast.packedGroup 3 0x3c0048005001a000400c8017004600dc0098c3f06ee000c27083c706ca0584326844309e62b943318619008a10bc2b9802f01b601c40e483a51ef50026013801b003a0044004401d804e006c0448023006e004c61f836500063d1c2b980010d7600dc009802b16ae00ea00dc04300450036006801a8013002402080488037004c01b8077007601dc0154015894a019a009c0271b720072005c0270046003c0058013090e139400d884d03ae3c8a005c02d00260b1c0ee8039003e0094016800b010a000c0108023029202fc00981c9090e0cdc006803300d200a42408caa800f0054003402d805a00e600d8022800f) (q (ReplayFast.packedGroup 2 0x8c0098007010a001400780310002127c02b8667094a1a94033861b1c82470c09d822b00ba021a000c0050012008c0098007010a127c02b805f006a199c00a84a300021a94037861b05e239048e18061027608ac4268daf0006057426581ad22290026003800b093e01d2003c0270012008c00380230016) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31197 : (runProg 6 (evenMask 217) (s31197,get4 s31197 0) p31197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h69 h75 h81 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u51 := (R u115 Z2613 115)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s31197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4942,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R (R Z5680 u100 100) u112 112),Z976,Z976⟩,⟨(R u71 Z2013 71),(R Z7241 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3545⟩,⟨⟨(R u7 Z312 7),(R Z5086 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z6743,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7481 u52 52),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3830⟩,⟨⟨(R Z490 u66 66),Z5271,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u28 Z1410 28),(R Z6870 u44 44),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7723 u44 44),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z4330⟩,⟨⟨(R u7 Z710 7),(R Z5419 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z7046 u75 75),Z1765,Z1765⟩,Z3018,(R Z4792 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4968,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1017 u92 92),Z5726,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7277 u75 75),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3596⟩,⟨⟨Z334,(R Z5134 u100 100),Z334,Z334⟩,⟨(R Z1203 u32 32),Z6765,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7547,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3880⟩,⟨⟨(R u28 Z558 28),Z5317,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6893,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u115 Z2655 115),(R (R Z7792 u44 44) u52 52),(R u115 Z2655 115),(R u115 Z2655 115)⟩,(R Z4527 u112 112)⟩,⟨⟨Z758,(R Z5457 u112 112),Z758,Z758⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7105 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3318,(R Z4841 u100 100)⟩⟩,⟨⟨⟨Z160,Z5008,Z160,Z160⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5766 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u121 Z2128 121),(R Z7388 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3661⟩,⟨⟨(R u71 Z366 71),Z5166,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z6793,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2420 63),(R Z7608 u44 44),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z4026⟩,⟨⟨Z620,(R Z5355 u100 100),Z620,Z620⟩,⟨(R u96 Z1640 96),Z6927,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7838 u44 44) u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4734⟩,⟨⟨Z864,(R Z5490 u112 112),Z864,Z864⟩,⟨(R Z1920 u69 69),Z7157,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3384,(R Z4869 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5045 u124 124),Z268,Z268⟩,⟨Z1114,(R Z5826 u124 124),Z1114,Z1114⟩,⟨(R Z2212 u44 44),Z7453,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3763⟩,⟨⟨Z452,Z5214,Z452,Z452⟩,⟨Z1358,Z6834,Z1358,Z1358⟩,⟨(R u57 Z2512 57),Z7668,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4150⟩,⟨⟨Z652,(R Z5380 u124 124),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z6988 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2875 u120 120) u127 127),Z4762⟩,⟨⟨Z917,(R Z5566 u112 112),Z917,Z917⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7202 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3470,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4948,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z984 28),(R (R Z5689 u100 100) u112 112),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2021 71),(R Z7258 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3564⟩,⟨⟨(R u7 Z317 7),Z5093,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z6750 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2299 46),(R Z7485 u44 44),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3839⟩,⟨⟨Z503,(R Z5278 u112 112),Z503,Z503⟩,⟨(R (R u28 Z1419 28) u32 32),Z6877,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7728 u44 44) u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z4362 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5429 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u51 51),(R Z7052 u75 75),(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u63 (R u57 Z3030 57) 63),Z4799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1022 u92 92),(R Z5734 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2083,(R (R Z7285 u52 52) u75 75),Z2083,Z2083⟩,Z3611⟩,⟨⟨(R u7 Z338 7),(R Z5141 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,Z6772,Z1220,Z1220⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7559 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3884⟩,⟨⟨Z585,Z5321,Z585,Z585⟩,⟨Z1565,(R Z6897 u44 44),Z1565,Z1565⟩,⟨(R u115 Z2659 115),Z7802,(R u115 Z2659 115),(R u115 Z2659 115)⟩,(R Z4582 u124 124)⟩,⟨⟨(R Z784 u32 32),(R Z5466 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1897,Z7117,Z1897,Z1897⟩,Z3328,(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5014 u112 112),Z164,Z164⟩,⟨Z1076,Z5775,Z1076,Z1076⟩,⟨Z2166,Z7396,Z2166,Z2166⟩,Z3713⟩,⟨⟨(R u71 Z370 71),(R Z5174 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1302 28),Z6801,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7623 u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z4062⟩,⟨⟨Z628,(R (R Z5361 u100 100) u124 124),Z628,Z628⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6942 u44 44),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2764,(R Z7845 u44 44),Z2764,Z2764⟩,Z4740⟩,⟨⟨Z882,(R Z5522 u100 100),Z882,Z882⟩,⟨Z1925,(R Z7167 u44 44),Z1925,Z1925⟩,Z3390,Z4879⟩⟩,⟨⟨⟨Z288,Z5064,Z288,Z288⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5848 u112 112) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2221,Z7461,Z2221,Z2221⟩,Z3780⟩,⟨⟨Z467,Z5225,Z467,Z467⟩,⟨(R Z1389 u92 92),Z6849,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7681,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z4215⟩,⟨⟨(R u46 Z659 46),Z5386,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1724,Z7017,Z1724,Z1724⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),Z4769⟩,⟨⟨(R Z942 u51 51),(R Z5655 u100 100),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u7 Z1984 7),(R Z7209 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3498,(R Z4919 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4956,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z5709,Z1000,Z1000⟩,⟨Z2030,(R Z7265 u75 75),Z2030,Z2030⟩,Z3581⟩,⟨⟨(R u71 Z322 71),Z5098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z6756 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,(R Z7499 u52 52),Z2334,Z2334⟩,Z3860⟩,⟨⟨Z518,(R Z5290 u124 124),Z518,Z518⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6884 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u115 Z2644 115),Z7777,(R u115 Z2644 115),(R u115 Z2644 115)⟩,(R Z4470 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5446 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),Z7077,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 (R u115 Z3059 115) 121),(R Z4806 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4995 u100 100) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5753,Z1046,Z1046⟩,⟨(R u121 Z2112 121),(R (R Z7289 u44 44) u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3642⟩,⟨⟨(R u7 Z342 7),Z5149,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6779,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7583,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3974⟩,⟨⟨(R Z594 u75 75),Z5329,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1574 u32 32),(R Z6906 u75 75),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u115 Z2663 115),(R (R Z7813 u44 44) u52 52),(R u115 Z2663 115),(R u115 Z2663 115)⟩,(R Z4622 u112 112)⟩,⟨⟨Z795,Z5473,Z795,Z795⟩,⟨Z1902,Z7123,Z1902,Z1902⟩,Z3353,Z4853⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z5021,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1088,Z5790,Z1088,Z1088⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7421 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3738⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6810,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z7628 u44 44) u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z4086⟩,⟨⟨Z635,Z5367,Z635,Z635⟩,⟨(R u65 Z1689 65),Z6971,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4749 u124 124)⟩,⟨⟨Z903,(R Z5535 u112 112),Z903,Z903⟩,⟨(R u46 Z1942 46),(R Z7191 u75 75),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3427,(R (R Z4887 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5073,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1135 7),Z6719,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2238 u75 75),Z7467,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3805⟩,⟨⟨Z473,(R (R Z5251 u100 100) u112 112),Z473,Z473⟩,⟨(R u28 Z1396 28),Z6855,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2570,(R Z7701 u44 44),Z2570,Z2570⟩,(R Z4266 u100 100)⟩,⟨⟨Z683,Z5393,Z683,Z683⟩,⟨Z1743,Z7028,Z1743,Z1743⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4777 u112 112)⟩,⟨⟨(R u115 Z952 115),(R Z5664 u100 100),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u7 Z1992 7),(R (R Z7223 u44 44) u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3505,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4960,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z5715 u124 124),Z1008,Z1008⟩,⟨(R u56 Z2042 56),(R Z7273 u75 75),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3589⟩,⟨⟨(R u71 Z330 71),(R Z5128 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z6760 u44 44) u75 75),Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7518 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3864⟩,⟨⟨(R u28 Z549 28),(R Z5301 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1485,Z6888,Z1485,Z1485⟩,⟨(R u115 Z2648 115),(R Z7787 u44 44),(R u115 Z2648 115),(R u115 Z2648 115)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5452 u100 100) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z7083,Z1831,Z1831⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4814 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5759 u124 124),Z1053,Z1053⟩,⟨(R u121 Z2121 121),Z7332,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3649⟩,⟨⟨(R u71 Z362 71),(R Z5155 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),Z6786,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2407 63),(R Z7601 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R Z4002 u100 100)⟩,⟨⟨(R Z598 u92 92),(R Z5338 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1584 96),(R Z6912 u75 75),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7827 u44 44),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,(R Z4658 u112 112)⟩,⟨⟨(R Z806 u112 112),Z5482,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1909,Z7145,Z1909,Z1909⟩,Z3372,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5817 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2189,Z7436,Z2189,Z2189⟩,Z3757⟩,⟨⟨(R u65 Z430 65),Z5202,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1344 28),(R Z6816 u52 52),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2463,Z7638,Z2463,Z2463⟩,(R Z4114 u124 124)⟩,⟨⟨(R Z647 u69 69),Z5374,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1698 65),Z6981,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4756 u100 100)⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5549 u124 124),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z1963,(R (R Z7198 u44 44) u75 75),Z1963,Z1963⟩,Z3445,Z4904⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5079,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z6726,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2272,(R Z7472 u52 52),Z2272,Z2272⟩,Z3826⟩,⟨⟨Z482,(R Z5266 u124 124),Z482,Z482⟩,⟨(R u28 Z1403 28),(R Z6861 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7713,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4286 u112 112)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5401 u112 112) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7033 u44 44),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u121 Z2961 121),(R Z4787 u100 100)⟩,⟨⟨Z971,(R (R Z5670 u100 100) u124 124),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z7231 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3528,(R Z4935 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4944,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z978 28),(R Z5683 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2016 71),(R Z7243 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3546⟩,⟨⟨(R u7 Z314 7),(R Z5090 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z6744 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7482,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3833⟩,⟨⟨(R Z491 u66 66),Z5273,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1414 28),(R Z6874 u44 44),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7724,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z4334⟩,⟨⟨(R u7 Z713 7),Z5421,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z7048 u75 75),Z1787,Z1787⟩,(R u63 (R u57 Z3019 57) 63),Z4793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4969,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1018 u92 92),Z5728,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7278 u75 75),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3606⟩,⟨⟨(R u7 Z335 7),(R (R Z5136 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),Z6766,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7548 u44 44),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3881⟩,⟨⟨(R u28 Z560 28),Z5318,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6894,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u115 Z2656 115),(R Z7793 u44 44),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z4557⟩,⟨⟨(R Z779 u32 32),Z5458,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,Z7107,Z1871,Z1871⟩,Z3321,(R (R Z4842 u100 100) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5010 u124 124),Z161,Z161⟩,⟨(R Z1073 u69 69),(R Z5768 u112 112),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2136,Z7391,Z2136,Z2136⟩,Z3663⟩,⟨⟨(R u71 Z367 71),Z5168,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z6794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2423,Z7613,Z2423,Z2423⟩,(R Z4042 u124 124)⟩,⟨⟨Z621,(R (R Z5356 u100 100) u112 112),Z621,Z621⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6928 u44 44),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7841,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4736⟩,⟨⟨Z875,(R (R Z5492 u112 112) u124 124),Z875,Z875⟩,⟨(R Z1921 u69 69),(R Z7163 u44 44),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3385,Z4870⟩⟩,⟨⟨⟨Z269,(R Z5052 u124 124),Z269,Z269⟩,⟨(R Z1123 u94 94),(R Z5833 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2216,Z7454,Z2216,Z2216⟩,Z3775⟩,⟨⟨Z453,(R Z5215 u112 112),Z453,Z453⟩,⟨Z1378,(R Z6835 u44 44),Z1378,Z1378⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7672,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,(R Z4162 u112 112)⟩,⟨⟨Z653,Z5382,Z653,Z653⟩,⟨Z1706,Z6991,Z1706,Z1706⟩,(R u56 Z2888 56),Z4764⟩,⟨⟨Z938,(R (R Z5570 u112 112) u124 124),Z938,Z938⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7203 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3471,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4950 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z987 28),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),(R Z7260 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3566⟩,⟨⟨(R u71 Z319 71),Z5094,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z6751 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2304 46),(R Z7486 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3854⟩,⟨⟨Z514,(R Z5283 u124 124),Z514,Z514⟩,⟨Z1447,(R Z6878 u44 44),Z1447,Z1447⟩,⟨(R u115 Z2640 115),(R Z7729 u44 44),(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z4382⟩,⟨⟨(R u7 Z720 7),(R Z5443 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u115 Z1803 115),(R Z7064 u44 44),(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4991 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5736 u112 112) u124 124),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z7286 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),Z5142,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1222 96),Z6774,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7561 u44 44),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3885⟩,⟨⟨Z587,Z5323,Z587,Z587⟩,⟨(R u63 Z1566 63),Z6898,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 Z2660 115),(R Z7808 u44 44),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4590⟩,⟨⟨Z785,Z5467,Z785,Z785⟩,⟨Z1898,Z7119,Z1898,Z1898⟩,Z3335,Z4849⟩⟩,⟨⟨⟨Z166,Z5015,Z166,Z166⟩,⟨Z1077,(R Z5777 u124 124),Z1077,Z1077⟩,⟨Z2171,(R Z7407 u44 44),Z2171,Z2171⟩,Z3716⟩,⟨⟨Z386,(R (R Z5176 u112 112) u124 124),Z386,Z386⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6802 u44 44),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2449 u112 112),Z7624,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z4077⟩,⟨⟨Z629,Z5363,Z629,Z629⟩,⟨Z1659,Z6945,Z1659,Z1659⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7849 u44 44) u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4741⟩,⟨⟨Z885,(R Z5524 u100 100),Z885,Z885⟩,⟨Z1928,(R (R Z7168 u44 44) u52 52),Z1928,Z1928⟩,Z3422,(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5066 u112 112),Z289,Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5858 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2223,Z7463,Z2223,Z2223⟩,Z3783⟩,⟨⟨Z469,(R Z5228 u112 112),Z469,Z469⟩,⟨(R (R Z1390 u75 75) u92 92),Z6851,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7682 u44 44),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,(R Z4246 u124 124)⟩,⟨⟨Z663,(R Z5388 u124 124),Z663,Z663⟩,⟨Z1726,Z7021,Z1726,Z1726⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4773⟩,⟨⟨(R Z943 u51 51),(R (R Z5656 u100 100) u112 112),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1986 7),(R Z7210 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3500,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4957,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1002,(R Z5710 u112 112),Z1002,Z1002⟩,⟨Z2035,(R Z7266 u75 75),Z2035,Z2035⟩,Z3583⟩,⟨⟨(R u71 Z327 71),(R Z5100 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z6757 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,Z7507,Z2336,Z2336⟩,Z3861⟩,⟨⟨Z519,(R Z5292 u112 112),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z6885,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u115 Z2645 115),(R Z7778 u44 44),(R u115 Z2645 115),(R u115 Z2645 115)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u71 Z733 71),(R (R Z5447 u100 100) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z7078 u44 44),Z1819,Z1819⟩,(R u121 Z3060 121),Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4996 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z5754 u112 112),Z1047,Z1047⟩,⟨(R u121 Z2115 121),(R (R Z7290 u52 52) u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3644⟩,⟨⟨(R u7 Z343 7),(R Z5150 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z6780,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2370 46),(R Z7584 u44 44),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3978⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z5330,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u96 Z1580 96),(R Z6909 u75 75),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u115 Z2664 115),(R Z7814 u44 44),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4634⟩,⟨⟨(R u96 Z796 96),(R Z5474 u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1903,(R Z7124 u44 44),Z1903,Z1903⟩,Z3355,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z5029 u112 112),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5794 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2186 u122 122),Z7423,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3739⟩,⟨⟨(R u65 Z418 65),Z5198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6811,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2453 u127 127),(R Z7632 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,(R Z4094 u112 112)⟩,⟨⟨Z641,Z5369,Z641,Z641⟩,⟨(R u65 Z1692 65),Z6974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2771 u125 125),Z4751⟩,⟨⟨Z905,Z5543,Z905,Z905⟩,⟨Z1951,(R Z7194 u75 75),Z1951,Z1951⟩,Z3428,Z4890⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5076 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1137 7),Z6720,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2239 u75 75),Z7469,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3806⟩,⟨⟨Z476,(R Z5254 u100 100),Z476,Z476⟩,⟨(R u28 Z1397 28),Z6857,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7705,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4274⟩,⟨⟨Z689,(R Z5395 u124 124),Z689,Z689⟩,⟨Z1744,Z7030,Z1744,Z1744⟩,(R u121 Z2955 121),Z4780⟩,⟨⟨(R u115 Z961 115),(R (R Z5665 u100 100) u112 112),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u7 Z1993 7),(R Z7224 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3506,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4962,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5717,Z1009,Z1009⟩,⟨(R u56 Z2044 56),(R (R Z7274 u44 44) u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3591⟩,⟨⟨(R u71 Z331 71),(R Z5130 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1195 56),(R (R Z6762 u52 52) u75 75),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7520 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z551,Z5313,Z551,Z551⟩,⟨Z1487,Z6889,Z1487,Z1487⟩,⟨(R u115 Z2649 115),Z7788,(R u115 Z2649 115),(R u115 Z2649 115)⟩,(R Z4498 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5454,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7091 u44 44),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R Z5761 u112 112),Z1058,Z1058⟩,⟨(R u121 Z2123 121),(R Z7349 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3651⟩,⟨⟨(R u71 Z363 71),Z5159,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z6788,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2409 63),(R Z7603 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4014⟩,⟨⟨Z599,(R Z5352 u100 100),Z599,Z599⟩,⟨(R u96 Z1585 96),(R (R Z6913 u44 44) u75 75),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2719,(R (R Z7828 u44 44) u52 52),Z2719,Z2719⟩,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u1 Z814 1),Z5484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z7149,Z1911,Z1911⟩,Z3373,Z4864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5036 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5819 u112 112),Z1103,Z1103⟩,⟨Z2200,Z7437,Z2200,Z2200⟩,Z3759⟩,⟨⟨(R u65 Z431 65),(R Z5206 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1346 28),Z6818,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u46 Z2469 46),(R Z7639 u44 44),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z4126⟩,⟨⟨(R Z649 u69 69),(R Z5375 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1700 65),Z6983,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 (R u56 Z2834 56) 63),Z4758⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5557 u124 124),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7199 u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3447,Z4905⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5080,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z6727 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7473,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3827⟩,⟨⟨Z485,Z5268,Z485,Z485⟩,⟨(R u28 Z1404 28),(R Z6865 u44 44),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2590,(R Z7714 u44 44),Z2590,Z2590⟩,Z4298⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5404,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7034 u52 52),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u121 Z2962 121),Z4788⟩,⟨⟨(R u28 Z972 28),(R Z5672 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2007 71),(R Z7237 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3530,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4945 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z981 28),(R (R Z5685 u100 100) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2018 71),(R (R Z7244 u44 44) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3547⟩,⟨⟨(R u7 Z315 7),Z5091,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z6746 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R Z7483 u44 44),Z2295,Z2295⟩,Z3835⟩,⟨⟨(R Z492 u66 66),(R Z5275 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R (R u28 Z1415 28) u32 32),Z6875,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2610 u122 122),Z7726,(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4342 u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5424 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u51 51),(R (R Z7049 u44 44) u75 75),(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u57 Z3021 57),Z4795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4971,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1020 u92 92),(R Z5730 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z7283 u44 44) u75 75),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3609⟩,⟨⟨(R u7 Z336 7),Z5138,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1213 96),Z6767,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7550 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3882⟩,⟨⟨(R u28 Z563 28),Z5319,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6895,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u115 Z2657 115),(R Z7799 u44 44),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z4559⟩,⟨⟨(R Z781 u32 32),(R Z5462 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1893,Z7111,Z1893,Z1893⟩,Z3322,(R Z4843 u100 100)⟩⟩,⟨⟨⟨Z162,Z5012,Z162,Z162⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5770 u112 112),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u46 Z2154 46),(R Z7392 u44 44),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3670⟩,⟨⟨(R u71 Z368 71),(R Z5170 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u81 81),Z6795,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2438,(R Z7614 u44 44),Z2438,Z2438⟩,Z4050⟩,⟨⟨Z625,(R Z5357 u100 100),Z625,Z625⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6935,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7843 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4737⟩,⟨⟨Z877,(R Z5497 u124 124),Z877,Z877⟩,⟨(R Z1923 u69 69),(R Z7165 u52 52),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3386,(R Z4876 u112 112)⟩⟩,⟨⟨⟨Z270,Z5058,Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5839 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2217,Z7456,Z2217,Z2217⟩,Z3776⟩,⟨⟨Z456,Z5218,Z456,Z456⟩,⟨Z1385,(R Z6837 u52 52),Z1385,Z1385⟩,⟨(R u121 Z2538 121),(R Z7678 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4182 u124 124)⟩,⟨⟨Z654,(R Z5383 u112 112),Z654,Z654⟩,⟨Z1712,Z7011,Z1712,Z1712⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4766 u124 124)⟩,⟨⟨(R Z940 u51 51),(R Z5575 u124 124),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1977,(R Z7206 u75 75),Z1977,Z1977⟩,Z3472,(R Z4914 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4954 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z997,(R (R Z5696 u100 100) u124 124),Z997,Z997⟩,⟨(R u71 Z2023 71),(R (R Z7261 u44 44) u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3568⟩,⟨⟨(R u71 Z320 71),(R Z5095 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z6752 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7492,Z2310,Z2310⟩,Z3858⟩,⟨⟨Z515,(R Z5285 u112 112),Z515,Z515⟩,⟨Z1461,(R (R Z6879 u44 44) u52 52),Z1461,Z1461⟩,⟨(R u115 Z2642 115),Z7769,(R u115 Z2642 115),(R u115 Z2642 115)⟩,(R Z4394 u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z5444 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u115 Z1805 115),Z7074,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u57 Z3034 57),Z4802⟩⟩,⟨⟨⟨Z88,(R Z4992 u100 100),Z88,Z88⟩,⟨Z1032,(R Z5741 u124 124),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R (R Z7287 u44 44) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3620⟩,⟨⟨(R u7 Z340 7),(R Z5146 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1225 96),(R Z6777 u52 52),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z7562 u44 44) u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3886⟩,⟨⟨Z590,(R Z5325 u124 124),Z590,Z590⟩,⟨(R u63 Z1568 63),(R Z6899 u52 52),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 Z2661 115),(R Z7810 u52 52),(R u115 Z2661 115),(R u115 Z2661 115)⟩,(R Z4594 u112 112)⟩,⟨⟨(R u96 Z787 96),Z5469,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1899,Z7120,Z1899,Z1899⟩,Z3337,Z4851⟩⟩,⟨⟨⟨Z184,Z5017,Z184,Z184⟩,⟨Z1079,(R Z5784 u124 124),Z1079,Z1079⟩,⟨Z2177,(R Z7409 u52 52),Z2177,Z2177⟩,Z3719⟩,⟨⟨Z387,(R Z5181 u124 124),Z387,Z387⟩,⟨Z1322,(R Z6804 u52 52),Z1322,Z1322⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7625 u52 52),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z4079⟩,⟨⟨Z631,Z5365,Z631,Z631⟩,⟨(R u1 Z1663 1),Z6954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7850 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4744 u112 112)⟩,⟨⟨Z887,(R (R Z5525 u100 100) u112 112),Z887,Z887⟩,⟨Z1931,(R Z7170 u52 52),Z1931,Z1931⟩,Z3424,(R Z4883 u112 112)⟩⟩,⟨⟨⟨Z293,Z5069,Z293,Z293⟩,⟨Z1129,Z6713,Z1129,Z1129⟩,⟨Z2226,(R Z7464 u44 44),Z2226,Z2226⟩,Z3801⟩,⟨⟨Z470,(R Z5248 u100 100),Z470,Z470⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z6852 u44 44),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u121 Z2550 121),(R (R Z7683 u44 44) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4254⟩,⟨⟨Z679,(R Z5390 u112 112),Z679,Z679⟩,⟨Z1729,Z7022,Z1729,Z1729⟩,(R u57 Z2939 57),Z4774⟩,⟨⟨Z948,(R Z5657 u100 100),Z948,Z948⟩,⟨(R u7 Z1987 7),(R Z7220 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3501,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4958,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,Z5711,Z1003,Z1003⟩,⟨(R u56 Z2036 56),(R Z7267 u75 75),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3585⟩,⟨⟨(R u71 Z328 71),(R Z5108 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z6758 u75 75),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,(R Z7508 u44 44),Z2339,Z2339⟩,Z3862⟩,⟨⟨Z546,(R Z5294 u112 112),Z546,Z546⟩,⟨(R Z1473 u61 61),Z6886,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u115 Z2646 115),(R Z7780 u52 52),(R u115 Z2646 115),(R u115 Z2646 115)⟩,(R Z4482 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5448 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,(R Z7080 u52 52),Z1822,Z1822⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4998 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5755,Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R Z7303 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3645⟩,⟨⟨(R u7 Z344 7),Z5151,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z6784,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z7586 u52 52),Z2401,Z2401⟩,Z3986⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5333 u112 112),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u96 Z1581 96),(R Z6910 u75 75),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u115 Z2665 115),(R Z7823 u44 44),(R u115 Z2665 115),(R u115 Z2665 115)⟩,(R Z4642 u124 124)⟩,⟨⟨(R u96 Z798 96),(R Z5479 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1905,Z7127,Z1905,Z1905⟩,Z3357,Z4860⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z5030,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5796 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7433,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3742⟩,⟨⟨(R u65 Z421 65),Z5200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6813,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u46 Z2456 46),Z7635,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R Z4095 u112 112)⟩,⟨⟨Z644,(R Z5371 u124 124),Z644,Z644⟩,⟨(R u65 Z1694 65),Z6977,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,Z4752⟩,⟨⟨Z908,(R Z5544 u112 112),Z908,Z908⟩,⟨Z1954,(R Z7195 u75 75),Z1954,Z1954⟩,Z3430,(R Z4892 u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5077,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1139 7),Z6723,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2240 u75 75),(R Z7470 u44 44),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3809⟩,⟨⟨Z478,(R (R Z5256 u100 100) u124 124),Z478,Z478⟩,⟨(R u28 Z1398 28),Z6858,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7707,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4278⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5397 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1746,(R Z7031 u44 44),Z1746,Z1746⟩,(R u121 Z2956 121),(R Z4782 u124 124)⟩,⟨⟨(R Z964 u81 81),(R Z5666 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u7 Z1995 7),(R (R Z7225 u52 52) u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3517,(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z4964 u124 124),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1012,(R Z5718 u112 112),Z1012,Z1012⟩,⟨(R u56 Z2047 56),(R Z7275 u75 75),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3593⟩,⟨⟨(R u71 Z332 71),(R (R Z5131 u100 100) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1198 56),(R Z6763 u75 75),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7537 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3868⟩,⟨⟨(R u28 Z552 28),(R Z5315 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1490,Z6890,Z1490,Z1490⟩,⟨(R u115 Z2651 115),(R Z7789 u52 52),(R u115 Z2651 115),(R u115 Z2651 115)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z751 71),Z5455,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7093 u52 52),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4838 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5005 u112 112),Z141,Z141⟩,⟨Z1064,Z5762,Z1064,Z1064⟩,⟨(R u121 Z2125 121),(R Z7366 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3656⟩,⟨⟨(R u71 Z364 71),(R Z5163 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z6789 u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2413 63),Z7605,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4018⟩,⟨⟨Z609,(R Z5353 u100 100),Z609,Z609⟩,⟨Z1591,(R Z6916 u75 75),Z1591,Z1591⟩,⟨Z2735,(R Z7829 u44 44),Z2735,Z2735⟩,(R Z4714 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5486 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z7151,Z1914,Z1914⟩,Z3376,(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5038 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5821 u112 112) u124 124),Z1105,Z1105⟩,⟨Z2204,(R Z7440 u44 44),Z2204,Z2204⟩,Z3761⟩,⟨⟨(R Z436 u75 75),(R Z5210 u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1347 28),Z6824,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7660,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z4130⟩,⟨⟨(R Z650 u69 69),Z5376,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1701 65),Z6984,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u115 Z2863 115),Z4760⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5559 u112 112),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z1973 u118 118),(R (R Z7200 u52 52) u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3449,Z4906⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5081 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z6731 u75 75),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7479 u44 44),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3828⟩,⟨⟨(R Z487 u66 66),Z5269,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1408 28),(R Z6867 u52 52),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2596,Z7717,Z2596,Z2596⟩,(R Z4306 u124 124)⟩,⟨⟨Z705,(R Z5406 u124 124),Z705,Z705⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7038 u75 75),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u121 Z2963 121),Z4789⟩,⟨⟨Z973,(R (R Z5673 u100 100) u112 112),Z973,Z973⟩,⟨(R u71 Z2010 71),(R Z7239 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3531,(R Z4940 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4946,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,(R (R Z5687 u100 100) u112 112),Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z7247 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3563⟩,⟨⟨(R u7 Z316 7),Z5092,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z6749 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2297 46),(R (R Z7484 u44 44) u52 52),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3837⟩,⟨⟨Z500,Z5277,Z500,Z500⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z6876 u52 52),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7727 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4343 u112 112)⟩,⟨⟨(R u7 Z716 7),Z5427,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u51 51),(R (R Z7051 u52 52) u75 75),(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u57 Z3022 57),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4972 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1021 u92 92),(R Z5732 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7284 u75 75),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3610⟩,⟨⟨(R u7 Z337 7),Z5140,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1219 96),Z6770,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7557 u44 44),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3883⟩,⟨⟨Z583,(R Z5320 u112 112),Z583,Z583⟩,⟨Z1553,Z6896,Z1553,Z1553⟩,⟨(R u115 Z2658 115),(R Z7801 u52 52),(R u115 Z2658 115),(R u115 Z2658 115)⟩,(R Z4562 u112 112)⟩,⟨⟨(R Z783 u32 32),Z5465,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1895,(R Z7114 u44 44),Z1895,Z1895⟩,Z3326,(R Z4845 u100 100)⟩⟩,⟨⟨⟨Z163,Z5013,Z163,Z163⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5772 u112 112) u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7393 u44 44) u52 52),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3708⟩,⟨⟨(R u71 Z369 71),(R Z5172 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z6797,Z1288,Z1288⟩,⟨Z2440,(R Z7619 u44 44),Z2440,Z2440⟩,Z4058⟩,⟨⟨Z626,(R Z5359 u100 100),Z626,Z626⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6941,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2761,(R (R Z7844 u44 44) u52 52),Z2761,Z2761⟩,(R Z4739 u100 100)⟩,⟨⟨Z879,(R Z5504 u124 124),Z879,Z879⟩,⟨Z1924,Z7166,Z1924,Z1924⟩,Z3388,Z4877⟩⟩,⟨⟨⟨Z287,Z5063,Z287,Z287⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5841 u112 112) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2220,(R Z7459 u52 52),Z2220,Z2220⟩,Z3778⟩,⟨⟨Z459,(R Z5220 u124 124),Z459,Z459⟩,⟨(R (R Z1388 u75 75) u92 92),Z6848,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u121 Z2541 121),Z7679,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4213⟩,⟨⟨Z657,Z5384,Z657,Z657⟩,⟨Z1723,Z7015,Z1723,Z1723⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4768⟩,⟨⟨(R Z941 u51 51),(R Z5653 u100 100),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u7 Z1981 7),(R Z7208 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3489,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z5708,Z999,Z999⟩,⟨Z2024,(R (R Z7263 u52 52) u75 75),Z2024,Z2024⟩,Z3570⟩,⟨⟨(R u71 Z321 71),Z5096,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z6755 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2321 u61 61),(R Z7497 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3859⟩,⟨⟨Z517,Z5288,Z517,Z517⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6880 u44 44),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u115 Z2643 115),Z7771,(R u115 Z2643 115),(R u115 Z2643 115)⟩,(R Z4414 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5445 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u115 Z1808 115),Z7075,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u121 (R u115 Z3058 115) 121),Z4805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4994 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5748 u124 124),Z1044,Z1044⟩,⟨(R u57 Z2097 57),(R (R (R Z7288 u44 44) u52 52) u75 75),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3632⟩,⟨⟨(R u7 Z341 7),Z5148,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u120 120),Z6778,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7564 u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,(R Z3947 u112 112)⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z5328 u100 100),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u63 Z1569 63),Z6900,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u115 Z2662 115),(R Z7812 u44 44),(R u115 Z2662 115),(R u115 Z2662 115)⟩,(R Z4614 u124 124)⟩,⟨⟨(R u96 Z790 96),(R Z5471 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1900,Z7121,Z1900,Z1900⟩,Z3351,(R Z4852 u112 112)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5019 u124 124),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1082,(R Z5789 u112 112),Z1082,Z1082⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7419 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3722⟩,⟨⟨(R u1 Z389 1),(R Z5188 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6809,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7627 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4082⟩,⟨⟨Z632,(R Z5366 u112 112),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z6955 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7851 u44 44) u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4745⟩,⟨⟨Z901,(R (R Z5530 u100 100) u124 124),Z901,Z901⟩,⟨Z1937,(R Z7181 u75 75),Z1937,Z1937⟩,Z3425,(R Z4885 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5071 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1132 7),Z6717,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u75 75),Z7465,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3803⟩,⟨⟨Z472,(R Z5250 u100 100),Z472,Z472⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z6854 u52 52),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2560,(R Z7684 u44 44),Z2560,Z2560⟩,Z4258⟩,⟨⟨Z680,Z5391,Z680,Z680⟩,⟨Z1735,(R Z7027 u44 44),Z1735,Z1735⟩,(R u57 Z2946 57),Z4776⟩,⟨⟨(R u115 Z950 115),(R (R Z5661 u100 100) u124 124),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u7 Z1990 7),(R Z7222 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3503,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4959 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z5713,Z1006,Z1006⟩,⟨(R u56 Z2038 56),(R (R Z7270 u52 52) u75 75),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3586⟩,⟨⟨(R u71 Z329 71),Z5111,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R Z6759 u75 75),Z1177,Z1177⟩,⟨(R (R Z2342 u110 110) u125 125),Z7517,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3863⟩,⟨⟨Z547,(R (R Z5296 u112 112) u124 124),Z547,Z547⟩,⟨Z1484,Z6887,Z1484,Z1484⟩,⟨(R u115 Z2647 115),Z7781,(R u115 Z2647 115),(R u115 Z2647 115)⟩,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z5450 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,Z7081,Z1825,Z1825⟩,(R u63 Z3231 63),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5000 u100 100) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5757,Z1051,Z1051⟩,⟨(R u121 Z2119 121),(R Z7328 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3647⟩,⟨⟨(R u71 Z361 71),Z5153,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z6785,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2404 63),Z7600,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3990⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5336,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u96 Z1582 96),(R Z6911 u75 75),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u115 Z2696 115),(R Z7825 u52 52),(R u115 Z2696 115),(R u115 Z2696 115)⟩,(R Z4650 u112 112)⟩,⟨⟨(R u96 Z801 96),(R Z5481 u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1908,(R Z7143 u52 52),Z1908,Z1908⟩,Z3359,(R Z4861 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5032,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5800 u112 112) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7435,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3756⟩,⟨⟨(R u65 Z422 65),(R Z5201 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z6814 u44 44),Z1341,Z1341⟩,⟨(R u46 Z2458 46),Z7636,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z4098⟩,⟨⟨(R Z646 u69 69),Z5373,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1695 65),(R Z6978 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 (R u56 Z2827 56) 63),Z4753⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5545,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1957,(R Z7197 u75 75),Z1957,Z1957⟩,Z3443,(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5078,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z6725,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u75 75),Z7471,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3823⟩,⟨⟨Z479,(R Z5261 u112 112),Z479,Z479⟩,⟨(R u28 Z1402 28),(R Z6859 u44 44),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7708 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4282⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5399 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1755,(R (R Z7032 u44 44) u52 52),Z1755,Z1755⟩,(R u121 Z2957 121),Z4784⟩,⟨⟨Z970,(R Z5668 u100 100),Z970,Z970⟩,⟨(R u7 Z1996 7),(R Z7227 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3519,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4967 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1015,(R Z5725 u112 112),Z1015,Z1015⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z7276 u52 52) u75 75),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5132 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u56 Z1201 56),Z6764,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7539,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3875⟩,⟨⟨(R u28 Z554 28),Z5316,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6892,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u115 Z2652 115),Z7790,(R u115 Z2652 115),(R u115 Z2652 115)⟩,(R Z4525 u112 112)⟩,⟨⟨(R Z754 u75 75),Z5456,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7103 u44 44),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z159,Z5006,Z159,Z159⟩,⟨(R (R Z1070 u69 69) u81 81),Z5764,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u121 Z2126 121),Z7387,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3658⟩,⟨⟨(R u71 Z365 71),(R Z5165 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z6791 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 Z2418 63),Z7607,(R u63 Z2418 63),(R u63 Z2418 63)⟩,(R Z4022 u112 112)⟩,⟨⟨Z615,(R Z5354 u100 100),Z615,Z615⟩,⟨(R Z1605 u127 127),Z6920,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7837 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4733⟩,⟨⟨(R u1 Z823 1),(R Z5488 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u69 69),Z7153,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3382,Z4868⟩⟩,⟨⟨⟨Z247,(R (R Z5040 u112 112) u124 124),Z247,Z247⟩,⟨Z1108,Z5824,Z1108,Z1108⟩,⟨Z2207,Z7443,Z2207,Z2207⟩,Z3762⟩,⟨⟨Z440,Z5212,Z440,Z440⟩,⟨(R u28 Z1349 28),(R Z6825 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2507,Z7662,Z2507,Z2507⟩,(R Z4142 u100 100)⟩,⟨⟨(R Z651 u69 69),Z5378,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1703 65),Z6985,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u115 Z2864 115),(R Z4761 u112 112)⟩,⟨⟨(R Z916 u66 66),(R Z5564 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7201 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3469,Z4910⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5082,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z6733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7480,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3829⟩,⟨⟨(R Z488 u66 66),(R Z5270 u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u28 Z1409 28),Z6869,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2602,(R Z7719 u44 44),Z2602,Z2602⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5413 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7042 u75 75),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4791⟩,⟨⟨(R u28 Z975 28),(R (R Z5678 u100 100) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2012 71),(R Z7240 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3534,Z4941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31197 ok31197)
