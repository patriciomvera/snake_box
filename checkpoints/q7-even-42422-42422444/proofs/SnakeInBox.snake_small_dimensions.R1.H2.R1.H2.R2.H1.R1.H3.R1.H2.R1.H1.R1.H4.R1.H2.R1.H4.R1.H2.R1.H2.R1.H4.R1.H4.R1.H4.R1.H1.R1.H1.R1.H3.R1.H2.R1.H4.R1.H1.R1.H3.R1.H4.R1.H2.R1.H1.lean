import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s30919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 864776894657544220) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1035951066443415610) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603428) (lf 7453178237092054122508) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1138699) (lf 94567060275244) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 819749695013699628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 1144037459110920264) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 7231916391796985692180) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 119855827861562) (lf 14027202705) (lf 14027202705)) (node (lf 1450129) (lf 9371765743541136310324) (lf 1450129) (lf 1450129)) (node (lf 14698569923) (lf 7305541231908302716936) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1008926172627337306) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526453) (lf 963870381587365942) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 828759097586614280) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 1044949475108126800) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 8486367050803601473564) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 1144019866924679232) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 855785093665898508) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 98965106671668) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 9371954907919625748556) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800679) (lf 882786898207604756) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 105562176553024) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 963869282075738164) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 7674512142180183867400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 8560226083593100328986) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873420) (lf 1144037459110920203) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 9371909859828724056118) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 7674701293364533772296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195205) (lf 8560226106682844512324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 810733698323546123) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 9371864809538799108124) (lf 12282355879) (lf 12282355879)) (node (lf 127008023109831) (lf 9150566950839874437184) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311496) (lf 6051207677487115059220) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 7896125292435443646508) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 9371972927815693402198) (lf 14027448523) (lf 14027448523)) (node (lf 9372063017957162926262) (lf 828753600967917590) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3691175955) (lf 1144019867529101376) (lf 3691175955) (lf 3691175955)) (node (lf 846777897163456660) (lf 8265123228703135580212) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16711950551) (lf 675614718278418440) (lf 16711950551) (lf 16711950551)) (node (lf 3490077) (lf 999900283486847014) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 774704901707366428) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117039) (lf 963875879145439290) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918370892693662) (lf 8191291192222633558024) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 1008892087766876188) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 9371972895929856196636) (lf 11879620745) (lf 11879620745)) (node (lf 12101532530700077023300) (lf 1035940071326974024) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827469) (lf 7305604288900155785236) (lf 827469) (lf 827469))) (node (node (lf 1187857) (lf 1008906378532012043) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 9150621011627589025888) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563509310) (lf 8560145016600784257046) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 172041) (lf 1026932874555457612) (lf 172041) (lf 172041)) (node (lf 105015642841239) (lf 918834384642457654) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 738665113061720072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 8560145030894435418160) (lf 3326251) (lf 3326251))) (node (node (lf 794689) (lf 8043591149838238384156) (lf 794689) (lf 794689)) (node (lf 869299194305118384) (lf 981896874993221690) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892579) (lf 8191020978444014092300) (lf 1892579) (lf 1892579)) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 981870486714007580) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1117018059967332410) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 981879282806915079) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 9371765739143089799212) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1144050653250650184) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 882806691967041556) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 123154362794042) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 1026919677798334516) (lf 3959857203) (lf 3959857203)) (node (lf 1810629) (lf 630578722004631560) (lf 1810629) (lf 1810629)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 8191147077034557440008) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440955) (lf 8191237178713918963774) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 963856087936204828) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 8412634137495366893632) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108013067185963174) (lf 936849886958714892) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112711552966797) (lf 98960878764043) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989720716) (lf 9150621000632472748108) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986798647) (lf 8560199058696801173524) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 918839886428602432) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 1116991671688036404) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134423) (lf 5682272789415183171592) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 882806693040783396) (lf 3326223) (lf 3326223))) (node (node (lf 253979) (lf 1117018060974129252) (lf 253979) (lf 253979)) (node (lf 69823350956087) (lf 8412724203990356328502) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 7453367386077380771848) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227975) (lf 8191291226307494019142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 864776899690758172) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8486466129995403804700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442438) (lf 9150593972437638709312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908967) (lf 7231799298206673846292) (lf 1908967) (lf 1908967))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8486421102795223040044) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7231889371298733047830) (lf 25233924214) (lf 25233924214))) (node (node (lf 47832447049751) (lf 117653516124167) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9371927873127721943092) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 7305604282303086018568) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 8560145025396877279270) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 8043555121041219354652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 1035933474257109050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 5534689831825006821388) (lf 193520556818512) (lf 193520556818512)) (lf 3260753))) (node (node (node (lf 188423) (lf 1116978478555529244) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 810742494819418156) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1008923970718318664) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 7305649324896429572116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 1144014369970962486) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 9371954890327439704108) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 8560172038198548529174) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85231410240267290920763402) (lf 981902375839809622) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 1035927976698921014) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 7305658325498614562824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244337) (lf 999903583229689918) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 9150395794262824747036) (lf 2617548835) (lf 2617548835)) (node (lf 106115490054320) (lf 1117004865827602490) (lf 106115490054320) (lf 106115490054320)) (node (lf 1859747) (lf 6272568601973985820684) (lf 1859747) (lf 1859747)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 1116978477548388380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 1144050653250650170) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 8191102043237306908684) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 1008900883859898412) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 963864884029112364) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 9371909871923351961676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 125353654517818) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 7896071253637961613364) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 891813891624452122) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 1026943869403299936) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414162721943142426) (lf 8486421108292781178934) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 882806691161735176) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244351) (lf 8560181067388035842110) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1035913683047874588) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 8043744292016778559552) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 7453376395475658784780) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980976582794) (lf 981883683873701940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 918828887084433452) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 8486484176279750525014) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 1044916484793237524) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 1008911876090232843) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 8265060178308352278580) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650887) (lf 6493929528659879837704) (lf 16577650887) (lf 16577650887)) (node (lf 3326231) (lf 828755801064947750) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 8486529194683838267446) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612367) (lf 882780301137838088) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424585) (lf 8560226109981379395658) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 918820090991050763) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 8486484144393913319452) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 9371972915721065496640) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 8191029990041315360788) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695883) (lf 864791193073483830) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 8412679162496524402732) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 9150612001129799385178) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712016057) (lf 855785094336987158) (lf 16712016057) (lf 16712016057))) (node (node (lf 819742003734659206) (lf 123154362794056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512780695877238806) (lf 9371954894725486215220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 6125057697579801018376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 8560289140584953397286) (lf 3227943) (lf 3227943))) (node (node (lf 237585) (lf 9150359765465805717532) (lf 237585) (lf 237585)) (node (lf 9371810785588483047582) (lf 117653516124218) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305041) (lf 6272559594774731063308) (lf 15101305041) (lf 15101305041)) (lf 3490135))) (node (node (node (lf 1237127) (lf 1144000075715018763) (lf 1237127) (lf 1237127)) (node (lf 15637880969) (lf 7896017206044386557996) (lf 15637880969) (lf 15637880969)) (node (lf 12175256455500754599946) (lf 1144031961552699464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638077617) (lf 7231871355800711905300) (lf 15638077617) (lf 15638077617))) (node (node (lf 401425) (lf 105557411708939) (lf 401425) (lf 401425)) (node (lf 12953460911) (lf 9150620983040286703660) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 5534653800828964536328) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 1035945571099918422) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 747672312316477448) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 1044942878038360132) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 819740898920677404) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 1026938369496236090) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 7305586270103599759372) (lf 55531981545509) (lf 55531981545509)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 7896071240443822080028) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1008911876090298432) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 7010528436916257636364) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 1035922479140782124) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 7305793440084505690132) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7010429355525432049672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7674728324857902694426) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1035951066443415563) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 8265105215404137693238) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424395685918) (lf 1044936277747367944) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 123154362793995) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 8265060165114212745244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 9150548936441364922432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 891789699415851020) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 1008905279020367883) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 1026915279751938092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 9150593984532266614870) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 6272631657866327261206) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312389) (lf 1035933474257109003) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571364) (lf 9371864822732938641460) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976533143) (lf 7453160220494521352200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1144050653854679160) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 9371981917422762115126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161194702) (lf 8560181037701221892104) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 981870486713761803) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 9150593952646429409308) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 963882476215304264) (lf 57729796874309) (lf 57729796874309)) (node (lf 1851562) (lf 6493947549655459119124) (lf 1851562) (lf 1851562))) (node (node (lf 1433759) (lf 918834384642424843) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 9372063002007264231514) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089087) (lf 999900282413105174) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 126452897726536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 9150620987438333214772) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 7231862342004387381256) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179))) (node (node (lf 6509797393) (lf 7084360458003596869660) (lf 6509797393) (lf 6509797393)) (node (lf 175926223028272) (lf 126450682888250) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (lf 3490139))) (node (node (node (lf 4899020805) (lf 864785690750451719) (lf 4899020805) (lf 4899020805)) (node (lf 1044936279761125512) (lf 9150395803058917769260) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698520779) (lf 1144034160575987784) (lf 14698520779) (lf 14698520779)) (node (lf 1704112) (lf 747678909386244116) (lf 1704112) (lf 1704112))) (node (node (lf 11879456909) (lf 112159246352442) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 819754093060210740) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 6272523563778688778248) (lf 1728659) (lf 1728659)) (node (lf 3285391) (lf 8560289131788860375062) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 1144031962157006934) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639157) (lf 8486367065097252634678) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 7305676339897124077576) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 1044943977549987910) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 8264961085922410414108) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1008926169741606970) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 828747003226963980) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 85766739279900) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1117015860944044090) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 7674539165976971395084) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 106507) (lf 918828891043889196) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 7527091331768779194412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 1117018059967332424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 7674638249566820237332) (lf 811059) (lf 811059))) (node (node (lf 936845489248239752) (lf 119852807700491) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460881) (lf 864790088797077556) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7674476113383164837896) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1026940571136852058) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 981884780365283382) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 7231916385199915925512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 127555697754216) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 9150449837458353291292) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 7896125303430559924288) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 882806691430170636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 98959939239947) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 7896071249239915102252) (lf 103915728511147) (lf 103915728511147)) (node (lf 936861435992506508) (lf 8486529206778466173004) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800663) (lf 7674737328758622568468) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 105562444988480) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1008905279020531764) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248573974) (lf 8191020976244990836744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 1035953267681312868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 8265123229802647207990) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 8191210127429340741640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342661) (lf 8560289157077627813956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 819740897712504843) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 8043744272225569259548) (lf 15503581351) (lf 15503581351)) (node (lf 963883583311200390) (lf 9371927879724791709760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835916005) (lf 6124994653782087483412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187979) (lf 1035926877187244043) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 9150621006130030886998) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 1144019866924613643) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 8412697181293080428596) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 6125012661583527231496) (lf 2040033) (lf 2040033)) (node (lf 3178785) (lf 1044936279760633894) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 981890277923356730) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371950412022486253726) (lf 8560226073697495678984) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 1026906483658555403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815461) (lf 9150620974244193681436) (lf 15637815461) (lf 15637815461)) (node (lf 12101424440460528091144) (lf 1117004865827602504) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 827437) (lf 7674539170375017906196) (lf 827437) (lf 827437))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 8412724198492798189612) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 9371981940512506298464) (lf 14027432081) (lf 14027432081)) (node (lf 140204310257855) (lf 7305793441184017317910) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 153933104447496) (lf 1035940071326973963) (lf 153933104447496) (lf 153933104447496)) (node (lf 100617327796375) (lf 963870381587251254) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 6494001586253917896712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 882809992917844030) (lf 3457325) (lf 3457325))) (node (node (lf 6510092305) (lf 8264952078723155656732) (lf 6510092305) (lf 6510092305)) (node (lf 106115624304824) (lf 1008918473160097850) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007363) (lf 8559955859918876213260) (lf 15504007363) (lf 15504007363)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 1008892084880883740) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1144039658134208570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7231871351402665394188) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 981879286095626284) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 864785690750566444) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 8412679180088710447180) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 123151745237003) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1144013269854797876) (lf 3959873587) (lf 3959873587)) (node (lf 1810581) (lf 5534689829625983565832) (lf 1810581) (lf 1810581)) (node (lf 3178761) (lf 8560054946807259938842) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 1144034161180262490) (lf 1946329101) (lf 1946329101)) (node (lf 1414164371814629418) (lf 1144014369366540342) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701855) (lf 8560081958509419560968) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506491) (lf 8560172060188781084734) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 981870486714122268) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 8486421113790339317824) (lf 56629748359235) (lf 56629748359235)) (node (lf 1044962122311188646) (lf 101164465897484) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 6346382602072256233604) (lf 918833289358835764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 8486367059599694495788) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941843) (lf 963875882433953856) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740181) (lf 1144013269854912564) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038151) (lf 6051207670890045292552) (lf 14967038151) (lf 14967038151)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 253975) (lf 1117018059967332363) (lf 253975) (lf 253975)) (node (lf 69823216705591) (lf 8486511180285328752694) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 7674728314962298044424) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260743) (lf 8560226107782356140102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 85766739034119) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 9150548916650155622428) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 9371954901322555981888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 7305586274501646270484) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 1144013270459334708) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 8486511200076538052698) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 7305676347593705472022) (lf 25233924200) (lf 25233924200))) (node (node (lf 84023517546408279781031942) (lf 117656804573256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 8412724202890844700724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 7453178234893030866952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 882796793812254758) (lf 3227941) (lf 3227941))) (node (node (lf 4362330141) (lf 8264916049926136627228) (lf 4362330141) (lf 4362330141)) (node (lf 1144019871287656622) (lf 1116998268757737530) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321437) (lf 5682263784414951669772) (lf 15101321437) (lf 15101321437)) (lf 3342673))) (node (node (node (lf 319495) (lf 1116978477548142603) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 7084360466799689891884) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 1026938369496236104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 7674584206371291693076) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 139273) (lf 1144014369366392843) (lf 139273) (lf 139273)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 9372063007504822370404) (lf 6107619411) (lf 6107619411)) (node (lf 17114579134) (lf 882787997719232534) (lf 17114579134) (lf 17114579134))) (node (node (lf 85232590831888008332066826) (lf 1008923973335646294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1116992771199549494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 7674593206973476683784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 1044939579503476798) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 9371756723147742019612) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1144026463994478650) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 1144000075715264540) (lf 11611185315) (lf 11611185315)) (node (lf 11953832472922519257092) (lf 918839882200711232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 8560036924712169029644) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 981879282807029804) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 1044936278552674324) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 126452897726522) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 6272559592575707807752) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 1026943867054456843) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559221) (lf 9150503894947532996662) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418591) (lf 891813890416492552) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277119) (lf 8560226103384309628990) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1116978477548503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 8265105220901695832128) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 7674737324360576057356) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 981883680853491723) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846773498580123812) (lf 963864884029227052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 9371927891819419615318) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 6125012669280108625942) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1026926274868150279) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 8412634130898297126964) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 828744803935240200) (lf 14430036119) (lf 14430036119)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 9150611981338590085174) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 7453376393276635529224) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457353) (lf 8560289163674697580624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 918820095219302428) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 9371927859933582409756) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 9150620994035402981440) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040041) (lf 8559964871516177481748) (lf 2040041) (lf 2040041))) (node (node (lf 1302663) (lf 864791188308672523) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8486466138791496826924) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 9371972930014716657754) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708339384) (lf 882806692101259286) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963857191810515078) (lf 125353386082376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512784544503480342) (lf 8486529193584326639668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 6272631650169745866760) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 999890384124100646) (lf 3260711) (lf 3260711))) (node (node (lf 532509) (lf 9371720694350722990108) (lf 532509) (lf 532509)) (node (lf 1144019320927797406) (lf 119852807815226) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709958095056) (lf 6493920523659648335884) (lf 123709958095056) (lf 123709958095056)) (lf 3359067))) (node (node (node (lf 1368199) (lf 810742494416699403) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 8043591158634331406380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 1008926169741606984) (lf 120410416455883) (lf 120410416455883)) (node (lf 1900752) (lf 7453232284685629177876) (lf 1900752) (lf 1900752))) (node (node (lf 663569) (lf 105562444922938) (lf 663569) (lf 663569)) (node (lf 12953460909) (lf 9371981911925203976236) (lf 12953460909) (lf 12953460909)) (node (lf 1761491) (lf 5682227753418909384712) (lf 1761491) (lf 1761491)) (node (lf 3219847) (lf 891795196973989910) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 1035945568885194763) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 8043645207327418089526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 6494019600652427411464) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 107764488454212) (lf 3473717) (lf 3473717))) (node (node (lf 3422904355) (lf 7527091322972686172188) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 1035945568885194810) (lf 5033746499) (lf 5033746499)) (node (lf 7047258149) (lf 6051225687487578062860) (lf 7047258149) (lf 7047258149)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 8043645193033766928412) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 1026926274868215872) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643271) (lf 7453250294686092181516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 8412724216084984234060) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 139646432919563) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 7231790284410349322248) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 8560172040397571784730) (lf 3293453) (lf 3293453))) (node (node (lf 846763051944411276) (lf 1117015860944044039) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 8412679167994082541622) (lf 12685058205) (lf 12685058205)) (node (lf 105785658223678075989245982) (lf 101164197462024) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440961) (lf 7674755369545411149892) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 9371909865326282195008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 909804097925365772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647179) (lf 1008905281906409524) (lf 647179) (lf 647179)) (node (lf 846773498580074636) (lf 1035922479140896812) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 9371954913417183887446) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 6493992586751244533782) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 1116998269764829248) (lf 12147990677) (lf 12147990677)) (node (lf 846777897163571348) (lf 8265105214304626065460) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 7674521149379438624776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1144050653250650123) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265145767599913156766) (lf 891787500392595464) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 1008892084880637959) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 9371954881531346681884) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1654954) (lf 828747003763834900) (lf 1654954) (lf 1654954))) (node (node (lf 1695903) (lf 963870384875814966) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 1044936278686892054) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 188437) (lf 126450682888203) (lf 188437) (lf 188437)) (node (lf 105015777091735) (lf 9371981916323250487348) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 7305649318299359805448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 882806693846089776) (lf 3244331) (lf 3244331))) (node (node (lf 6510092317) (lf 810733699665920028) (lf 6510092317) (lf 6510092317)) (node (lf 106115691421881) (lf 136347495497786) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876195) (lf 7305577262904345001996) (lf 1876195) (lf 1876195)) (lf 3539291))) (node (node (node (lf 4899086345) (lf 864785690750451723) (lf 4899086345) (lf 4899086345)) (node (lf 1044936280432230536) (lf 9371756731943835041836) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410416439491) (lf 1026943867054456904) (lf 120410416439491) (lf 120410416439491)) (node (lf 15570960560) (lf 828755799856988180) (lf 15570960560) (lf 15570960560))) (node (node (lf 14026940557) (lf 112155286781963) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 7527091336166825705524) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 6272640667264605274138) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 1144031961552699403) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 1810637) (lf 7674611221371986198536) (lf 1810637) (lf 1810637)) (node (lf 3408183) (lf 108864000081990) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 8412535038512355262492) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1026940568519524410) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 7010456379322219577356) (lf 125909316706469) (lf 125909316706469)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 918820090991296540) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1144037459110920250) (lf 15235342531) (lf 15235342531)) (node (lf 127558718357668) (lf 8559982881516640485388) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 221195) (lf 918828891312324652) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 8043600165833586163756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 1144039658134208584) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 792714905660030996) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 119856096297018) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 918833285130829876) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 8190984947447971807240) (lf 1728709) (lf 1728709)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 1035947767908483083) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 1008906378532159542) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 7305703361494888349704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 7305793463174249873470) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 9371810766343270563868) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 8043699256020504772672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 891813890684928012) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 864790088797028363) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 9150611993433217990732) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523800631) (lf 8560181044298291658772) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 918839886160166976) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1026919677798449204) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 8559955857719852957704) (lf 14967038163) (lf 14967038163)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687))) (node (node (lf 990895282651824268) (lf 1035953265466703883) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 69823350956091) (lf 8412697182392592056374) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862871) (lf 8560145008904202862600) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162439) (lf 7674755370644922777670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 85765799510027) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 8265105201110486532124) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 8412724209487914467392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257893) (lf 6493929535256949604372) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187975) (lf 1116991672695062580) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8265060173910305767468) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 9371981935014948159574) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 7305658333195195957270) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3691241495) (lf 1144019867797536832) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 8486484157588052852788) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833494) (lf 828747002958528520) (lf 16644833494) (lf 16644833494)) (node (lf 3277089) (lf 101166210727974) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 774704902646890524) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833775) (lf 1008911876090232890) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 8560289124092278980616) (lf 1843297) (lf 1843297)) (lf 3211601))) (node (node (node (lf 1105927) (lf 1026906486276390940) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 9372062967922403770396) (lf 12416491657) (lf 12416491657)) (node (lf 12101532526851584983048) (lf 1144026463994478664) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 630829) (lf 8559982885914686996500) (lf 630829) (lf 630829))) (node (node (lf 139277) (lf 1035927976698888203) (lf 139277) (lf 139277)) (node (lf 11215908654132681342992) (lf 8486511174787770613804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 9372063005305799114848) (lf 15101206673) (lf 15101206673)) (node (lf 17114775774) (lf 7674728322658879438870) (lf 17114775774) (lf 17114775774))) (node (node (lf 1269787) (lf 1117004865827602443) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1008906378532044854) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 828753600028393480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207314882576) (lf 8412526031313100505116) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 106115624304816) (lf 1026932871938015290) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007331) (lf 666609718046916620) (lf 15504007331) (lf 15504007331)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1026906483658801180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1117019159478976570) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7305658327697637818380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 1008900883591462956) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 94562832302124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 8486466156383682871372) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 909828289731313684) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 123154631229498) (lf 3422740499) (lf 3422740499)) (node (lf 3691405347) (lf 864790089333997620) (lf 3691405347) (lf 3691405347)) (node (lf 1613973) (lf 5682263782215928414216) (lf 1613973) (lf 1613973)) (node (lf 3211529) (lf 765696606430642202) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1144034161448697946) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 8043699250522946633782) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 792708308590264328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 7674737351848366751806) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1008892084880998428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 9150503900445091135552) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 7453340366678639755276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7526974222789667537028) (lf 963869285364187188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 8265123247394833252438) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 936830093736149012) (lf 17114800375) (lf 17114800375))) (node (node (lf 3557007381) (lf 963875879145439243) (lf 3557007381) (lf 3557007381)) (node (lf 103915996995733) (lf 7896125296833490157620) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577716439) (lf 6124994647185017716744) (lf 16577716439) (lf 16577716439)) (node (lf 3277079) (lf 936849888569327652) (lf 3277079) (lf 3277079))) (node (node (lf 516127) (lf 1117018061242564708) (lf 516127) (lf 516127)) (node (lf 69823216705583) (lf 9150593966940080570422) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 8191237149027105013768) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293511) (lf 8560289158177139441734) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 85770967253020) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 8265123215508996046876) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 8486529200181396406336) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 7453160227091591118868) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 1144013269854748683) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9371864818334892130348) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9371954915616207143002) (lf 1712209) (lf 1712209)) (node (lf 16712130793) (lf 7231916392896497319958) (lf 16712130793) (lf 16712130793))) (node (node (lf 118209782145171) (lf 117653516124171) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 8486511179185817124916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 7674539163777948139528) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))) (node (node (lf 532511) (lf 8412490002516081475612) (lf 532511) (lf 532511)) (node (lf 1144019871287656606) (lf 1144019866924613690) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212113) (lf 6051198665889813790732) (lf 123710025212113) (lf 123710025212113)) (lf 3359063))) (node (node (node (lf 581639) (lf 1116978478823964700) (lf 581639) (lf 581639)) (node (lf 15637881009) (lf 810742495758942252) (lf 15637881009) (lf 15637881009)) (node (lf 12175202411205714526218) (lf 1035945568885194824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 6494001592850987663380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 1144014370239397942) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9150611975841031946284) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 9372063008604333998182) (lf 5839151171) (lf 5839151171)) (node (lf 140204243140798) (lf 7674737329858134196246) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897477251082) (lf 1008923970718318603) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925158) (lf 864791188845625398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 8191102041038283653128) (lf 15101305051) (lf 15101305051)) (node (lf 3375413) (lf 891820490707484740) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 819740897981153308) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 981902372551442490) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 828744804203675660) (lf 57731139264549) (lf 57731139264549)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 864776895194464284) (lf 12148056227) (lf 12148056227)) (node (lf 11953940559313576148996) (lf 963875879145504832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 747674511339733004) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 1035922479140667403) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1008900880973905964) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 135255098540210) (lf 101165002768404) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 126450682773515) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 6493920521460625080328) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1026943869671735392) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559213) (lf 9371864823832450269238) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 936849886690279432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 8560289153779092930622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 85770966892555) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1144000075715379228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8412679173491640680512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 8191246158425383026700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 1008905279020367879) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 981879282807144492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 828747003898052630) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1026926274868150283) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 8486421107193269551156) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 7231799291609604079624) (lf 16577650839) (lf 16577650839)) (node (lf 3162395) (lf 7231916401692590342182) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1144040758250029158) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 9371972910223507357750) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699579599) (lf 7674737322161552801800) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490121) (lf 1044957166723465310) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 963856091224653852) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 8412724189696705167388) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 9371981922920320254016) (lf 44535120453641) (lf 44535120453641)) (node (lf 15235375275) (lf 675621315348185108) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433735) (lf 864791193341919286) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150548925446248644652) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 9150621008329054142554) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 963870385950048390) (lf 125351037042699) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091763) (lf 9150611980239078457396) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 6493992579054663139336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 828759099868315690) (lf 3309863) (lf 3309863))) (node (node (lf 794653) (lf 6715425576528734748700) (lf 794653) (lf 794653)) (node (lf 1581121) (lf 123151745351738) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (lf 3391835))) (node (node (node (lf 1630343) (lf 819749693805658123) (lf 1630343) (lf 1630343)) (node (lf 1044936280432230564) (lf 8264952087519248678956) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893214411) (lf 1026940568519524424) (lf 13893214411) (lf 13893214411)) (node (lf 1900720) (lf 7674593213570546450452) (lf 1900720) (lf 1900720))) (node (node (lf 5436219409) (lf 9060286522) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9372062976718496792620) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 6051162634893771505672) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 8191291199919214952470) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 1117010364392734806) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 828755799051681800) (lf 1843421) (lf 1843421)) (node (lf 3506485) (lf 936857586492899398) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 7896026204447548293148) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 1117010363385823290) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 6125012663782550487052) (lf 57731139018789) (lf 57731139018789)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 8265006121918684200988) (lf 12148121765) (lf 12148121765)) (node (lf 15369609413) (lf 1035933474257174592) (lf 15369609413) (lf 15369609413)) (node (lf 128108608643239) (lf 8191120057635816423436) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017453136398098442) (lf 1144008871808172039) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288703013) (lf 1144008871808286764) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 8486511192379956658252) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 139647305891898) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 9371810779537410097204) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104422856248672326) (lf 7305577260705321746440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326221) (lf 8560181047596826542106) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 1117015861950873696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 8486466144289054965814) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195735) (lf 7231979435594699227144) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522881) (lf 8560199085085080240196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 8486421093999130017820) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 8265123235300205346880) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621353597059760200) (lf 999876090472939532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 647199) (lf 1026919677798285319) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1116987273641525292) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8486529212276024311894) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7231862349700968775702) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 1116998268757737483) (lf 12147925125) (lf 12147925125)) (node (lf 828761849185206420) (lf 8412679166894570913844) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1843415) (lf 8191029983444245594120) (lf 1843415) (lf 1843415)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 6641602571436743295004) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 105557948629050) (lf 106115691372703) (lf 106115691372703)) (node (lf 9371954918371161194654) (lf 7674755336560062316552) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 1008892087498440732) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 8486529180390187106332) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 1008918473160097864) (lf 57729259970569) (lf 57729259970569)) (node (lf 15168258218) (lf 7010456383720266088468) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695919) (lf 1008906378532012039) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8486484153190006341676) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563640414) (lf 7674701301061115166742) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675913) (lf 136348502523976) (lf 1543675913) (lf 1543675913)) (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 891813893100847152) (lf 3260715) (lf 3260715))) (node (node (lf 532497) (lf 7527082315773431414812) (lf 532497) (lf 532497)) (node (lf 106115691421873) (lf 139646433034298) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 864785695783780396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 819749694074175532) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893198019) (lf 1035951066443415624) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 7231889370199221420052) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 117656804573242) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 8264961099116549947444) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 828739306377019400) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615114) (lf 1008926169741606919) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184567) (lf 9371810780636921724982) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810589) (lf 8191120055436793167880) (lf 1810589) (lf 1810589)) (node (lf 3424567) (lf 936859785516154954) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 8486322014807327686684) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1144034160575987770) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 7231817308207136849932) (lf 128108474179749) (lf 128108474179749)) (lf 3260783))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 963856087936090140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1035953265466703930) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 693631315811188748) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 963864887317676076) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 8412535047308448284716) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1144040757645852744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 855785094202769428) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 123151745236999) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1008905279020417076) (lf 3691421747) (lf 3691421747)) (node (lf 1728661) (lf 8559919828922833928200) (lf 1728661) (lf 1728661)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 1117012563415990362) (lf 1946378253) (lf 1946378253)) (node (lf 1116998273120780468) (lf 1026920777310076982) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701911) (lf 7674638242969750470664) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 7674728344649111994430) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 918820090991411228) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 1108013067185963206) (lf 909828289194442764) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 112710479093893) (lf 98965106786356) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059301) (lf 8265006130714777223212) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 9371972922318135263308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798679) (lf 7674755343157132083220) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 918839882200645643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 1035926877187407924) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134471) (lf 666607519023661064) (lf 14430134471) (lf 14430134471)) (node (lf 3293455) (lf 855785095276511268) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1117018059967332359) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 9371927874227233570870) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 7305793433487435923464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211591) (lf 8560199086184591867974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 864776894657298443) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 8412679153700431380508) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 8486511185782886891584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 828744804740546580) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 1116991671687872523) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8412634126500250615852) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 9372062999808240975958) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 6494019608349008805910) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5838921751) (lf 112159246352456) (lf 5838921751) (lf 5838921751)) (node (lf 34638307581975) (lf 9150566944242804670516) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7231817306008113594376) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 7305766428382346068006) (lf 3326241) (lf 3326241))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833759) (lf 1026926274868150330) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510338129) (lf 1044909887723470856) (lf 6510338129) (lf 6510338129)) (lf 3244369))) (node (node (node (lf 73735) (lf 1035913683047514123) (lf 73735) (lf 73735)) (node (lf 15637880997) (lf 6715425585324827770924) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077006856) (lf 981902372551442504) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438291535) (lf 828752501322055700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 9150593961442522431532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229322190992) (lf 9150621013826612281444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114775742) (lf 8191237156723686408214) (lf 17114775742) (lf 17114775742))) (node (node (lf 50031738724379) (lf 981902375571374166) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 1026920777309962294) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 7231871349203642138632) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211569) (lf 936853188446388286) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 8486313007608072929308) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 1035940071326974010) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859779) (lf 6051207673089068548108) (lf 1859779) (lf 1859779)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 1035913683047759900) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336097181763) (lf 1144040757645852730) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808365607) (lf 7453232280287582666764) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 918828887084318764) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 9150548943038434689100) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 125351036928011) (lf 5570224147) (lf 5570224147)) (node (lf 3959840803) (lf 7527136372163099492404) (lf 3959840803) (lf 3959840803)) (node (lf 120960373522580) (lf 6051198663690790535176) (lf 120960373522580) (lf 120960373522580)) (node (lf 3227913) (lf 882806692369694746) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1026943867054456839) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 8265060179407863906358) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451415) (lf 855785093397463048) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 8191246185913173721150) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1026906483658915868) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 9371864829330008408128) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108013067185733798) (lf 8560145011103226118156) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7527046280383705464964) (lf 963869282075574283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 9371810775139363586092) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8412697199984778100822) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 8560289130689348747284) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556941829) (lf 981890277923356683) (lf 3556941829) (lf 3556941829)) (node (lf 99517816152213) (lf 8043699249423435006004) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 6272568599774962565128) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 8560145024297365651492) (lf 3293463) (lf 3293463))) (node (node (lf 778271) (lf 1117019160485757030) (lf 778271) (lf 778271)) (node (lf 69823216705567) (lf 9371954895824997842998) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099679) (lf 8560172030501967134728) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342663) (lf 999907976310145094) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 918820094950866972) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 8412697168098940895260) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 9150611986836148224064) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 7674521155976508391444) (lf 1908965) (lf 1908965))) (node (node (lf 1433739) (lf 100059450884107) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 8043744281021662281772) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8486529214475047567450) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130745) (lf 7305703369191469744150) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782210711) (lf 119855827861576) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 9150593965840568942644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 8559982879317617229832) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 936839989340799014) (lf 3211559) (lf 3211559))) (node (node (lf 794655) (lf 8486276978811053899804) (lf 794655) (lf 794655)) (node (lf 1144019871287591070) (lf 112155286896698) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321425) (lf 6124985642184786214924) (lf 15101321425) (lf 15101321425)) (lf 3424599))) (node (node (node (lf 1122439) (lf 1144000076319801372) (lf 1122439) (lf 1122439)) (node (lf 15637815433) (lf 7527082324569524437036) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500821782538) (lf 1117010363385823304) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 828753600833699860) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 105557411708935) (lf 5435957257) (lf 5435957257)) (node (lf 1450159) (lf 9371972904725949218860) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 5460866824533992112136) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1026938371845161046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810651) (lf 8560036922513145774088) (lf 1810651) (lf 1810651)) (node (lf 3391797) (lf 936856486981271620) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 7084369465202851627036) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 1008923970718318650) (lf 5033730115) (lf 5033730115)) (node (lf 6778806309) (lf 7231799293808627335180) (lf 6778806309) (lf 6778806309)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 7527136358968959959068) (lf 15369281699) (lf 15369281699)) (node (lf 13758931139) (lf 981890277923422272) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 828755799320117260) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 1116987274648551468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 1026915279751823404) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082829) (lf 9150566957436944203852) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 8560145015501272629268) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 136348502523962) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 8412580087702768582708) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 828743704423596040) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 7453340374375221149722) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 1035951068658057312) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 8043744286519220420662) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 999900281473581064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375425) (lf 7674737355146901635140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 8043699236229295472668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8486466149786613104704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 8560181039900245147660) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 1008905281637974068) (lf 647185) (lf 647185)) (node (lf 846773498580123788) (lf 1008900880974020652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 8486511197877514797142) (lf 6375989323) (lf 6375989323)) (node (lf 17114783959) (lf 7010456384819777716246) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626117) (lf 1035933476472012864) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 9150503893848021368884) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 7305586267904576503816) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1144040757645852683) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 9150620988537844842550) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699579551) (lf 8191246156226359771144) (lf 140202699579551) (lf 140202699579551)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 963856087935844363) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 8486511165991677591580) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 1851594) (lf 6051225691885624573972) (lf 1851594) (lf 1851594))) (node (node (lf 1695879) (lf 100064618414134) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 9371909854331165917228) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 9371981937213971415130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1802428) (lf 936849887629803542) (lf 1802428) (lf 1802428))) (node (node (lf 963870386419851398) (lf 126450682888199) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957927) (lf 9371972909123995729972) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 828752500516749320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 855785095679164458) (lf 3326247) (lf 3326247))) (node (node (lf 4362313745) (lf 810733698726395932) (lf 4362313745) (lf 4362313745)) (node (lf 4362592305) (lf 125351037042746) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (lf 3440987))) (node (node (node (lf 1122313) (lf 94561892663307) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 8412526040109193527340) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980291) (lf 1117012562409111624) (lf 13758980291) (lf 13758980291)) (node (lf 15570960560) (lf 8560036929110215540756) (lf 15570960560) (lf 15570960560))) (node (node (lf 9731940489) (lf 4832313355) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 7084369478396991160372) (lf 1450157) (lf 1450157)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 8560226081394077073430) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 1117010363385823243) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719541) (lf 8412580088802280210486) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 7231889363602151653384) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 999907981276201030) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 8043600157037493141532) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 1144031961552699450) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 6272586616372495335436) (lf 6778560549) (lf 6778560549)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 8412580074508629049372) (lf 11611185285) (lf 11611185285)) (node (lf 13758931077) (lf 1116998268757803072) (lf 13758931077) (lf 13758931077)) (node (lf 135805324288199) (lf 765688909849247756) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112709673787525) (lf 819754091852234763) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068262641749675245580) (lf 864785691287486508) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 9150593979034708475980) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 105557948628999) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 918833285130944564) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 7453151213295266594824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 909811794506760218) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873428) (lf 1117015860944044043) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 9150548930943806783542) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195727) (lf 7305766411889671651336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 8191291225207982391364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 9150503880653881835548) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 8412697187890150195264) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196222757368004680) (lf 1044912086746726412) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 647215) (lf 1026919677798285323) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1144008871808401452) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7305649325995941199894) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 1116998270033264704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846776247694688404) (lf 8486466143189543338036) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040023) (lf 8559964864919107715080) (lf 2040023) (lf 2040023)) (node (lf 3440925) (lf 936849888703545382) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117047) (lf 918839882200645690) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 8560199052099731406856) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1008892084880637963) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 9150611967044938924060) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 1026932871938015304) (lf 57729796874249) (lf 57729796874249)) (node (lf 15168258218) (lf 7231817312605183361044) (lf 15168258218) (lf 15168258218))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 855780697969082534) (lf 9150566939844758159404) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 15101206735) (lf 9371972933313251541088) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563640382) (lf 8191210135125922136086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 188425) (lf 139647037456456) (lf 188425) (lf 188425)) (node (lf 105015642841255) (lf 100060390441014) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 8560027915313891016712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 936849889374634032) (lf 3309867) (lf 3309867))) (node (node (lf 794641) (lf 7896017197248293535772) (lf 794641) (lf 794641)) (node (lf 106115691389105) (lf 963882476215304250) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (lf 3211615))) (node (node (node (lf 79174032212100) (lf 94562832187399) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1117015860944044104) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 828759098391920660) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 117653516009483) (lf 14026940553) (lf 14026940553)) (node (lf 1581233) (lf 8412535051706494795828) (lf 1581233) (lf 1581233)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 7231871359099246788634) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 1008926169741606923) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622839) (lf 918834384642572342) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 8560054936911655288840) (lf 14832738461) (lf 14832738461)) (node (lf 3473719) (lf 999913478834339920) (lf 3473719) (lf 3473719))) (node (node (lf 12013854883) (lf 9371765730346996776988) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1026943867054456890) (lf 15235326147) (lf 15235326147)) (node (lf 127558718603460) (lf 7305604284502109274124) (lf 127558718603460) (lf 127558718603460)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c20aac07102a9054e038815282f702340bd4179811a05e20bfc08d02fd111e03a8446889301d4224444380ea110a7f2c4011fc93eee0398fbaa09701c48254169810a041c0c281688ee7179c01b47638ee620143b1419d87ae0b0c174419b833a1b540cd505b830e06146ee4759a0b61d6287cc04f01ee01fa87bc5fd084943d63e184d6a17700940198444a083163c2c690bb0771112e03a844a8ebb16fc2e0875189f615a239dc75d0e750ed6166806b03660ed43a890408f230b340d9838920820ee43a8c75110261e423dfc7950f7d1cd641187348eab0b04073904105261d52879c08301ce0a6c0228096a1e302340e090e8a1df192433a50ed80aa3f6211bc06b046d1c96262867881831c9406050eb8202130c06f50e98202439e26280dea1cb1c0404d50e393da0ea450050d780ea435a818c7a50e151c7e06090310e3d438617780dea1bf0fcc2385055a0aa030286ec2c72081436e3d387b9904a1ee286cc08f05a6037a86bc53302a5435603380c10e3e208c385807d000e410a869c2fd01bd434636d859a86cb0d941e950cf80e60b5406f50cd83660214085834720ad432e1a183d2a19300ec04d472781821c9c3f188010cd9431e0338455086d1ca639480c0a18b030438f88230e1601f27f0c5c71fc11ea603387a8a1871c7c06050c18db60f5c2a58c42a087410c11b50bba1760302404c82710121a1a3aac0970e371c6c3aa43b587120ed285fc3d705d142f62e384d8a0ab415411c50bb8e4a1e4e3ff87928df3006406086f90de11d7e3f1875ea17301c40e2852f02a542de0fb82b68f5f1e543d747018e020302390c72101813f8606084d91fc21c7a85ac4eb0b061542859c58319bd0a060438280a1630e941ec50af905a1e1e41387868ebb1ffc3ae50ad8f961e5438e471b8fc61c6a855c6990d8d42a641687d5904e1f5240cc81b1031429e39380c0a14b056c19150a386120c8a3cbc3d90f0b1e5c3c250a1a0720c8284fc4e10cf1427635185870dc1426e1848320a13306fc1e950978eee1e7c84ac8211f81424e17f83e0a1231ddc3cf88210d91423e18583ab071920a641588291ff94236184838d0f0a20ac845c8150d8d40fe06380cd207d42061849080a11301ac39287530182199c11d50878506030437c8758a10b07b4309823aa107204c3a8470f90261c3a82bc0690182415c0a55081864208041c6507f90561e1237bc7510dee1fee3fd866aa0fb036c1e9507b864241de81c86c68e2f41dc38b50798eb241de82d82e6a0eb0c2481dd03b0d8d41ce0789060a0e3209438b506f8ca619d2836c2c520c141ae3a79069904a1d6282ad0550ea1419603590648e9b06a40c380c101321c0638f88230e291bf6073829b05cd1bbe3d780c10e021ca2004c74d0eaa1bbc37e870b0f5a0022391c72301811ea6060871f0e461bbc37b870b0f520026004807ca0cf204c3d4506583da08da831c3f30a3210ea830c0c10e3e1bbc3b282e6a0bf025c172905d8e2e416e4128766a0b3024426080de8e57204c39550578e56415640987228ed71bf43b54009801210da829c2510ce941463ff873aa09341243a647bb90461d3239bc8250e6d1e9641187a48df3209439046f382d61cdc39d86f30df21c843dd80c1001611aa827c73b0ffe1eea0bec08d02f941361e982d707d1412e08a81508e5b1cb43ff8752a093208c385504785fe0fa2822c6fd0ea9410e3aa80c10dfa1c9a0c0c08d030141060f68234830304740c0503f80ae02aa80dc0c701920f4a7e5cfc70d891e0e0468180879b1a647e543cb879a03641e547078e0e1e0a100d01b0f0907fe0ff82010d291c263849020a07b1a647fe87098e1220a281ac38d0d0a15427fec6990dc11c0e3628ffd10321c0c3cd9034a02340443c2503b864640e640b876f904e1dba81bc8190e061e6c1ec47098e1220543645035899a19e4819c2e107b140c637787c309a940be1cd86d6a05b1a9c218851ca0570c4c19d502982520c8a813c6530da5409634c86c8a04707e401b47978e121e5a810c6a50dc11de64158778a03f13ac2a8501d9052406e415876ca0330c1c19150178ae21b5a80ac147069d202e4058686a027138c33c47338d5a1b9a382c7050e651f4e41587d2a02320ac40a500f8e061df41a7500d8aa21a1c3eb881b10151f3641587cca0171cfc3b8c81b0ee1402617880dea00f1aac802c1470a3d400e1cb86d6a0030b6c1464fff8ae211e42504ffd8d8a3fee2e4881910361fa27fcc6a507520d327fbc1f7054e0a327fac5390a6e049a7f9c32f023204fa7efc4011fbd3fc608a813e9fdf0b9c7f6c74d10461d927f5c3950dad3fa603a84450d76110a3d5c7ab0ffe1cb230dc075098e111430d861f0d293f9e06880d7006d07e60fc81fb0d293f9603a84c7088501fe037807e8fbb208c3ee4fe38aee12a27f0c8230f853f7e04884c709053f7611286049faf02441fd8fd68b7b01d41fc84448b7316f406d85b89fb701bc26184449fb301bc07f807e9faf124c26084828457130c221421b8456086c01b4fd58afe3f4e1ce86d69fa30e5c7e7c57f0dad07f60fe828c8fe3209c3f84fcd8aee1b5a7e5c6c71f931b7c7e3c8151f8b20ac4144fc38d3a1b227e0c69f0d913efe27b84f9006d3ef618583a307153eee0fe82d904913ee62c1854f89d6153a7dbc43108c1) (ReplayFast.packedGroup 6 0x462440b87c109222664461c5750dad1f063c39173231512468c488170faa1f044618557136e0214044808322fe46344c2856f0a1e103420e895b12c6133c24851a5883a143a8d1c6bf0a75468635f836ea33f0bfc33a519d85fe0f9a8cdc30707520d3a8ccc3930dad465e189833c8c07107430151958f121dc485151938cc626948c8c5db0cad24562b884790ac5230e09480850106230c433818d0e7e20648c448c38252155c4db86990276230c36488170ede428c48a518f930a46362c28552a2ff021404484e909ea45fa8c4c557204a26da8c2c1390a1d45ee2ef85dd006d45e627a8562a2e70214043839922f1155e8b98999231216944b985a70b5245ec4b184e10ce6155c33c50d385da434a2abc83b0102155c3eb8819230a26c43268733134a0b5c33180df05fa22528c2c6330d3a1b1a8bdd173133246242d4883b010246148bd86890dae199444a8659050e0a8c8b68678a2f71b9c1d085570fb61e348bd5185a2e626642d385a90aae1f5c40c883b0102173433c91850dce0b5c06f82fd2317199444a51898aae1f5c40c91850dc945fe2aa89848aaf45cc4cc855722fe1a2c37251858d721ab44728fc1136145fe8b989990aae1b948b989990aea155c8bf89850aca46144b1918789c2174a8c2c6b90d12199444a86eb0cb23fac0df82870791460e3c4918190323f022abc085011216042d085a5130a25cc2758556a2ff45cc4cc808501121554275853d12e545ce8b9857d03aa219a8b9d17f10ce45cc4d28663230145ce48a917f10ce45cc8c0c8951fd6076c49c5173a2e6021404480870cca258c2ed86570dca1b9c2c083a108f20e3c4c2878b0fb2154a8bfd1730dae0e7444a86650cc6258c4d2841d0bb6180c37386591fef0b6c7fb517d8bb618028bdc085010e0e3c48a5179922a230c8bbc30907210f8617983e0a2e71ab44d886b90d2e45ca8bad0b522de1f5a8b9c8e5122a0214043830b072245c63c4916f90321b228b6c4c509ca037a84cc2db213145ae03587ad20ce4114391800f046d45a636a84a0a2cf15c42b4480787f2110a30bc6170fe6201a8b2c3890771458e83887a6a2c30fcc22b915f886e4576818807c8f5701a428c88050f56052a8adc45d00f945662f086569c7715e40d24e319c76184c718404f809e02b28abc08d0b4e168406f802502f545562d584fb0ac5454e0de811d02f14546304866aa29f048c0bc514d81d2011c246809aa29705e40be81250ac51dce2f48772a29313d42b451178a66445a8a3c57d0dad45160cc913ea2871ae43724403880a100c34a506987360ce2142d069050945062bb84a0a093412411b513f832e1b5a89ec4c3088944ee2be81a0a273169c37251378a66055289ac6890da544ce1898338a263132c225512f89621fb2896c3f90a6608aa1efc3df079144ae2ed85fea253184c37b9064a24f1e5433551258e5e411486e512381ba139a890c1c70791447e2bd86d6a23b0b5c0e390e88eb707ac141875b0421446e2f0865ca2330fb421a511782a600cc2215115846e005c21b51138bb61972888c4cb0885443e184838aa21b426c100838aa217123404c510986421dbc3cc83d8a20f03ec0cc849f015944162958442a20700d42124e4d82be3932880c2c10c163fbc11b50ff8a32052a87ec031045943ee0e190f58a5e055a875c65d0bb617a411650e583f208b286fc7ed21e9434635b86e4a19b1f444065079857e41e21fec3ff07fa1a52864c1b50fd9431e25984d4a1871adc2d286e4a17b1de43b6508d857e0a4483cc1eb20f20a0a3adc74b0eb5417e07380450536417a844d06302a51c5e0738717012d42162998448a0c71afc1b64373a10608d21b5c36b0d1a0dca379c0890de5417e041905e8eab020c3aa505581064392821c06b208520ae0359054904f1a7c8464825859e42223a6c0e50e99208e028807e801301b4004461b8802186a3c8c06b0f21206e25890bc9027022486f4811897e4342407c2cd2199202e0369084900b12dc831480380ea43aa400c4af218d1ffe04190c880fb019c03e423580d608d204dc08301350a0e043828282d702140b5416f810a05ba21bc06d086d025e041809688db0224236443580da10d221dc06d087510e6036843882db02140b6423b80d608ea11cc06b0471052e034814a88d70224235446f811211ba04cc08301310276041809c850b021c1424471811211c23fcc81b10151f3e40d87ce8f63206c3d8477d90361df23e0c8270f811bd640986f48feb204c3fa474b90261d2a3f6c82321851ede41187f88f3f208c3db479d8f3e1e723c6c79f0f191dde3cf87768fd71fb43f547d98fda1f623e8c7ed0fa11ed63f687b48e831fb43a047f3900a1fca3d9c8050f651bfe41586fe8f2b1e5440147e58f2a1f923e5c7950f951e8e3ca87a28fc71f8c40047f78fc61fda3f0c7ff0fc11d163ff87448de3209437847a1904a1e823a4c8250e911a1e4088686901b203c3434807901a1a1a37fc8070d0d006637f80188df71bec00c46f58dea0062378c6f10031437603590dc82d306a40b45001811e40027f9c05d1fe53fde0478ff6845701d411544838122120a059c08b016502be04580ae849301cc124428d811e0a320fec08f03f9111603a844482a301c40a8415780e2055a0acc07102b102b604580ac8157022c05540b18116)) (q (ReplayFast.packedGroup 6 0x4a0493d5283912e231410689a8a503133493fc26d0cf147b68f686caa4fb49f467781871a1949f60c5818519e549ee226845500de36442869262a4f30b3c6cd5277a4d6364a93ac07500de34942298d1ca4e70dfc4b5515f802e001c8af527180ea01c40378d3f08a634da937c15f1de149b635686d29d3301d4936845508b63a62936c07500de34742268d1aa4c701c40379262828305140a086f8a4d7115422d8f6ca4d31c2c3d28434a4cf458c04c51098d660df43694ef9860e44221a9c0d701a60d4c77c92658a7e1702931d2551a2e01c4037926182b634ca92ac15f02c2391a1dac07100de342c0398d1101aa034c012802707aa0e541cb83db051a05e468c8d131a1a0d1c1da4fb584761cb40a54faf9a76056c6904ef99f5e3ed43688ef91ea6492e28586d69f6b1b4403a806f004a006c77c8db71b8a3d4c28683331b5a04fc227839724ad3ebe0388faf02be3b627d7c06f1b2d3be61c2815f00ea01c477c8eef08ae495a7a9c07100de3d4669e815b1a453d367d78f511e9a18247a94faf9f6a3eb43058fae9f6b18343098fb492d71acc369492b87524084472c3d911bf1e7441948d1873a23921a9c35324960dfc35686d12422234446f81e10d5a01d4038806f0a7e25ac4a881471a6e10c492c899691bf1ab492586d124220dfc468835311be24dc03a807100de14fc4958921028e495246fd24b0d5a1b4492c48d191be0784468525f80ea01cc038815f02c2390c725860d1ca549760af81611c9d0d4e356924b0da2484429f925906a6265c0f0893686a7495c03a807106a6057c778843124b725ac0f0892a86a7057c22b807500e601c41a9525980ea01cc317525792a207844904eed82be3bb292ac4311a6d494e1cd8fcea4a301d4038806f1daa057c6c9524f9dae057c6ca524d80ea01cc2ec862ca4971ab4813524980e601c41df836aa48f0b048b552458582410a004c009046d490e0de90d6a48315cc0d2523f83d248f61678236a4771784313436585ba0d9291cc499246f0fec24152358d721b9a919c2c501ce1c8a2aec55d0f051ef6236866b0fc61ef2918c1b10216052a917c0690372429a916c4090d2948ae163823aa453063c2ab52278ae211cc8aa52258dee08da911c1910aad48861ce81a11c76045c3c1500d8616059c806521f8d6a1b9290ec69b0d89486e27992198d7e1a5290bc5790ba5485635c83bf0dd1484e27d8563133214ea908c3850da5483e23c84a6a41b0e7405482b6a417016c05952098122023c88d52079ee6366c2288f7aa40b359479c84511e75480e10e8340a093412403e52018d6a1b9a8ffc663135947f614d8e16a3f71e241c651f9812202342b98566a3ef03440668091011a1a2c35685c10ad5477e2bb91de932b198c4ca51f58afa400a8f9c57f094925863328960a3e302440479112a3df08943004e5b9cb6061c6ea51ed902e1dbc8514893910a02440478892a3d7424419148938cc2444c44951d7872a475a8f4c307025a0c8a8eec397011602348ee5097825a425c19151e789721c9a8f2c1871b99478e1d583cca3c3205c3b7909aa3bf024404584e1094947762bc81a092c30244047866312c14526048808d0ade452280ac6ab202944ee045808d2275475e045808f056d2516045808f057123b61ca91d691ab251447683a511a925161d183ab1289458625a9160a3a30d3c8e886c6a3b71b548ebc08b011e475a4b0d11312c14766048808f0cb5475e17982b6a397022c0468dfba39637ea8e9c69f23a5403e807882ea3ab47441a751d3869e1b248e8c7071041473e048808d0ea1473601580cd02a1380e0c581851c0522561ca88949cbb1b541f44dfb9cba062c6fd51cb830a061c6eb49058b0a24128e4c6ef0869471e02d80ae8cfb19f4340851c8407080c1028694a38b021c15f90a6a38726941ce80aca38312d41f9843b237f436c23851bd89720fcc309843aa377022425b87eca3730b340dd8722a36f015c07c82a5015d46d616982a1236707dc1464433821606c403487210e46415c3789083086608ea029c05300fd20a64148814a1533eec13b4ef3a15215421a9cef11de6182c762434b869619fc1a94e7985820b1473c51b18a561b928d7c54b08d51d863ca8760a35b0b5c1e451ab811e0b6c06f51a982461e0a3acc061006d0b9635e869485030afc17287590501464e25e8609086d462e0de811d02b126de29589b1899611224ccc4c723252616728852b1c9525ce189839b0675258e0df82db079124e63b8879a8e130eac38448e58afe02a40d2489585e60fa2433c21d067120c627d85648aaf045c0bc44918aae219c24889b10a8607544cc4557912a261424889b10aae26dc042808912c624e41cb918b133216148c687d70fb21f3c418853f12e613ac84e9007074223941be83e2a31712442a189b092c712444d881e10a86266244ad1a7073a2254332918b12c5469e2b986d6a3271004222518f81520aea8c4c6510c0145ce11087c0934b03ec05747c18c9a45f2248c557136e12442a9c817204912463ea8491134a155c4db8085011219844b185530aea15c48c789988aa712444d287870cc622548b986d6892312444cc85750dae462440b87870faa12444cc87c112c615d4042808922e6225427085d30b02154c4c2918b88f2464a8bfc4f50a1d256e1d2838e8f83) (ReplayFast.packedGroup 6 0x3cc36883f50862145428d81ef0f620fdc0418089010a33bc68f8d0d0abe48e23d8c06f00e63444160826d1a2907be0378d170da201cc68881e903e207bc68787ef102a17f42fc86c513510fde0d5904283df07c40f786fe87eb01bc0398d1100e2342c032883712ea00540378d26802b184c167872320ce10ec00a83f707ea415c1a483450d8a1bfc40a41cf80de171442781cf06a61ec46908d230ddf035c06284e7090a01bc0398d1100e2342c03a8d1d00ca15142bd91a50a2213cc2878493093a06ac68f8cef011212d407288c10ce234546938e790dde46f2460c06f00e6344403a8d1d1a4a393430688c1135d1ec62e28353039e01d403787b11b2615142858d098a22268c36b8cf780e601d40378d6900e234dc06a80250036009c199813f070e0e740c88343051a35246bc91252461268e012801b12271b5c8cc8397027d1ec63d881cf1226342449b8cf70c26268a49bc07500e618cc304862b03c2467c49b4d0980de34242868d429aa3113c6d54d439b8e113c6d84d0980de099c6b04cf780e601bc6b782671aa1268e25e8913109e073c3d889a306a6213c03a80730c5639a24d1c06f1346099c6ae49a3859e0d4c06b80c500e201bc03280250036139c338857b0dae0ccc09f819725020d0c1338649047234ac6aa8cf51076420c0d5923292270d4c42781cf00e601c40378d951aca34cc48981ab0a8a366428685110ce236446cd8d8107da12f430980f1248e10ea489c06f039e113c3dac50d1b211ec60e787b50f6120d62ec86008f631ec406b80c509ce0824039806f106a09e403980750c561214104835300de0194012801b0a1a181428586d7066604fc17b8191032e4a0c4608d6f1b8e353c68384bd059e0214022874c918318e431d89a2906b01cc104806f04ed1ed606b80c5039e1ec42738485109e0d4c338850b0dae20d4319807300de0194012801b027e0e740c881970c9e19243da9283009a1b2c40b876f118210bc4898cf71ae2358c74d8d42922701c403780650c2635046c68d0903560b04078829b20a9230646090a3122520d6104807300de0ccc13947b582760e7494186cb08ce1ed440f47b180de213c6e08d950a1a36ac1f6804d089e370c41a87b104da361a3d8c07100de34ec0d580731ad607a407887b11cd920d60378083010a340c6a681d5031e20d2736c2c100ca429c822814104691ec6039806f1ad60b040388d3b01a6019401280bb085e12d411b8dbd0e9e1bc40858d4d0abe1e0a0e7c84f00e23a343d88e6d0a1a142c73b8e9508a2073c705c15f1dc9073e01f835301ae0354062807300ca009400d802709ce19c436b8485066604fc0cb9281073a06441a1828d039e3d2c77f8e0b1e6a12f474dc2c5010a1d320e7c071039e057c76641cf83d203ac03880650582057c11a8eeb1d9241140e784bd23893a56285803f06a6035403a807300e2009400d80271d0219c436b8333027e060c0cb9281073a0d0c1468df11d0b057c7624df180ea01c4032815f1be23b3c3aa8eca9d0301d40388eec9cef3a347368e7708a2099c73ec07500e2057c75f4e778f62143473b8e8d04ce39b273bc07102be3af2739c7b90e9d39c603a807108ba115c94c4e6d8f6239b4738845d00ea01c494c4e7180ea01c49374e6d8f6201c422884571c97057c7254e69a54e26ba725c50d1dd11ec642780d7018a01cc3d88e4b08a2115c7558e771d3e139c24984851d5212d41f992af1d6139663b783269c9b0fcc25a80d701a6181c92c85c10b7e14442a390db0875392e03a87e980e218be0af8e4a8c5718bc344862a8f633a3442783531c9a396431992a70c9e26a42e487e90f6217dc2304e5980ea39a2726c84f08a21c6c7264e5584ce39aa726c07124b91ffe1368e828e37035c06284e71c9a01cc7388ea10c260b3c25e84850e364a3474d471b80e639c43388e8101da3a84167848501aa009c24a84970dae37640418e59051a39f414990650e361ffa726c4850ce2124c24e8e4d1ca939660698065004a0a3c1ce81791cda374c7428e5900760b3c3a64e6d80e2019407682c120c20b9c3b390710ffe06ac6e44e5580e601c40328e6d1c8639cc6e780ed1cf212d401d8e55051e06ac82a4e5581aa009c146865a9c9b01c4726815f1ca93936038928f1c993a3642780d7018a01d403992ad1d1e3a2c73784e708a2121474484931d1a3a54947c4b5251d4abe16786130f794ab6038925108a24aae28692a982be3b4a953cffb0d954a962288f6ea547004421d527b832e02aa427c07500de49ec4278d9324d64a8c2868e8aa54749ec0378075109e364c038815d1da939a61338e68a543062c0c28dfea53f00a400d929d8c9e109294dc6850cfe1472427c84f130b0d4c2a2484f909e116c93d807500e2261494cc50d1dc7057c7714985a4f6213c038816102be26128d2c4f30af6469294bc6990db944fe23c8656924b01cc03a806f1ad20b3c6dd484f80de49ec03a80711a6e133c266884f02b63472427c50d0a1644fc0ea81e1109e400c492513f804a006c254913f027e4a5619986d6a52707a4922527ba4f601bc2298455089a36bc938850d02b6349292cc6b524b1436e86d846aa5230e947fe528f859e184c946c3f30f794a2e1f9846aa513034c0128782a50f064c0bc528581aa034c1ed83d0a5030ccc1cb8386a4f7))) (q (q (ReplayFast.packedGroup 6 0x33bc24c8d1e8e3307bc22a86ef08a601bc00380711a16146424284bb0e3201bc69287b100e2342c0dc80d700ca03cc26b87c30fba46ec3f685951a3e020c2a3923919dd1c662e3800683df14340f746ef8a1a01c4723806f02be345a371c6930d1a14ea33ec02500360e641ce813e8c1f07b482145cb8c1648fa28dc2c720c90fde41490aa87e31d243b343b9818a006c8e186d686e70b040f4829b06e50ede062801b24f50dce82a809b085e1c641a2d083046d043606a806f004e0a3c146810d19ea0a4467c41cf8d3e043e83b9018821b0a4c14d8d52802b0a546b940078a36005403a806f0dde001c2e785d11b2e36dc0868dc5089e043a086c06f021a09b46c4410d804a006c489810c82870d0c041882a821b1b4403780731ada035403280250036009c2868dad0dae0ccc09f838703060e740cb83431a0a0a3402387551af9001e377801500de04340038dc1089a043e2868dac800f005428d86ef021a043c2e58143089a01bc0e780070f69073e039806f0a1a359a003c4af039e000c003850d00e201bc0328025003636bc69a86d70da206ac0798333069204fc16392810e460d0c1b941cf868a1b5c36881cf0693035403780250036009c199813f0a1a0e741468d76868b01bc2868dae839f0d1413681ce868b12bc07a8335a52a07b4163808700e201bc012801b027e143436b8d3503224a046a383430865073e037850d1b05050e28d85cb002a1bbc086810f01aa01cc0378065004a006c0138d6b1b2a370c368850d1b561b5c199813f03060e749408197051a0d0c6818d7b008e09b43aa8d86821f01bc229844f0a1a36aa086c6ef002a01d40378db5021a11642868da6821b043c08686ef00de01d46c98db90da2146c6db80f3002a01cc6b480711a6e035c06985110b8614344928da70286073c41e8987118a051c27588e70d72245c85183090eda41fc3e6902d066a12cc37383f7074207b41c5433580ea01bc6dd41cf8d3a1b1440b88150ede1f3428e84eb1162428c480414380de01d46db80d301ae14442e1892501e601c469b81ab00e635a46c980d5018a019409d833522ae356c6a4804d03d2021408581430d3a1b1440e88150fe61f3428e84ed0dea1bec3919045028e12cc11d867d0c29050e434814703a6239c1bb893a821f1bbc03780751b2636e4368851b021e14f44ba410f821a1bbc03780751b26146c6db80f3002a01cc6b480711a6e035c0698065021e0d241a283470d8a367c40b881d0ede1ecc232853d0b8620dc49286e31b7612cc0a1880907e2073c19a8d5b009a07a40a041cf915a428c47e414380ea01cc2ea860f0c6225c2087c06f00ea03cc0388d370356035c069810f00de01d40388d3701a600942d28925106e36ec259878320ae042c6a4410f8a7a170a086c6ef00de01d46c98db90da2146c6db80f300e234dc0d580731ad201942d0859d1142050c4ba89790d3242ac40b88151f8a1b8436e82cd068e12cc82b87230026043408790831012183c11d414380de1bbc03a80711a6e364c28d8db71b721b442d080d501a6051c0a188e7039e24ec1368d8507ae0f3c6cf41cf80de01d41bd8d92828701bc3778075002a14346d3869d0d8a205c40e88150ede1fcc7e287cd0cfa4a6c28e84ed00de01d46dc80731ad2364c0a182c104da36120a1c06f00ea01c469b81471b6e146c2d08d93002a050c37088e9039e429446541cf82760ddc43781d31281050e037807500e234dc0a381431b6e228428d85a101e606ac00a81cf00ca1d0c45b80c10f260ee41db90a303a6232c09d886e916f01d40378db90966185432489b48e8701bc03a8db7114203cc36e84b30e85228603a806f011202146d9855f1a911d0e037807500e234dc0d580731ad2364c03287ed0e461d0c45083351ab601340f486f4914301bc03a80711a6e06ac012801b027e060c0f283a506462282377c51b00ea01c4377845b08a23bb403a80710b9e22360af8eee8ddf0054377851a9073424485146ef8a1a01d403886ef08aa3b8a377ce0b0b9e057c773451b802a073c0388353133a146c3f789970c721a6c36288170fe220e422892ab133a18e4285888d004a006c36b864f0666264445b813f0bae1bbc2fc488d80e2392a41cc1cf06a626743f789970c721a6c36288170ede005441c850b0dae0ccc45b90a3121120e60e787ef132e146c039806f1aca203e3098d9a8fdf192403a80730c551fa66cc844f1b21146e00a851b1ce2146c00a850b039e01d403887e91322193c93747e9a4a201d4038926f004a006c13386d7066639f445b813f0ddf08342a0c39d1119146e00a850b06a601d40378d931a12151228ac8170ede406200ac01503df01bc03a87e91a3900560e780d7018a005422a845108ae07bc7558e9f1d5e173c273848509263aa4726925f132d07be00a845103de1c6c22a807102be393a0f7c01508aa01c40f783f582be39420f7c0710b9e497200ac1ef002a15041a9401583de01bc69181cf0a2201bc0398d1100e2342c68b80150b4a16742e585cf1a4206ac0799275095e1ec494486d71a1a0214085880f20ae34641a19284802b01bc0398d1100e2342c0328839133a1bbc69084af08a60fd407980151a4d0fd6038806f0356342a0f7c06f1a46261403780731a2201c46858d1701ae06ac2e78d211d3249d42578453089a) (ReplayFast.packedGroup 6 0x10a434e9245046e1b143a788150de21f3408481af0a3d20160858071000e04a422a925c8fff01c419a845108aa3b923f4c57b0a1d1ed62f0862c85570aac14647b18e9e08d23c9c5cf0a8e16ea3b3c55f02f51d560428083010e0354069806f004a009c3aa8cf319f20a341ce81788eab021404480c500de006c1dc91c3092e352a39ac2c50fd91c6e003812924c5127606b80c50036127427391c311851c6614d80968ddf1bbc22d845d1f551bbe7cb845f1f31042e00381610215050e2e281428c5f15c4252458d82862172207d071012d0ee60698025250d0ede2e886d683df056c00341438b8e213a086c18b01ca0262085c06f00ea001c038807982b634da00cc68f0a1d005626b87cb0031001e06b80d5018a01d4039807100de0194012801b004e001c03c8143002a0434273848503de0edc6d38d371ad234740dc83b90a161b5c199840f0cfa04fc68081830322020c072804701320a346a487151af2042c39a82c702d616343a643b98a161b5c4d18cf70a7e496a1dbc07500e601bc1db83b91ace36bc306862b1a8624dc4cb44338c1a0b04078916b0876004400b924487730edc25d807300e201bc1f6844f1a7e14640dc8d6f00ea01cc037862b1a8601941678613132e20ec21d906703be1c8a1dbc0d7018a139c2c086d107720dce2a283498af613cc28741ef821a050c03c800700ea01cc038806f00ca006c68b8d931aca34cc6c884bb0fd206e428c83ed0ce249e49038d810c2610ec3d781ef19fa441c36b83b722520aac6ba410d828601e403a806f021a364c6c8844d1b29043603c8143021a0d24368850b000e160403a8071002a15142838372869301d403783491b4e36d422c8db886930ac46d7844d1b8507be04182c101ce1ca200ac1ef028601e4003807500de06bc00a8d171b26364425d844d07da36542e883490c5e10cc67e462f80de019404180e524f21ca21a4c06f00ea364c0388d330a3212ec3d7880f087500560f7814300f201d40378575002a369c68e807500de0d2468084338dae103e33e83b6869301bc03a80711a6e035403280270106039402386d7066619f438d854303060644940828d1a920d0c6bc810b058e07b411a874f20e21bc42078098802b15d400a433580e201bc69a844d1a750ac62298d50802b01e40a1800703de005436b410d80de3a646904015897606bc06a807100de0194013810d002a34d46858d3f06661c6c36882670cfa060c0cb92811a5609b41468cf10686013469887551a5d0436037860d089e346c199871b0692065c1cb8543010e0b1c67f838701ca1d0a00ac51901aa01bc0138015021a099c6928d0704be19f429e8d8b051a221c1498d7e821b01bc15883b704ce349200ac5190b021b542e984bb018a006c086801504da470c24b833508660ccc0cb871a886706bc03780650f62345468f80f10112418219ac0d500de009c14783b71a1e345414682911a2504360378d251abe1814199867d0a7a08c4456820d12dd0056368810d04da035403780271a2a355467d867d04620a3400a410d8daa01bc07882c1021a10cc68d8cff1ab20d2402283348867034c0378065004a0fb4118839d07321c6c0bc8d0f19de34340f4804d0106050421942318a7a221a0f7c14300f2001c03a807300e201bc6b48d651a5a34446b38519089a113c6b58d6f0ba21b5c33e82670a7a0edc1368887021a358a0a1c07500e601c40a18e8503de010422e814300ea01c411886ef0c5e1c6238dc025003604fa38cc15f1da918be03a807124de174403a80710c5e1b4406a80250036009c36b83330cfa04fc1db826d03064a0414683431be11bbe0f7845d0286001c928807500e218bc2c0807500e20ee4937423183de116c0a18e8081370a6c04d41ef80ea01e40a180711dc5050e11881ef09c2050a0f7c45708aa114403c80070b0201c437781ef02be3ba41dcc6d10a8a01d403886d10a0e142c1b9c53b13461b5c35f8333070d07be74e871b1d3d050e003807908a211540f783730e321b4428584bb00e601c403d815f1dca3b0c4d186d707723bac1998def059e184c0d78143070d1d0e1a1882a8e33114403c86ef80e24aa21b9c07102be3922118c45508a201e40388e0a83df115c228807900e2057c7744079800e01c437781ef00f21434118837308ae0ed60af8e5286e701bc014801b0a1a142421280d7018a01cc0388d0b1a2249d469285191a421834273853d0a8625c436b924d0bb20ed435e8601044a0e1a118c02900364a7403cc50d0e3201e4037823109c23482118c6ef000e07bc38c815f00de12140388d0b1c9e115c24e8e531b9206bc118826d1c8908c6038806f1a16038c01d84571ca601cc721806506e6099c72040798e3201bc0f7840d000e01c403c85191a16393c22b871b1ca501e638c800703de12ec377840d00e601c43a184570ece1c6c7278e7503721e4c6ef84991d4e0fcc1368e8301120b0407680650e4601e48338e6d0876004c11890568f27103438d84850ffe038c01d80731cea01941b98e548ecf1d0c24284bb1d56124c75483f30ece497c21d47678f4e1ee4236474380de121425d807300e201946908d0b1a221d0c249849d0372347c67783f30ece349430688050f4e1ee423585470a964a24686476780de01cc68880650ce2349c68a91bd20ce48ca3a1c0830112)) (q (ReplayFast.packedGroup 6 0xc9a74cc05701553a5620e8d5c9d1b0bbc1394e85841a2b72697c5851a5d3a061d4909c9cfb015c07c80aa9cf3163c2c28cb89cef15ec053841f095139c626785c89cdb163c65a4755860e04b43aa818c9cd30fec02f84249cab177c10b860099ef176467b4cab8d321a6c6554e538d761a5233fc67f19fd394607892929c9f15bc27a8e4d80c2392e02e850e9c9340dc3634e4385c219e2720cffb2155382e1d48ef89be31fdc3d64def8b0e1b7230ac4310c721b2440e87f30c291aa618386a90dfd371e1d090329b770a741ec4db18d7a0dc26c6c5d92425362e1068d519aa23f026c4c2ff0cf1361e27086729b0b0c048704d838d66194c1bf86d29aff1ab43724d7d899a19e26bdc059016535e6319919e9aef0c1c1904d75880e48b26b8c6d304a619d26b7c6530ce535b602c80ac9abf0c1c6af4d6b897e41826b4c2e10565359e31a921c9ac703ec0564d61962e19845874d5f84120c82204c40907f6357632785fe92f317644bc4d5b898219e26acc30723d51d36323874c99e7191c6794951800e25426a8c3072141352e35b86949a87428c191830716cd350635d86309a7b0e544c34d3b82ce28ba69cc2a30cf134d681c86ca906f024401b813f106d34ce0ea8a1e9a5f161c6574d2d8af6107c8c24d2b8d3245ba694c37b06d5349e08b813e9a47001c4af4d1f800e2572490c0071241346e15482a504e534660df83ce9a2705948bb4b5ba43a2d6a192c3070649344617b82ba9a1f1a941d486de9a1b04a40b281a299e313846784d0ba1a619e2100c201221d34261d290ab2022443a683d0a3207242aa682c6b50c61340e80e86de9a0306f408e817a99ff42843654cf78c8a17fa679c6af0c4d33c617b8678936b13fc34a49af89fe05348d149a98b0a0fda495c5851255267635b8544932f45dc100909a93230e94604498785e60aea4bcc6450c01145628a8fc092e30bec33c496f8d3245c24a0c3a52101229e00388a6926f0884302492584421802489c0071099242635686e89203193c30048fda15e1b7a473c64f0c09232e34c869f16011ef625c87bc918315e491048b78a6246c2384c6a50e1122c603090f6846303c411848ad810648ca450c06b23711eae0dc87aa912f0b248b24887897a4542437c0ff1045150626685408137011404d42b188ae0ac2434c571241d206e074910a902703cc40d419d81e20672408c4b5102506ee0dd881090170b2c405410d8086043242ec6b123ed0d960e1836490ab0474921484f8752408241ec6130921147e0e0851e9077015c88341fd85b207f241bc3fb0a1d20a6402890e901f184c0044805810a021c8bb47ff899614ac4034755a0160c8a3a6c6af24211c6e1df92348e331adc37346f38d260dc2343c0fb016100268af80088b1b07b4915455d8b5a20c22abc6a70d3a1a8c676454188aa1bba28fc1250ab9145e0f482cd0469013e07b804e893b13d42b2449b8382155a235c5e5006d0ee634c8fcb0db90ede1fc822a86d30f3c8a183c88557179c23b865683eb15e47e941f1812201c41b4836303fe1a54204803683df07d4124410b80aa01fa032c6132479001e003816100ca07c40f7810b000e04a406b80c500e201bc1558cf103160edc27387ff1a76163428481a4876f001c0f7807100de0aac678818b008601940f8810b0252121408687150f3e0edc2c68d3b0dae126c24a8d351a720fb425a846c876f15fc0d242ab83de01940f8810b05561ffc19ac5090dad0c360d781ad07ed0aae06b80c509ce050e24f86d680cb07c40f7871b0216001c06b80d3018a01cc038806f00ca050c20684510096113c19a8d2d055634fc273826d090a34c46a080f1058212f4309830d0772125c6948d39020e06140d486f30a96479c2a38d3d0db216fa186c06f00e201cc696826d1a620b04078848505561b540328cf1094e062c3a6851f1a5206bc944855f1a79050e0f8807100de07bc085800701ae03140b08d35028634ec273849d090a124c6788d39008612d41f9810d0e2a1e7c236414380de07bc03880731a5a1c6c0858007095e49c40a180f304ce34ac02481e904da34c4160830d19e20ee44078d29073a061442e430d8286001c0c5829b0a821632118c18b0e3107c600381610462173c038806f03de042c0038d3d035e0edc186875503e233c2186c4bb00e201bc062801b093a470c1dc8d35090a125c69483ed1a72041c0c2854b08d6413c0b541f180e201bc0f7823102161c6c2e78d3d035e12ec2e28007008603940c5851f1a7e01bc0f7807100e634b4085860d097607c469581e920860b3c6a041f180de07bc03880731a5a042c30684bb0e36019412f8d3108660b0492285170a260304415830d03e21a1c3a2870703ca0f5c1a7451f80de01c40398d2d00ca09b469882c10e4241c438c82671a5508c603881ef00de201469d871b021615d493886d1000e09b469880f500e634b416084af01a6009436b82ab04623fac1ce839902f20e1c694853d068606140d4882b08622152118c1ef100a042c3ff857500e201bc69d84530e3649c4368800704da34c40398d2d04ce34ac0f486d70556012407a82c1095e01944078cf10536225c28f8230901f0aac062807100de019400d83b9015e34a424c81071a720fcc0d486f885570354038806f004e021c0418d2f055633c228fc2c10862) (ReplayFast.packedGroup 6 0x17044a888db12ea01c47a9816107e9236e4a8835311b60dfc93148c592a24c7c012801b027e15f4094895106a626e4462891721461db47e2909d074a268c49d5333918a0c1c0a393310756245a998c6a3201e4272062c0c5265f001c92b531d9db2057c6cb40c5818a4c74996c6c30a894cae3c39324a653059c85a5327860e4c02992c30907194c8e003894aa64311447d0531f800e261a98ec0c512a2001c68f83530d5a261e4a5858712bd25d64dc858712e923a61cb817891b7236c2c388e8818b03143588d1e818b1afc45380070d2e235c1838987018a3b0c1a440c5800e035c06284e7128e19944b88880930f001c35b86b101ae031498e84e7128e00a400d8425018a19944408fdd05f619ec1ca80ad0bfa261a98ec007083a15ec4a986631fd6220298dc3090dfd4c666b286131b254c5e2b786d6a62b0c2c1d1834c8463010c11848978366225a8ddc3932375026e073809a8b3b15b42ce52218ae648820a0c06902814c4e17b821d04f94bee2b692faa623178c221530f825a428a986c21d0575219e1cc8866a61713ac0b38550a613450c900530787321b5a982c5a90ba54c0e1849301825a47aa97fc26705754bf61e183c101bd4bee2d085d2a3df17648f752f98b0a408296cc65903fa18c27eec64f25b20e6c7ee82250c021a44286833ea5ef023404581a0a5eb0e7405482211a214bce20e912aa5b3348c210857f0c9e39547e8841d25ca18142ff82090d1e1a44344850f02664bc401b807101a603541e792e925b14bc60458091094d4bbe04680910ad14bb64cc913d09414bae0a68370a5d30dbc1268374a50b49e49424eef883a17fa210c4211ddd348e3278d2325cf08848be52e58bba106c2ff52e3872e411a91cc573247134c60b0815b1a61348e69192e18c9e19d2955c4231ddd4a9e348868906dd348e18082ff0c9e176c2ff86010846471c1048217254e464497088a71242001c69192ab11e94b86958850d02ea066a96fc37106de09041e7519b8d32466a71dc3971c754b760e383cea47348e42b491550382037a96dc4c109cd4b664538d1f000e354446b52d7950a19945c652d589ea13e43c14bbb9776315a803c4fd0815331635f90068aaf155c6624d03874a340c84d5261a57e19e22cec59d1061495692a92611a2d331e2188cc6a5a70a441ec52d1883613dc28752cfa1364b36148910ea55748cc13f8658a54f46448e292a703ee4aaa8fed2c716c126d635d89b49eab07f48fb4f259eaa47f479252b181224ac2965c3a9074a29f2964c3a507194b1e93c92c2a58b13142e051f78c5647dc7f2522182ea4882961c4fb24311d763ae8566a58304a469a52bf85a6196295ed1b50cb14aee169828ca09f031c82752b9837a054a95bcf591c420a6c79352b580c217fa40dc04710354ace0de811d02a14ac61fd8036a55f0fec6ad8482a55b16041fb52ab81ba0a32953c40909053b367668ba2880f101c241529d86e20db40e18152a38b176c32c5039a53a4a1481c4bb78dc240845db51a5818e46922a4c787101215241c6519b8aae4712775ceeb0ad105c60b8819e98231a948cd4bbb98220e8c5dd529d86264862844d08906d54a6e89e8676a17b35dc85e919aa53305cc2b251d58d32475481252718d7a49e434a5245a48a49c294ac3a516bd4a3e1b8928d82421a52944c0c9018e0f3a943c45308be364a942c6bf136904c60988036a5070c5418b8036a4f30c6493c528189f648e293dd0110d9549e618d8036a4eb13142734fc98d323f22938cbcb07562dea937c3a50dc242bc1c7525f82760d0292dc6bf09fe0c6c34a525189d6163c81651f3815247ca926c69306d923f61d288fd071d2d8e1d283a916c52ede3508bb6a48f0e941c5524587520e945b55243829e468a91fc5790dad046e08c811b0d2948f618d836ca47315cc2b15233a1360e94100522d86120c1c5b2522ba3c242aa460cfcf0dae15cc24140a181be028446052218a061592662c69b1989483e2758554a3ef1aec31451e7800e22028e2c6a11985470e1fc8446a00b163c80251bb8702411a8dcc3a907b1401627590048b4b169490f44d7a15a135a8d8c4e11b11469606585c2a30b198c56f51758cc22b0a8b7c661165d45963308acca2bf0e848e9462d8d761a54235c5e308d517962f2862ca2af105c287471f81e61c7a695d09d1a5620ba8a8c215044600da8a1d21f0cea447433951298f3e1c52836c0f520d9449635286ab1975442e06087e10b293bce35184eb0b1e3bcc370510797460ea466647f9860e1aac3fc50f782ca067a870c5d71011436e26485baa1230e0c9364ea189d6160c75090b4a0cb032c2e04fc99f921b2282ac69d22e9413e06d84e6a07313f410d50378e3240a62dd86eaa03b04840aa500b89fa352a74dce9b1f71401e27e86949ff7016c0d14fcb89d6160c8034f4b8d4231b279ac651242118b611f862c9dff0c1c1a74ef99ff61b22172c5d905c93bbe32782270c093bb6183869f06993bae26485c09dcf1a6434f869b17713b962648d7e96b742ac5ad4ee389e6352a767c0cb0b753b362758b989d9703742dd4ec98d7a09142ec86450c513af627486851d79239647286de9d8b163c94b4ec3825247aa75fc58707713af6814850e9d63082483d4ea7853a35da750c7d70f9e401a74fc51d1d371f3c3eb4d359a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c42938694a48b491453f8a8b07562aba922d2cb15120e8c54e41ef83de09f25ddd24517753aee7e08bb49bd72dd41d58bc49bcf379c14a82911bd5379e6f382931d754fee3308acaa53315cc94c53f98afe12829fbc3d7270e39fa9fad2a91b214fce078908ca3ff0b3c86a50ada3fe0ae226ad0ad09a94fc63579340a7df03ec24f9274a7db081432d53eb8752213c18389a3105a1dbc85253e99d2e056c770539d874a0ea45b2475d8b7e1d7406f52958cc62a7a61dc3a925292fde5fb8ba1074630ea932c67306a613142a1853f24ca16e482781c127394afe95f8674a7cf2c8c8518bd49e971a8c7a54ab18cc6198455853e58cc62a025b4c3a516d14f8e22a844d1b5d49962a19264a7c30584751539b8b02174a1a9d1d9273635fc33985810b9e0d4a729c4f31ca54f7e7e090111f794f762bd841d25e147fe00e802d23fd4a861cd923ea3ff0bdc116475d81a20334048808d0eb9479617b8674a06300ec81880e29cc31a343488626913747fc44d4e5782be3b426aac15d1d0d1bbe31984570ddd33ee8f28e5699f34a847304cf599f2355467a829119f5355614982951aa94f6e00e80c300fd4f5e6e685f51bb12176048808d0d164f5c42e53d98b824f5e2b68568a7ab0244047865c9ae714440a94d5385ee0ad267cccf91aa60a6c6b9523b8d6a48ea69ccd390cb14f4e4cc913d09494f4601a803306394f3e17b90ee803315ec20e80190c054f362ef82190c054f2e1cc821d05654f262d690d0a0ef1a7c83b8d76a78f0b0411b53c58bae1aa29e1c24904e54f062da86e4a77f198463153bd8cc232a29ddc661147d4ee61d489a298b3198462c539b8ce64e6c33a53b79e863b6c1a38f6aa76b0e8c7de83d91ad309fc6b453b3838e16ea9d8c2db2241451e1ce9146a21b0c2488653af8a563f929d6c3c702a54eae1b6837103864a3c90d815287c30e541df83e0a2cf459c9d4c49b0ac5440e0109102a74f015c0595285a50a00da9d2c6b70b6e1ba29d1c38704e94e862649158a73f1ad43144d3780ce01a40368d3683cb171c0f2505f87ae0b0c82f539d89ea47ba9cdcd7f223a1cca94bc585252d4e661d5830b07154e5e2f086589fdf0a6c0738feea72b15f4287513386f244ca8a0c4e122814e1e0c59386a7273d943068f36a49b1a2c92653618c1a4d82785c087010a3c2a5e4cc5517920eac5bc480f897a203a071c0e300f94e460d680f30e514e3e26184488f2f3ef41d18796a71b0dec1228274a7171df43e79389869e1a142904dfd830a062c6fe4e619cc2376a72fc1871cbd39860c38e60a70f06146fc53859bc6061c73248c9935a226c10688c8a70701b421787eca70300c409f537f805e1092874c5db257e43a29bec39703414dee101828ca33b0dec8ce43ff87fe10929bcc20320013ade0d68eb6a6ef05e49b9c01f26e534c6185838c9a2b07140ab449d893a34c468a4df7810e02146fb53758bf64d32140c1eb05220a029b9c03308494dc607e867aa6df00d4019831d07f94db60ad8dd49e3f12d425e8f1e8f471e8c38e536b94ae07845104a2b946a28b42c28a2aa6d317643218600a573047495c4ff180a23fc29b3c15702aa031c9b2c01f00fd4d8e263840108954d868b5843726bf00449aec017208535ae15f8d6aa6b707840ea8a18a6b34d6462581d514494d660f081d314b54d5e25f84b30b914d5625f866ea6a701a40358350a6a30e5417982b2a61343e413951ef88f2459a89ac56d0b421592691c11502a92b260e181568abb15bc2ae4ac782ce2b0a442d09b151d220e89a8a6f23de2b2c558863b158e221444186330c722b249848d23138e2b3434c934fa6062a3a9a6c061045947be8f78543158947be8f783852693078455051efa26a29bc319926d159a1b4c35986b115062b041838543158a051c99883ab151d44d631991ef159644d456383830da61abc5648637156144d61c18225226a18028f7d1ef26922b228f7c63323de2b1c31d8ab0a697178434a53498c722ac29a3c6b70dca16b49a2c4c909051f7e2ca816b0e6e1f7a9a1cbff07562ea29a0c5e10c514cfe2c880c0a67b09fc88753399ab6195a999c3bd07cd42f61c990bca6474c8c50552e185fe4b82991d33914aa287499188170ede4cdc104822526654ce699c8a1ca67712042b15339a646205c3b791bb13c64cec1049338a6774c8c40b8663139646ec4f1839505fe1e1c159827f112a0dec4fc933b0756282a99dd10f14154ce684d8a0aa66f193c8be5323a646295c99a8a59215618e4516533585fe41ba999d09b13c54c8e3a68a591af242aa98fc6330ce943fe1c283e8a1cf18cc8be50c586ee40aa85ec3772265403e1ca82fb07c93d4e03092b09c8b1a9485e49b98c26182c7bc49a38d4a403c810498781ea13524c2c067218925d607f806f038e439a4a7c4b507e610d249dc107035205aa102c28d040a195a48bc1b921fd231607d84c1092e02b40118482893b05840af8e44804f01cc037801b004e0bfc139827b0c9e08b206bc56f0939031699188c501ae15144538147018a0d4c2c086e9074225442c186ab000e0c1c1a7877b0f0e253c2b784f50aca059499288f491b70e5c8d348c5918a16044c248c5800e035c997921511ad0fd634e883881af4cb49918951000e035c4c3835281af035c4a893331371035e46280d701a6) (ReplayFast.packedGroup 6 0x21486a81b30e851ea608f811d097e12f425c8de11bb637747fa93628c3b013430e86bb0d7a055a30ec121023e4d2a076c7610242047c018824901da376c1f9c6230c4a1a52076c121023e00c41248de50c0e04746e590d50f5237c4677861d097a03cc0768ddf1ba6130426282571bba37846f183f30a96115c8df84368c3b37c430e8cee8f533794012802b009a037c3d48cef286203fc6ef47a98056009402680df01c2048408f8031049204746e590d50c3b379425e8607010a01340ab86bb0d2a18746f18457280a1ea286acde521aa0b14a1c50d5a1aa373a842c6e520871a2432b4fe18db20f4a7edc7cb28211fd60d78fe081df182c16782370eae1f2c3ca80ee847f00c402694290c0e1fd411f8dce8feb06ac016804d0fea021c0448dd11bba0b4c263942528591fd616784b301e6079c821472d859e1464309872c8a2f12cc168872287e318341388de2834f132c88240b9a08a1632026c04d1bc21fd467783f11bb6036c063807f00464412026c7f519de145c0268ddf01e60fc46ed91ff1b9e069c06d80c70962014c03f8dcd004601542228dd90c0e116405c92932109145e0268ddf0a2e12b46ee84b11bc20fc49d78dda8a2f3f6c677804d1bbe03cc28b80b923fe373c0d380c700a637340f4904321ab0b3c6f240b9809a377c07983f11bb647fc6e780db0112021405c8ddd1b9610040de81bf1b92375c11d851108853f6e7ed80851b9606f42c54fdb809a377c079851723fe373c0d3943321a9145e303851719de0fc46ed80db018e11144aac02300fd145e30383f11bb6069c06d8955088a26641fc8ddd1bb2022428b4955a3fe50cc6e74517808226121f8c04d1bbe0fc46e480f3037a372c04281a723fe373c03581c31bae0b340e28de10a2e33bc22a8fe08a2f47fc6e7806b009a377c1f88dc901e612bc0de8dcb010a069c0e18dd7059a1c8c8419067018e145c03f834300aa4d9c6ec85110c0b113488c43f1809a377c25791ff1b9e01ac0d380f307e214646f081c70382375c6e582cd068e0214391908302be33bc28bd1ff1b9e031c029851687e301346ef80f3095e47fc6e7806b034e057c67786051bae06fc6e5808507e2255439190670872114c3a4c7491bc525568ff8dcf0582374c05fc15f017d0fc60af8cef23fe0fc46e7474984e24db2302c04d1bbe12bc079815f19de47fc6e782cd04760fc6306941c809b01346e987f5017f504c677404d8fea33bc07891ff1b9e0b04a1e8de300d6069c06388871b9a01340f490ed00fe4f5c302802312aa0fc43b4876521061fb411b80bf0c0e3f6c6ed43f181e247fc6e782c1033a0ba46eb81d3037e066c517404d8fea33bc876943d1bc64f5c8ff8dcf1b9a07a4a1e87f519de03c41608de3018e37641f8804d089e37446ed807f0042008c7ed8607046e1d3c84187490ed208440ce828f2002375a28bc5171b9950f63fa9435a80233baa19c2cd28655066a208de4817f02fc8ff8dcf0c1a12ec11c8de1038a071c6e483471bad47fea1e87f58fea3792896c493209d42fe16282e8a10b50646f147f5a8821fd46f18dd5210a096c6e7508581b651040af8dc901d6069c03381c31bae0b440de8dcb010a429c3f181c51bc21b6c9aa86070c2642146ed47f58fea373c2c582cf034e03ac89691fe8feb019c03b81a7287650d43fa8dc91bae06f46e5808501d61fb46ea8765217d510625e84bf0972376c3fdc7fb1bc144b622b845d08be376c6ec912d1bbd50fe28c8438a87b37c4677543b9be250b2a1ccdd3286f094c6ea50bf84a642fc6e9543599de0b44a19cdd70feb070c2c5c15f1b9103be16784ab0996130c263866d1bc2377c6ee845f01de1fd42c584d882b3070c0ac463d9bb20fb431e543184aa09746e987b71bc537c612c8dd487e307b41638dd91b9a4f5c02682911be20fc4108504984da37527f6c45d1f6b11141fc8dd8847706dc0348347001a1c8c82b9083002608ea006c00d001e3ed207ac0f5057a0b7416d8dcf1ba241246e6851b1fda37c2918c2bd05aa0b5c6e78dd703da0d1c396c23b0e5a48c2a17c52b1bc14a3608f928ca85b057c677542b82be50a60a88dc8a837144428c941a9fc312c47f053d9a7b2170aa13c3df1ba9509603780fd01bd508e22a85cf1bbd50860c181788eb3021c164872287fb0ff43ac435d9baa0d746e4541f838a054aa0ed4011bc5506e0ac8dc8a83309bc6e9541781de01f2a0acdd3282709ac6ea541181ea13626f8c29105cd1d861ae8dd48c7b18246ec93d7089e464c6f8863c85970b2c14187610cd5183e043860ea81f258c6e55049a8164122a06c01700c9502e07a82cf08aa203a912c60b058250240079224a8130b04035904320c2079c0f6828f200237428ffc60b000647fa824ccef110f09946ea40038006003c82447fba75e37723fac089095a43523dbc2c50c1212bc3fd82c501ea1edc173860908a61fd4331863c8f6f0b143b287b7110d501e2978de0a80b06a49598dcaa80701946ed540184e237529ffc61307da12f421d53cba32a4c92392c0df0e4a1b929c3c3010cf603fc13e52cb8cc22ce28b2c66322c9396e17b93ca981f4e1c72d49919322313a5e4d2452596198c9fe4bb99792303c1d18bb8a7fb2ed462883a318154b2e3318b6996d22ddc1d58bc696d30ea41d28b668a632f241d48b688a4f)) (q (ReplayFast.packedGroup 6 0x1ebc30392a283a3096c12c8de308ae33ba05fc1d11ba602dc05f8dc883a302dc6e481b9001e376c28c81d119de10cc3a442438c2606c68b5935f087505be6f2811d1b9e02dc6e481b1001e376c86a8613097a090c0b78dd301e20d141a3846f1bad05be12180dd001e376c08e8dcf0c2602dc6e481b1020a013416982d71ba2375c0f6923107120d1c396851110160d146f0874f01e61cdc6ef879302dd090e0078ddb023a373c30980b71b92013412183df01e207646e98347284e375a1efc00f1bb612f408e8dcf0c2602dc6e481b1010a01a486a90a70e5241143d7834500ca005c0a3843a868b003c6ed84bd016e37240d890d5010a04746e786131055090e0078ddb097a04746e78613016e37240d8808521aa0d0c41581d9801e376c05b8dc9020a0094015804d01c203cc06f8ddf098a13046f087ab1bb9069e2e785ba823b02dca1d8dc8801f02dc6e4806921aa04740ec86072832003c6e78de5034e372c04281b107be429c3b587e30486375ca1b8dd3217e0ea43364243816e3724034941903b2003c6e781a71b9606c486a80851bca090c3128607023a0d0c012802b009a0d121efc1d9001e373c12180250056013407080f301be130c6ef434587a61b64372866d09961e5406f80e10e51069e091812507e5003e05b8dc90066003c0dc81a71bc1003e05b8dc9023a0d1c6eb90d503b2181ca0c846f068601346ea800f07be374a007d0d501e250640ec86070c1e374405b8dc9023a0d1c6eb83432812003c04283d5281d003e078940905d2003c1a2876888df0b5c16d8dd31ba203c4307444b9be2373a142c0b71b920094015804d0509076601981d908890a1688e81011bae433c1a38dce850343547dd8dd1010e26120ecc0b71b92007c065807f2859047605b8dc921aa0414019811d0956132c26384c31bc237746ef81b9011203cc82b8511088e04742658de1016e372425581b90986377c079810521aa131c6ee808920ae01a439487cb214e1f8c8228de50196007c303807f19de07646f186210472373a0ecc45f09b2161c336411d803e04746ef81d11fb233ba0e8c0b70b1504760198443285e03cc01984450c0e110c27f8511016e372486a8105037212c482b8085001a372c6e7812307e5000e001882a81db50dc6e740b79bca02dc0768dd305a60b546e88dcf023a1d3c0e886070a35074608e874f016e03b46e982d51b9e0b4c6e881ed280602dc06e90ba823b04746e580b701da374c16b8dd705a637441c482d51b9e07b486a828481db07446ed80ed1b9e02dc06e8033048614cc22541d181da373c0ec8cef00ce04746e580b705ba375c07881d1010a435425e90a70ed60f5c07890be83b304746e580b701da373c16e8dd705b237441c48dd707ae03c4140824f1b9903b607880ed1bc212fc0e8806b023a372c04290d50e46419c8539045009a07646ed861300ca20ac00b8343087614440ab41d9816e03740269116824301047da40ed8066048425984bd1bbe03b46ed412181e2074408e8dcb010a435405b80dd006601340908ddb0c2620ac1a190f483a304740d48dca824314e422140b788de376c6f28033016e12fc2598de11bbe03b629c822a816f04746e581a9024237940158025009a074406f80e101da373c035808521aa429c3f180b70cdd04862378ddb02423774303853326c502de08e8dcb035207442378ddb00661b6405b8607088902de0768dcf023a372c04290d50056009402681d101be038405b81d91bad11be6f2802b004a01340e880df01c202dc6eb80ed1b9e01ac08e8dcb010a435430984bd0352429c41587e306863f8433741219bca00ac012804d03a2037c07080ed1b9e01ac08e8dcb010a435425c846f0db204846ed861303521c9a090c46f03a2048408f803308e2112c35a934a88e311bc36c8de5097200ac012804d03a2037c07080ed1b9e01ac08e8dcb010a047c86a85111fea37840da854b01821f842cd446f809a02dc6eb846f029a0f4a237c4711bb6379425c84690056009402681d101be038405b8dd701da373c08e8dcb02424354019844b0c0e11bc9ec8de088e337940768dcf0c2600ac012804d03a2037c07080b71bae03b46e7811d1b96435425a846f1bc206a4042882b068643ea237c085036a0766865882a83a30764076811d024203cc6ef84c5098215ac0e8835b81d633ba0e8cdcb01e6377c2608ddd098a37842a584c31bca066c0788dd303a209bc31541d19b9e03cc6ef84c31bb6184c0e88a5083b302dc6eb81d91baa0d6ca0241d9895603b46e7806b023a372c04290d5003e429c391904520ce37940ec84c70982376c6ef8613281a032c400807f19dd076608e8dcb01da373c6ee8de50956021486a806b0e521efc85387e3232207642a58de10996376c309866a83b312ac019801f08e211bc1f78485084a376205bc11d1b9606cc0768dcf21aa0414012802b009a379430e80e101e6037c6ef84c3098a376c6f086130db602dc3fe9354816f03cc6ef84c51bc213046ee854b016e41443f0816b03b2165a30ecde5023a372c0d980ed1b9e01ac04290d50c3a1ea439190670e8614442998ddb0c264d7421d4743823a372c04290d5036603b46e7806b0f52429c3f180330e8637848828613088e376a882c6db21aa4d523a1c7a9006644c46ed8d1501da373c309811d1b96) (ReplayFast.packedGroup 6 0x294a14fc6990d2e262c34e8cb30d3e2e9c34d8cd7131a0c4c14f824506f24bac8a8429f8bc610fc14f82510c610a7e2f1843f0c4d0a1634c869f174e1a6c7648cd685030e6410e9132848f16dc92142438066008c09f423f8382436a11dc1c10f0508e61cb83e2846f46441ff865683b30b1c30741d18ae24c1a0ddc29f0ec60c820dbc66117c506c63308bfe833b120432b416f8e7605aa0a5c3ab0616051c8ea41218d761abc2a2411d8cc62ba207ac1c70b8103be23c865c81db02ac07d8ffe817f03ec05540bd8d221a241b640bb844225e205cc0f1017502de75a81871bd902d61cb83e480cb03cc897404d8726431201fc05b2561005e24b80b0801f12648e34003800602d2006c5c70b31000e00680ed000600340808ddf002e1444299852f1bb6378425781af21aa00fa006c017001a374c0078dcf002e1444a0382c1097606bc01fc00301c200fa007c00f009a1d840a84017801e01340a9400d8a66376a001c0b50006376c007804d21ad000e007804d000602f40064003801e01340018343285206ac05b40038006005c6e782c100ca379437b8238816f003c026800d816a35cc00640658c263792006c065096a12ec6ee800d1bc1019600180171b9e0b04078803f84863792006c03f1bbe13140068cef016e1144a118064816f000c00b8dcf0582003467780f1101e379205acdc9001a50b2032cdd90926139a01fc0030172005e0068cef001e0134032942a8007000c6e9400988aa505a001c0b701da000c3058de480070034677800300e601d40758dcf1bb6115c6ea825f1b9a00fc03e870b002e3792001cde523b218cc0068cef009a00240778dcf0c560b3c05f90d901be37441ad82d7010e146c6eb875321061f8407a80b51b9206dc1a39441000503d60068cef08ba37643ff944111423782077c0091bca47640068cef009a433c07a8ddb0496373407580ee81eb12ac16a91d9001e0134401843d0882377c07a80391fce091c11f40f5801a33bc16a91d9009a200c6ef845f01e6505c38887130fee1f2c32084d90d8617142a24009801203b2077c00d19de115c01f84ab001e01348b0807d1bba1c2c26487a51bc210e4a1f835d283500266f2800d19de013416780bf21b237441ad851b0f761c2c0778ddb097a0022077c00d19de3fb40068cef024201f205fc2cf001a33bc25580bf0012376c07781ed1ba246d40f48dcc8013115c00440bf801a0d6a05dc2c50e450036a0a88871bca4764037800d1bbe03fc02680bb0986037c6e6844b2802378c15e80f10c1607a411b910121060a443b48dd1033a0b6c6eb40bb9bca376c0068ddf2802378c44390ed0c79003622594011bc6003c026800d1b9202fc05d90d71bb502ee16084af08a61834a0887c720ce420c88a400d858203c4a008de3035600346ed84af08a64d82006c1ab058201aca008de301e2003405d90a70ed606746eb92251bc902ee25684b10ff500360448ddd010a372c0438dd1017606ac16080f1275e3f944cc85110c0e003411d834305b2375a05fc00f0b8e42e46f040b99b9e3794a0587b7068901960af835c802f1eec3d28065002e464a05bd0491bc502d6007804d02a6054428885390686378436d81bb0f22151c3c18dca801f003c6ed80b5097a379205ac0b5017e37840e881d9023a373c0078ddb016e372486a81ab02be06c467783f126d902d60ec811d1b9e003c6ed80b71b9243540b780b51bca184c11d8dd705ae0b6c6e98dd101ea146c6ef87570f5e46f49ff8ddd1fae376205ac0dd03b204746e780bf1bc2003c6ed80b71b92041405a80f301e2377c6e9828505a6052c6f28dd10e5e184c05c416f9bca05bc6e580bf1bc2157c6ee854703b204746e7800f1bb6184c8e041d9823a373c05f8de1001e376c0268511050203cc07881d11bbe374c06e85cf050a0b4c2dd8de51ba2184c2c68e7303b10a0605b8dc9035602dc6e4814705010d16a1a8de2850314446f28281023a373c0078ddb21aa184c415800f1bb604746e78613017e37840b78dcb004a00ac0268087011212446e88ddd0992157c06f91a50caa3412140c11d1b9e02fc6f0816f1b96003c6ed804d01ba0a0404380891ba237742af8de50b8619543098d0509210a0608e8dcf016e372403490d50e46420c6f2800f1bb64354309823883b305bc6e5800f1bb6151c2af88111bb90746012802b009a038407980df098a377a05fc0bf1b9e0744078943883a305bc6e58581050207641a18031017e373c16e824905b237440438607016e37240dc800f1bb601a486a87290f5e50fc0e8936c85b3487c84c41d9817e373c14082dd016e37240dc800f1bb614640b78dcb024a048c86a81050062245c39887af03b2415c0438089002237446ee843b0c0e092432a83670d2907660078ddb01e207646e983451bc90a0605f8dcf001e376c14082d901e2374c16a8de503b20d1630482571bc50b666eb8345001e376c08280b71b920a0448b87310f5e1cac05f8dcf037214640b78dcb024601a486a803120ae1d640088dd108760b6430382491bca0dbc8d086b90db625ea1a2c281001e376c08280b71b92245c39887af017e373c0dc851921aa094c0e88dd3086a03c40089056850302fc6e780b71b9206e40078ddb0a3243541a194371ba637540788259049a07446778dcd007e01f43898281130a))) (q (q (ReplayFast.packedGroup 6 0x428c58781e116610d5e5028bbf05eb076c5f1410385ea1b541ce8441020614fc27d87fb07f6109472780551aa60e641ca82a304fa0e1c13b86bf06ae195434a444189f611042c585aba6e6143a081c2f509f60e7436a861b0252143c6ec86d509f6186c094850f072a0e6417a853f0ff60fec458842500aa040c35d86bf070e0bdc175c2731f760ad2081c2f50daa0e7427d861b0252143c1fd8425003622c43fd93c919de14f408182b505d64e5c90942eb8b5616bc17541038daa13ec30d81290a1e0bd41ca8399073a32cc1fd842500aa006c3fd853d279214fc319827f05461cec2c085ab0b5e0a1c3ae8103099a20c4365881f0fd617245988c2717c634246504831966e04b451f473b89f604a428783fb084a007c29e883102f219f682786788c371b541ce8395073232cc9e48cef0a7e14f431984fb059a3744365873b102e1afc3b787870cfa14ac48b88312426186c0b285e1060a1964191827f07222c1233ec6330daa0e541cc839d19664f2429e853f059a1b2c40f87eb102e1dbc6e8873b19de13ec8d185ab0b5e375c2878441048619f46ed8e4f00a2015c6ea82eb056937562d785ab0b0232cc1cc86d5050e0a8c32a875d2586040c18284cd064637526edc4fb073a1b5422086bf25de0e5493c92c70caa434c33c92df087a099c15a4dd78daa0e7417a84fb1bae37669b9858a9baf1b541ca8399073a32cc17a850d19de18cc9e4853d0a7e0b346e8873b09f6468c2d785ab0b021b2c40f87eb0ff60fec21288b10036015492a825b04da0ad414386550eba3504961810319560c14266903b1bab17245984dd1985e2c3c6838bbe8e771cec6c6c9dd03b62cc239dc73b17c623e60ed8a048e770c24683903b0d3e2e52166ca3f185a076c64f42c9859a0b2479842f5872a32cc1cc8937083a1b541ce853f2792106c21184fb25de14f417a85810a5a176c34a830526b21cec51f81d318591cee34c903d0e762c3c9808a168e770e941d488f923f90bd636a839d19de1cec3448d8c85d70bac17a875c996732cc6e892e69ba728540f08a2c9ba3193c6594dcf830e1c5a6e6cfbb2389372e1048940926f193c49b4dc9874a40f26b9c1bf229d358e9098cef8a5e454c4184ccb9ac62d2a5b4cb6927f932ce1ce8399072a1b5429e8cb327924d62659c53f0a7a19846588699199632cc2c0883102ca33bc6b1c1e1162d33be3309025102e1e1c6778d0503aa2832682c3a5264933be3308d3299972ffc52a9303169532ce330903d204a207c3f58cb31ce20e9460d4cb38cc22f5c7388bfe9963313c0acc1e119b9047e08f81588b17162c2b44c93824605fa28ec4eb0b1e14725dbc3ab21392e861d59020972f1a7c34c8ba0882333242088c92959f194c8f24a51897650fa4c6c6a31bdd262e22993e2930f12cc4c3480b901648024c2c4b52515181625786048b9b17349f749818c8e4fc24bdc57b22ad25a61bd83e092cf17849cf41fb83f64dd2071c03b01c524ee0c2893a924b1b648cd45578d86155a48bc56f22f1237e35b93c09143020c6fb4181837a0602443c4fb247120ee7fe8bb690570c6c9474811896641b230ac69d0c29203e3519004901749648a145578d32155a401cc6718f2161c63941ef83de09ea11fc55f047d200602e90228ffb0e7495d47fb80b60fec24c84248fc306fc8d543dd87ba1b5a379c68b0de51ede93b8f748f5f1a24348843a88d704e4099846a8a37487c28d92008f570f2c7b547a98afe15a40c9862e8f4b1df41a647a3828e0eac18593308f271a8c1d290b111be1b823c8c12921ed1dae1d181851a611da62bb91868ec7395c6c747618b6642122d8c0df0b6242123acd14b0acd1d5e2d886e48ea716bc94c47518d720db49d683708e9f193c9734749843a0e641a082bb10764c1a3a1c6d507061b4c346833a8e77193c4924731810e421a049c0931bce37a2201d3d108051cbe32891088e5b3b040af8d648e5709cc393c2dd04911c4e2c080d68e23059c69846f7862640e233fc3a11a610d161d083448cdf0c2c404466d8b5a13ec48a4641808e104c3d180988c7b175432c40ef81de1a3c8f74627a3c24092310c3a52139187696a819a8c1f1dcc32e45e38a5e4ae22cdc52f1a29166627a847922ce143a076c5db01de239c4348059055203b22cbc6350d3641ea2c6c82d0f0e1f5481a458b82f205fc0e085628127024c6f38eb905363b1a2b5c09305263c9229cc4030885146e16e912089ff4dc403f44c78c9649ca25ccbd503c22ef225bc3a307563082256c4c1090511c625b91ae80130024257926888df068402b819e88970e5498b4441a7521d420bdc11702f510f602b8d628877100c223443396c62dc21ffc6650cc22b6a1f8cc970cca2b7a1efc5a325310dbe23c865a86cf16e40e3920086bb087c688435b85de19d216cc41f0fd10a161c990bd00ba4312050c28501421a6c665920101421a6c665869f17463b2416c8cc8868b09fc1c542d98d3e02845d18285078e0f144c0869d195a254434b86630cc22b6464993c121a6404c39240a1850a430c34e869b19621a7c5cb8ec9195e1a5c37383bf18621b942d485a7078a25a44b38663159e074c0508a42853f0e740cf42858d320a7c5a4828519a61a6c66b8c790c7619fc10693cf15c10a7e34c869f174e0a7c85e8c4306260de483482d383a6) (ReplayFast.packedGroup 6 0x120a00dc92107ea034c00d83830fde14f499748818d26143a3f7c39b01ab230c2a2401b8fde001c4ac88a701aa40d4094812d00362132014c9530cc6479a00dc00712ba1a6c3648815102e1dbc99788f521360c24104801b0032251c0fa9004803715f434d80070052006c4a985d7041a1bfc4408ebd073a3f342125039815e066a81ac0070fde256406a895d0d361b2440b876f114e428c47a5023860e1a941d48d0f105a20bc3b7877d214a0d3a802c66523cd3fee1d192d31f792f961ce82b2922708246a846f3873a463a1e8c21d04e501d603a807300e21bcc8d140d392420f4420680d312d60fd60e9891281a7229c0698d1f000e495c9318129000e14f44a583f511e925ae09d839b272a1a4c19d43d180e201bc931850d27e9034e069865312d5034e32980d281ab150c29f80c481a70354069926d07a22484936807500e6001c46b895f07522f9436986af272625625f2c07300e24eda48ad13f0d1e24524c5c05f1ff515062a08dc326423eaa2a0c541131636e254bcbe50cca2a5a7ffc663151906c60d88be29feb0c2c1848afc9fdb0f1c9d24fe7a5fa1c627f0c1c7243e0f2a67dc57f0951188e3118cfa9be7061c0c280028c47062c0c28df284ab095402a824f00fe43e406583f9088a110c311865903fa005415d4fa58dca0f4a719ce331f4a122c7cb4e01810602247004fc78d2a101e2ad84c9080d0f3e06683ce9f6b12f421c4b978d3a2e5a662cfbf0a1d225e66292848f1f1e9c3d08414836706cc44b83890f1e1cdc0b64f838d2a14062818501006d3c9637385c2881f103c3d34ec989ca19e2759c1a903563aca763c5e90512196275bc1ab03523ada6aacd551b1d3ae61cc92029d6b140c0934e738c0a458c8a648b7810a43221f9c8b707e6284a736ce6d19bd395e2c2858318e1394e8f086c49bef3f047e38d0e93733e0c4dc8f428cbf179c240865e877f0efc1bb83e292e70de44b94df18d1a1a443144ca59be232943328aec9be3198c9fd4deda74216ea6f0c39d1bc233c46f64def883a24da6f6c0150a89379e2f482069bc328fc330874f14bd00561ce853d002a378429f8de714b3078452c4de783a637826f2c661192d32ce1728cb29bc3005429e83951bc214fc6244de1872a0e7400a81d50a7e288a6efc1671061340613f838e93b32c4c4ec8167160504960bf817d1a02049401980db088a14ea6ecc1c102f927e62f08e52804b07845264015804a27e400a91ed0c664792429c8650cc2214a6e4c9f30cc227ea6b0cb770cc22dba69cc46922251bf604d905d0df927e61ca853d13f22f141ce835693f30e541ce89f903aa2802649cbbf0cc22f1a4fcc39d0a7a076c6f0473b940a1984506461b98762f72012c0250a7a0e641ca861b03a62c5230dc1d5004b0e641ce853d13c60e54012442b8c92202a172c17f024a00cc39d402583c2276200ac53d07320e7400a861b072a10ac36a8399073a00940948015114e13cc28782e5082e27e439dc6bf192605f468080db0382490c0df873b088927e627982d90a1e105c8ec927910b62546659921a90b749e401b85e924350b9636a839507320e74012853d0252186c00a82e51ac2216c430c1d313b9216e330875c9093062c0c28e0488cb00749bf42e5914e13cc28792d1084610ac8f882e488572bf44ea81db15ed005630d8129004a0e741ca86d5002a10ac279850f25a2108c232892105ca04b44f74465825a2122172c4f324f2486c172917b196605f406d81c1088a490a215c015073a0e54215812d143d10ae1ca839d002a119431d853d004a216c0968a1d1436289417b842a90b70e541ce80150daa04a4279850f004a1adc69c91d90dca1a442f385e90b6e14bc0be8127025204b44908661006e0b6450b4465825a2852215c5851afa39020eec5851b9100560f0853d073a254430d81290daa04b44fc88610d7e13cc287801514aa108c96892790bb61a5200ac39d0a7a04a46ec812d145a07740b086d509e6143c206885b10be04ac0978309072a18ec3658cff103a082c3d9846708ca00549e7936a802b12bc330842b0029376629e839d1bb2377c0968a0a9bbf0e741ca839903c2377a6f1c12d140537661cc853d160e0e641ce81d513ad186e1ca8399073a37646ef853d0c3637860f08a0a8c370e541cc839d1bb2377c29e812d0c35377e500812d160537661ca839d0a7a376269ccd391bbb3f5c32b4dd99bb20e841d5871926b10a0e16381ed0505376e1d18dd98616375e0ad91d29bab472c4364dd1805604fa6a9c209106932ce348868f029a049a45bc3f321c51f86109821f006d0fce3f088b7144907fe0ff83f3048a0c7245bc3ab13dd22c6581908f15ed20c61d18d308fc30e941d189fe8ebb2d2c4f281db162d1cee1f983748c5f194c932461b83b62c1a1abc1e103a6282a081d35903c24e72012c53f073a13ec30d80250b5a15748a988b72345009636a839d0206186c35f84fb072a009423c85630ad2162c6778356804b186c08184fb0daa0e7467782f70d7e489c1ca847923de162c01281230cea096c1ba92890fc2196a30dc399072a0e1c08184fb073a1b5430d91670ad21fa48a9925521f243b4317461b88f2040a220ce8702b63b421abc5af02464b7a081c53f196613ec1ce8399072a1b549e4853d0206143c09482cd26b2409440b876f06ae)) (q (ReplayFast.packedGroup 6 0x280c0ed8bd496db2ef40e98a0293e328d40e98c2089730e041ee8b8b170e27c45b6903d0b02076c33084b9170904ee8fa813a95f32e1c57c844b27c92be65c28699170616143318ef9150225c6266897089731da45bf413b87020f7457c8c5b097234ec09d8c19204a1c2440a85851246305a634c8030b0a163c634413b861615f47e091d3102e056c0f0876f0f0e4f9c964839b027643da69dcaf909720e041ee8c5b1a763166384858102961da429e8c589a77052c88944b987020f7457c8c5b17ae12e481e85810ed23c6a62dc3811842316c0f08c8098b72f7418591d3028e14f46384c3b815215fc0d04af9970e2db457c81e117092be681781f50a7a2be25e7c5810ed12d7e0a3830b07562d7c80a492387563f1483f892320412e060a3933096bf1dec4d18787124716044918d30944f051c2c789a29247059406b49138aea3faa0ecc3ab06161a646fb8fc1102e20544108709035e1e1c3bc879d097e4e641a690b101e2076230dc577260d12de69d8c7487bb0f745b683dd096e2ef21eec61b074630ec5c543938dce0f041e1857b06060f74392438180ea0e02039c2db00e50e061c08c830726342a181c30320250e4e1c08c8312460e5488f93be8703248c5c086630cc20e041c98ab1200a2ad21c9c44b072a447c62d438192462e04331866123ea244c1c08ab1151a15ec38d816723322a0453691b1156e41546f68ab28703151c4918b810cc619848fa8913072a447c5af8bcf07021a6c1c99301163d244e4e28913144d43ee93a905921090e0617d83809f0704b483a4ded8e3244741d088269703248c8fa8a2f17ae2e04630c1d518f52e0649185750a7a1b5c8cc839721f50d9e90f83671bd92d7e33088d718c1248e88a8b81222a3e0c0e98923177a2c34096883923da1a6c3198b5e9f0744548978f8303a64a527c1d12f260e15ec7c181d3222944be88a81d318352e060e98c1e96bf202c60e4af995f22a045af8b81041a478288ad1151ba6451c8978663153e078455b512f9836078463d511da3b218cc35b87190cea402e372900b0ce5445688a8a2f0cc619844e28cf1144d44560fa911512962ac21dfc6e70dca0efc039511583ea2ae4332894b18bd444e29e8c6aa21313ac9e24b8197123f0c5c0510589e618b287dcc83145e31ac59290f58d3a4c0a878c12705b200da1e8c5ad07a143a635a86ec86bf0d7c13945b58b6a037a871d1d92131436e86a850ea1b31e0c9be50d589e615124a9c9532031434e9b78424a19f11e48ac50cba0da0dc247ac39d11e909d613c8275219303f403f4973827625ca862d3d10a7140be2be902e9fcf237c7f34cc581f202c2003c007198914060038500912f001c44b485b800e216a400c00710011f8600387e088d7001c2354d85800e3612307c0070c1d18b6003862c9fcf001c7f35059800e416201fc007007d0ff600383fc9ea7001c7a94725800e1c9285fc00724e142ee003917aa013001c80450a7800e43a284cc00725f9221e0038886a123001c9585087800e4b1a37bc0070ded420e0039282a0db001c93c505d800e454241bc007106d415e00390d8a093001c8d55045800e434a81ac00722d9402e003911c9f7f001c878421b800e086a06fc00701bd00de00380368ec3001c7df45b1a77e320a131c2630cf10dbe2f3900a816b001c8ec847906de02d48028761050e434c80985b0a00b11e41b7913f040a1a247ffc2db0dcd02d600380dd0196036c05a4fa38dd61b9434586890d7215944b186589ac7199455c43d18d6e358a098c5a102620f44375868b0d7219644b191349f3b0f6413f82e124193e0e3308c129e3719845e74ec38ca642426c5cd83170d25764ae8a329a531a3434883150dce400432c4d1f9906342e3318abc92bf3ffc5eb495d83aa31fa489c00711da0bec33c8feb09c6137424a92fd1226195a4acc9c503b62ada0a1c39905ee19e40a1930c92a704a4468494b800e477c2bb84e10cf2174c2d485a71b09251e2f092d891eb02a415c48a7800e44e48b68d0a877f0b6c10288a726f101ce32d80730cb10e4e185830916fe2c7c1c983be8e9319d447a8672870325c41c0874891af192446b4921800e19cc33a91d9210a195c88e89138d121b9a47ac0070d7248d488e86e491af48ec7ef9158914f1a2c20386e4909b3e8c7ce854b1e351dce059920b00ae143a209c0070a024cec01b43d18d1204c2192c69504ef001c3b941318b421b92062c007042a45442f38f82816b11fc2d840758ca60d4a039c5e7268901c61ce8a8c80df001c09b8130804f04540a9401ba51a054a003c01b000e0e14013402987da104a003c01b05fe00a468f853d0aea01c400d807300de001c453894b00ea235c1bd924904e6257c47a82090c4d01d67e188150ef21a74003801b060e4c9c80a884d074202d2038d199003500a600d8029000e347c1bd838111ae0314453869f09e60c1c761800700360dec46b869f0702229c993884d00e601bc9ca807104ee4a7c20e86f312a6362c8f340718036001c1bd88d70702244c4534029a4c6347c2a28007025201cc037827b04e618cc104807111ae3f0440b876f064a229c1e88225005101c600d807300e234a4924807507424ab44af43e9872e0fa21e8c01b00e601bc17983d0804f006c44a91bb004d1fbe2b686d687eb15bc8bf40d38a8e) (q (ReplayFast.packedGroup 6 0x2d422dac5b70b6946ae17b919aa3473eec13942d585aa09228c5c22511cd40e60ab918b1a46031c81c4a7f94fe198c5bb519b85660aec7dd9308a33305540b88156a327107447345dd8c064f742ee8018a31f0e644614d33a31e074c6998c448a3b1a8c28e400d896200320f2c0f303c93f8e2708fe2990b0e046424e01810a380208fc361023d25ee27b897a9fdf0b047f747df8d564e2a0dac1b50fbd002622a8008a14f1a7c993456b85c215aa2ccc5710b3101960d78064801b06bc00641e5835e07926a9d1f1214d19163228d531aa1463e50f81e114a9461e09689faa2db1a4c195916ca2ff2f247b5451b8c921ad490f851b09950f3e1cd925e819f033c1e74391a0220e4202fc22300be0d028bdc69322db25ec8b65179970e41741a0516d862a2e1c16c9082a2d7051c9c44e3b8af238ec08b937ca2cf0c2c1c850a9809e42a28b1c69d0d3e2e6a38bc2c10e2d39b61e581c89a5f34bc73650d18b6e43428b0c6611729455e84d8d7716cd45466c781611d0d2ee6052835c8a6314c45dc51358d3644d28a6c9d9116104de61783a317d501be09b8223042a01ba09bc39b20d20d0409b908280df0e6c03790830675452e3319244a287198c4df51358d3a1a7c5ce46f78dee0aca09dc6c302751bbe20d8315170d0ac637782b11b4e11646da5131a50e365422b8f748b5f03ec6b6456989e615bc2b1856918e616bc8a750bba23a2b8a819c6c30c7604ea765c0c924e9202e319880a9bef3f04410879d1bee12fc8dc8d63835e41ca4bcc115283d255e06c8eca825f04bc4bc86c30a8a28c435c91d90c6631f489c895701bd016602c805d034933de2ec862897b32c9c33d412f97b204ba651c5ad0ade484a63ec3c5246931ee112913287d30bcc1f44bd98c66177e2ed917d22562f6472a8f530cad089e1138217006d17762ee85df170d0f6e1ed86d6944308948be4979825e1d3c361812f1fba25e4510857525c20e7c36b4c5f873e230a5ecc5db24b52ef658383a5162925e609786c31fba4b844bc9358944318cc72a91d906f20c4c1128601067a17745c34979825e25e45de92e10c6639548ec8a2118be4b94955876120da00dc36185450d7e05345ec83a125d245f262fcc130cca1d3c54f4a218d8604bc7ee897925c218cc72a91d90c724b94955876120da00dc51086c325ca1a642a286bf029a2f641d083a523420dd4129929b135e160433b84cd1df230025ecd02510421e745ec4a218c7228840ea8c4697b7273c3328a3c97b340f42c091a320664a6a37bcd6d056d106601b90bb083217fa10dc21b0bba1bda5dec12f0c664bca593c4e309ba037a4bcc6c30a8a04bc67b897900c217648ec863325ca13cc85f412f98fa04ba518c6b9078e16a437449579b0a2f6a313d02510421e7440b8787074a189c96690b0825f04bc63d8bbd0c6644c48f289570c7225ce6b18c5e92af328c575412f9af22ef45188973226a18d4248863b190e255c60e8c6d164e04bc5ec51358a7a31ea518cd79177a18ec31a8c1d03a628c2577caef0cca329a898c6331b0d44be51d86651399444e5548665185144360e98a5c98fb4764319874898f731f4886863918f60784886863918fa444a88ec665193544563328c8aa22735e460d510d98fa2ef46bc8c4d03c2336a651c665194543de3308c8c98fb2ef431a863b1af230740f08c7c815f007c05750a189e614ea832c63919d139b67368cc888df11bc057937c8ea713ec3a9501389063c6e01a828c9de70fd49bb80d69d6313d42b78ded8b16045c2b44d3b89f616bc9214d0b872e490263fc0c7019616fa63bc0c720c931ce27a869498cf01442874c5b878a037a15cc01505712e1e09e8b8698b317040e08568899718ac31484cb2621307e34c85851df1305e170867497b7139433d4bd38cc6264a5dec6330d7a09149a04b8b861208248504b898cc62aba41cc1c701bd17b608b817e839b163c948412f839a3f0c410879d102a3f1440b876f0d3a20e484d9291074a42c42f6812f0256082c2c886df017213b437a45eda13617b498d4b87826a00da49cd09b127242c25c1c16526552ca62cf847f0ac52be60998006951b04541b8482b90564a72515d06d0d29259e4b3862d83fa4e5a27ec4fd0c5928a61838eb08b630e0409d8c8919062e245ed84b70b6228cc5148c7f145616361d592f90b0a059c2c64a29870232246418bdb146628a4515cc770896342a514c3ab02ce14f47798c6e8b6312dc09d8b8917b6320c8178b291a160bec1c08c89075616c490686f304fe082488644b9872e48fa25bc13b096e31fc0f08c1e896f04ec60f84b703a628ca25bc13b1906198c0fa8abc827704ec25b84b915f20e048128817102a1e1c5148a2b07561c2469885811246059c0a58c670a7a07545c14a2ba04a20547e28bd714562f543318a8d08962f4c97c8b858742403a515c5750cc63fac5464a29a04a205450187091452248c5154a29829614f45144af9896e0e0457c8c8496db198c55f4af98cc2198c6328abf13e315ec7f544b9896e12e41c08af9171512e625b8575170e198c7f58a80896f04ec1c083dd097227c425b8b6c970705940b380d718e52db6812903d1706205c40a8787124634c45158167182e076c63944b789720e041ee9025102e20543c38b6d124634c462c84b693e30e044f84b83977a) (ReplayFast.packedGroup 6 0xf6407882c505ce1d946fb93df071e237445b4df796ca241c4858df6992b312c5e28b750d3245c49cc4b7b80be0e0c64a83731cb609fc8dd81e1189e2dec62b8bcb0d4a4e643c6883325f21b846208581122a19846164c9586e6396c13f91bb192a078474b5083a2c22ed274bcdeb18a239463308c2e9bd7409440b8787192735849cc8c92992b09fc0f08c9519ea2f345be91830715325681e90250b02161440b89150f0e2f0c9cc8b7292c325849ce8dea86e70dcc8dd8c9522a2078452c4c95a226078485d4a598cc2198c562491da20e30f21b9d25323760dcc699890d8cc619848a881d3138d13fe50281d3177d12de48e8a5921050dce8dd805f07060dcc64a866309fd0dce08c805f070646ec88f833306e611e425b8d330c7624326fdc6131ca10dce25b8d330c760f2c8a583730cea3a5c13591cc86e7452c773863b0d8e20547e293591ffa160440e87b3079609b42a28373081a107c33c84cd017e3f5c23086570cb601b43448205024a0af43318dfb1c02270c6fb89be921b245c2c08bc9121947360b08da4992b337462781db14bd0ffe1ff8c94a2a319843318aa0a10724745114ef79dee313a7aac1e115cd3bde3318aac99eb2f341858b7c9203160448a488187be037a293c399057505767f291588127024c0ae8cf489ff27440e98aac876b0ed477b8d2488834e3c3394249933209f4124405fa376017c293890111020f2c1cc844109fe2f248a844419102149c220841f12f63d5408582690186420c19e4f55a376017c1cc852712022f241e59150920308944808691067911967a9827c8883017c7aa8441110213fc33a839922621194881937304f24aec1118f530c1d44c611292ab226145fe1129336a2f30ff419e444180be149c440864f23760e645e49373079611048a88151018e042a440c52700be1b5444045278a1a149a898c64f1caa4e1c03f82788a4f3d54293853d00be150c360813d026a0cb47bdc5070d2a31a404782768a4f017c09e83370a4e04d47aa82751f7631a2293c52710de09bc33c4527827a04d48dd805f0a4e09dc7aa8653066e239c25b839918d2195c0fe899904e619c43db4f5580be0e6408c44ff80aa43b427f48819102143c10a822312093d1e959859b01ad2206440833c97ef27cc0e98b6e96c72d8c1d583a9177d2d8e5b083a516dd2ac6482850e92e747e4280856492d74aec1394405880a195a11bc60b0c123d1a02fc05f24a608da4b0cc0518960e8c5d7423780be44ec11b806e879f08741e74237804600cc01a805f046e25aa219c43317ed1e9635286df0f4a20ba219c43307562d8c5e04481990e322431a8c8488172ac44b942d58902102a13ec5e70cad09e613e82d504f1224e4b088928b1b198c8b28661138e2a3c5418ac50b1a2b0a131c2630ce539b68a486ef22f137f63579026923b07540e98c48921b0fdc9ac49058d1e4f543b04743879645fa293c3cb0a4d017e46191bb00be030c06791310a4f45248e680d1019a16fc3b1931d11aa2434482891c80bf017c10e8527043a46ac32493128a4f44c487c80fd05750926222899901ba4fb208cc649272e17847aa915880bf046402f913104c209a407f867680bf092402f854484931b5c329850b0e85017e29f8119042a088c7bd85e700661d8411291bb0dde12dc0bf865700be11f423b84010166149c19d82490d1a413c9124527842a46ec112853f096e00cc1118761065e149c0648d9f851a31a211bd091046d149e2f385270a1a102c3db847d08ee139a377c0330ade0d06240858a84930f2c6fe83f31b3d046619c834102321bbc473411986720d0408c8315170e3ac40bf813d0d221a348dd865708fa11dc7ef89472426348c2dc8e6d1b0a092406491310cb207f413942498492480c13a521386721a4434686571fbe0d0408c853f096e48940639212a44b05442df90a0a4270ce418a86910cae017c89884e70f6d3ac62408eb0a16742cc6695155a7aa225a775c4770cb932a67758564910f11fc8aa47538cca32a223dc75308f6221a6cccd9902be3b6a774c66319a135566aa8ed09cbf482472f43479dae3d9c1a38f3e9b7f152c6df43b582c20ed26cfcee91b3e114422d8f8c9dd33e1c6ce84551f0934fe7748d3e9cbf178427e4dfd99f249f422889b59bfa397c00144fd936a13f401b4ef782b634fa774cef708b63ba26cfcd9f089a3682901c6530a89017e02f809107f63dea23dc47b01bd36066c08d64a3c301842124f7ba10647827aec57b094d3d6e7ad860b0c1a3dea7adcf3b0c123d1272bcfe50f6d200e33988030cad360679d84551e7d31a632c865b012209da401c49525b50a567918e09052a3cc230fcf5d1eb611446c045398c3e14e22a0cc691006395c640403d807a00ec00142b1856215028ffc24d0c5147568ea91ff08be11646c851ff9b32116c7b851e7997e33442c78ceaa263014c03f813d068141f689891e68f6f1edc83e92a51b2947f60f48fef278d479e6cc8f8108aa3de28f0cb87067541f6935844d1b210f4e06e907c81eb071c07a80dd07a547567c08d9508ba3dba8e5ca1f02ce30fa265c6b9048a487c32484caa38f341400cc1852145001e00c841d279a08a400350ad811e022c85682b6874f13ac3544149874e05241a751c189da1be28dfcd850cf146f621e82baa35f0fb40044bbd977a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45fc65243838332219c19e8ec3044a128219dc3bf06762dea0ccc383033247922d5c4f30b5525ae8688d84920b049c376c59b0dc9149e92e8fae887b12b43394383870602fc652819914410cfe2d483c8833309b413386ed0a4e10f419f8199260d10f613682670dda149c19f843d0cf10cfe13682670dda149c1cc837901de0cfc34693070cf21734372485b8cf2231432b432b8656462a376c0bf0706099c99b8ca48a030a3480080d901ba3c9437644a1817e329223ec86d03a624fa232c0c702f10dae32c865b0bce120a1a0c17d037e070437440bf8682050c05f4341817e0a0407791bb07320d0491f821d260e0bdc72d867905760a1c82785cd07921baa1a0c0bf073208741a082f7237a19e21a0d1bb017e0a040778399043a0cfc346869106731b9c32c93b10dc90cde89086e4817f45fc05f432b88362e1a0d3cb27094103560678501068102fe05f8339034e0cac06a8207049d09f64cd876081ab02fc06a86c303e31514270826281ab02fc10a83390446069c19581f1049e1b0c13e836b066e0352127c223042a0c4c8dd86bf22aa0dc41b685e7029a033c82e41f1817e085419c8223034e0cac097831303e245542f38425049e0dae81586d51561093e4498b8683e307f41278251044608540f886d5066e2ac4212937308c907c681591bb120a04d44cd860f03e2366213ec42526e6424413e42d58a020b52103c24b20a502fe0d383130656465c8999069040e0dac35f813d026a02fc42d808f18d10dae10381a722661b54189832b20d2465c19c91bb027a04d44cd876106d308f45c44207834e0cac8cb8313040e04f409a921b112609da103c1a70656465c19c8313237604f409a899b04ee0da4103836b12d600d423e496b90de25ac5d6436b83fa31a2103d197026a04f413b91330daa0c4c83491bb09ea1bbc5c3823d040e0a2c1b54369834e0cac8cb8135027a46ec19c899b04ee0c4c83491330daa49845e78035047a4eac345836b0cae4d1424180db06d242221b5c34121120dac0e2915301ad2f3e0d3832b232e04d409e91bb0672266c13b92611b3d2bbe8b28aee975b4a745bdc6890cb1283e33c82570ce51d86155803688fb12b432b43419a324b742b2419d98d2023c13b819d006d0ce60d386c30d7231f48ec86e70dca0f1c19c8263206a2c9c102c5490a89069e0778b7b04c6088c10a91d9065608143b081a7223e29fc19b86b70e321fa49bc8fd70cb5069e2a483bf141e1a2413e847d0cb246cc80080d9034e1baa102c21501de46ec0989005040a0cdc36b833b0cb2196c34485590dc90cee13191b32002032493a86ea840b03bc80291bb02624f2469482630446476419d86d507363e8c1a08d151d6a157c32d8ecb04092dee0778339a37647641958d29067a41a419c86d5027a04d4634827703fa195c5bd8bad171309d45c48e7d0ce214342544bad83fa2e2417792bb006a270a5c4c67910de09ca5bdd1d9027a04d413b865718d246ec7588fa308fe2e1c2d9828b1b0a037c33c80ff04e5283e50783bf0cf21a2495d865894ff138426e8a7f0cb21a2437393b30dc929fe8d9900101b240a2507c3bf095a410a4e1d34509061bac06d83689337033406793d502a64a9a1e2c6b9078a09041b64341842a14041a0905c91bb09dc01b8d750cad1cee659925a817f105c6ba8f5d017e45a2337c69d0d3632f2318c2770d2a4eac11e87608c5b1ad42f0921f240218b486185a90c620f247f282db22350cae2ce902f065516761bc80ef237604c42ba86d7036a0ccc1df868b0d12143c32c865722064aec957432b86f203bc8ec86c30b3a151435b871909e6152419590d10dca4de416c916d02fa166c0938c688b3b0de407793c90a890cae279832b026a04f42ce461b9ae643a21e8c56f07a1167613b8d4a8a931adc9e483be86e7198454741b589c249fc6c3414586160e8c8e9411384ce097c33a40efa2fe03bc8c7814481df46ec5e4814500be0e0c0778113036a0e649508fcd069e074c9dd434f83a6297a0dac145254203bc02f81130706074c4e8866314bd044e07781452542044c72d861b04fe06d484193df03a6284a0dac1b503a637220dac96f2732074c39d4113828a4a840778113036a074c33189d2836b074c5304113828a4a840778113036a074c8a141b583a627ea089c14501de4a8408c834f1dce1714185837312de052c69881d3225e07646b386350bae205c8f183f70cde152425f811303690dce5e7903c869f0d3c0e98a0f0c6a0fdc2c087690cc228121a7c1d3141903be0a2918f01de46ec02f83831ded03be0a291bb01de31448c78b8881df46ec0a280ef1cb6186c13f8dea81df46ec53f91bb028a4a841a7896f029634c41b980ef0cc6270a077d1bb028a0d3c950896f1a62059c0a5837302ca4e6413f890d0cc603bc552437382ca30d42ce91ca869f2f1c3318a8a828b017c1c191bb06e6087417b8e5b0a4e09fc0a28bbb069e07844b0434f92c22da41a793590de639421a7d025102e1e1c64980a903aa0fca0a2c3731cb609fc147805f070646ec5bd88dd19ca300c5d6899b1892267c3528fbd06161e5c3c4878d0efa20cc98a834f2042343c1678145097e41ca46ecb7b06e6396c13f91bb192a237460293df175d23768dd83731cb609fc5bd8c95051e40f47e49025097e205c41087870f3a) (ReplayFast.packedGroup 6 0x198c33084a108960bfc02f806307aa22541bd84b50a020d0451b44b58d324c8c9818be289431a64250449d80be018c965805f0cc211ec17f8b310896146a23eca611f06302a031d33700c642f4240853d0e3611f424f849d0aae2a5c981912e88fb11f4031853d093a12042ab8663094319849a789c6893b0bfc324938c89030dec44a447d80c60dec85e889508f7198c3308a6e88270bcc1ca8d3d21520aca1ffc07f021601441fa406385fe4c7c1ed891300c60bfc1ff85cf1b110ffe3758ec90cf2137c87143e58d86120431d906487b719248cf402f805e11ea1e7c57312e50e4e27a86ee8663179c77541ff80be07fa174c6ab22d50b7e4bd90f085bb017c9d1428b80be4392079c0f30fe9072635b8ca2837f47641c9417d88fa104a062ca8913a64c9c53d406382fa06fc03183a11dce4cdc36288170f0e14f4577828b07ee03141ff41bf80c607240e381bf01ad0726031856d05fe0e8499b8aef112619e476483f709be41242c080df0cb20b743f783db0d1e3a341768fd9003e23a2031c0630bba0bfc03185d307ca1b5433c93370a7a0ba416f85cf03910b7e69182df02a90ba62f6817f05bf00c400f937315610a2e330866306622a3c56389c680c7018c0bec5d300be4cdc6c484cd15de3b9c36288151f8a205c3b7858d0c62127c1ff84a10b0a4472031c2ff07ce19d412d8ec923b219e426f80df05be09c42e9817d0a7a055c9c78eb71a6e3b9c362881d0f66205c3c3876f04fe0af417f933702760f3c2ba805f07aa2bbc145806302520ba454b8d4327322bfa174c3290cc635649cc8a6880c719e4266849d01e20ba43b28063081a4abc2308e0127061fb45ed8f1f096a416a031c0631561174e17f805f266e174c33e84f51dce168c17681650d8a205c40a878715de0cc454b89231b924c0c57f43318cc2198c19845dda09e36222e9d3370ade177436b82ff1dce19e426685d30d8a160440a8fc50c633b9c3618aef1df220ec52c93428bbb1fbc17f86790b9e174e06b92231de516a653a8a7120aa29ca2cfd1dd0af22ca4440459da156205c3c3859d141a2e14887459da156205c3b7930f03aa2ffa28dcb2f0a0335f460f43cfa4161a1c9d380b107ea0f3a27ecd5708a23caa250c9cd23d22a1a24fca770cca2cca23fd3d11ae911f604680910acd11be1ff866322e911962cf847f122d10fe275931a8707101c32b437989ea15bc1bc8c72815f02bc1c143dd8af20e5c23743cf8aea174c29e91a4878b13f401b8693087e14ea1bac375029a15121c1c5791c7643620e2c1c501ad0de68a78ca886d3080c9bc92bb07cd0d065c690a7165d0cfe25285d308ea16a406f433d88660f74218853086770b1c3ad4333971e309c4188be286632a0c566908f151d0ca6330866315050bb62b68564818b163c0628ad085cb0f1c62d4281816602c400f846484fb031c767424f8bce270c32d424ba1ba41ac14142259332196a111c4c50dd508769cb937921d104f6355813c80e71adc38c832f00e61b9210ac69f061647420f8c0c905da0b6c37b82b7093e19e20e8c27f27bd050e348868d065e0a1c32c413da19a3f2a077cb7126522d7206ac4eb21c103163319114817f196c32b868901a9017e05f805f01de0314904805f06260de41228db1029a04f488240ef80be031405f831306f2465c10a82231cbd02fe07780bf00bd04d608a929c818b04d402f86bd0626031412285e1105504d68dd805f0a3603ba067d397243e4804143833e818b017c1bc80ef017f46ec32492011fc20d6c1e4406f8d6a178490f8fc722b1017e02f8d8300be3b0c077405f80be494c062813d026a017c0e8806f01de1afc0a1828106260de405f889b0c6103160e8805f00de03bc35f831306f202fc8dd9197018a0d2410a824f0e760b948bc824b0116033c436893f27ee37520e8c06f01de0a0402f857b06f246ec0e88135027a09f410a836883a301bc0778379232e07c402f4199998e32220a1c2250bb901be02f806f028608741cc886705ee0744348885b0575050e02f806f02860c4c1e281991fda237c18ad1d9164e46fa0ccc19900de050c02f8313078a1ae48ec86e7078e2c9c507802706e10666037814306260f1402f9197200a06647f691d9164e098a0ccc14300de465c10a805f14fe098a0a1d1bb017e01bc89881991962198c0a1419980de017c0cc813d0a1a3f8c73e8ec9015506668ef84e122f6098c19e41439eaa2ab2037c05f0286017c0378331223d03567ff832e80df0de402f806f0d6e0f44279911f06820ca4199869505b224148ec85e911b901be99b859d0a89017e18a839b033202fc037805f050231ec1c1406f81aa0c541cd819923b2469c0378035079e34a419d906881ab4a8418a40c580be40ac36a91cf232e088c10a86bf062646ec12780c50482053406a91a0862b066418a805f1b06066418a805f050245fc25043839b06329219bc99119d50c5619b82810332219c3488659050e46ec18a86b7065d0cde2a48314865f0cdc373432d978e0cae5ff81db14190b5616a8036862f1a3c2f384250a1d0c561c18317062a1a4c0cc832b1cda0e64694432b9d860e0c18981990a020cbc19691ab0a0246ec05f838308fa0c541958ca48a0302fc1c183150d1a066475c8501238a32921c1c383027a04d44cd86ad1ef5266e05f819910ce)) (q (ReplayFast.packedGroup 6 0x42ac40b878723de05948478a68856f01bc17f824f2156205440b87871396273c4df89bd0bae1aa428084e9139247bc0b2908f1381093e8d8806f80be018c1048661056e093c037863b1aa22dfa037c063041241dc03182090cc62dbc541832d17224e5c13f806f16c2342425a42b7849e19841e8824f056e1a7c5148062856f093c330806307b608245c8869b056e41ea1e8c0630c6a08246a883db17210cb62cb82b786122d82127c66108ce198412786350939093e330806315f61a7c36388170cc629bc1ca878705f619e42d782b7160a09fc1858b850715050e02e90fd027d043e881934c80c7017c99b810f07a213fc2fb8063025e1a1c196851b0bba050c2f6869d0d8e205c3c385cd08fa1ae40318c7d0aba1b9c12783a1267917b6087933703b632d20a1d33700c6043c1e884ff025e17dc343832d073e050c57745dd825e29545238a610d721b9c37283a10b02177228dc10f266e146c4f2432da15620547e286ef065a2c241d285ec8ddf2954523862114191a1e50f8c35162e43d45e345f789fe17dc1e8812f021e018c99b8c5f05ba2d5c660847d8d3a11f22fbc4ff025e0f442fb9337021e1a6436381d3102a3f1440b878713ca291c5068d05039a4a440b28713149d17de097810f00c64cdc50f8c35162e2f1c184869d025a40ea27fc05f09fd07460e893968bdb2cf46958b4a8b9b076c5ff451b83b62d2a27fc51b09fd163640b876f0f0e471a28dc1d3266e043c4f289fb0b1a073c50683a302b6085227fc063266e043c50f8d6100be429c58b43d180be13fc28d86bf0bda0f441df91d90b9917b627f85f7266e043c29e851b0bda04bc343834118151a1e097810f266e018c855832d902e1dbc3c391c7065917b6097810f266e219489780150b9a17b228dc1d30a35186e0ed8cde8a37043c99b89fb1f8220843ce88170f0e27ec89780150a3517de0878063266e14f43ae45cd8d7e005446f8fed0dae1b9482282bb0b9a19e22f6ca0d14c20e9434c8d091ad239222c6c10f266e44bc17b90ef145e18e452e451ba76a283227fc05f266e018c0878b17143e04b48538b77025e47b45e342f5802a0e7a175c3c71b09043e02f851b00c61984175810f09fe16342f685f70ade186c35c868705ea1ae463e88d70dce093c1d0827f221e1e2440c8d6703b63272343cbbf184a235c373816718560e849928631a022359a30dcc2f03b632822fbc661021e018c2fb86310c3619f435c8c7d23b21b5c373824f0dca0f1c151827d0e4919f600a86d68c37043c35c80630cc204bc33e855da2921ae40978c7d0dce1d5c1d083c7208a037c33c80fb056a09fc93d910e87a30f442d6855d0c3627e233ecbe30dce3e8c9e483a10b0217745ef46318cc22fac98193cf195517de0978c2f177e1ae418486d70dce00541d08c230d3a3f0c81d8817030a4caa2f6c063142e078451c45dd8d3a1c0a2c6c39f22ca050e35c814289ff018c33084ff05d7146c3309337021e198c2c682eb0aea04bc0318c5f0bda1b1c40b876f0bb917b634e86d705ba005464845dd85ba4c3c5f5451b8cc2146c087812f00c6074c5878bbf0ba704b4683451b8cc6043c09780630a350bae175847a85bb1ae451891d905b916761c08c6485d722ac1758b388b1b214c52082eb138d146e85588210f3a205c3b78a17140a27748588d09213603c483c4341825a47b2199c5e1217d0bae35c8a3105bb31f445386e482874c5c1df406f80be2bec0a18b6100de0c242cb8b90849f093c32c410f80c60bac330810f23b218d416e8333068210ac64e81db14790d060f08ca0866730bc2158c2a85bb18ec319806300be1b0c5bf8333163e0c1c331888305ee0b741178ff90ef61dbc2f98d76866718ec609410f80c60bac330805f09fe198c28d869f0d8e205c40e876f0f6635dc1a0858d00c6017c27f851b0d3e043c2ce869f0d8e205c3c381db030a0cca2cecddb140916360318929154230bc17b842b0cf230ac2668c130bee3edc6118073a79201ca28dc063171e2dbc0ed89f289ff3634587446790c22c3a175d3372066018c02f83410cc212d409890c311ae13fc17b8679266e04ec89a805f00c61b1c40b881d102a1dbc3c387b30a36163484d85f7099a017c03186c3070e119c03b827305d63eec462865a8b1b2d845f38be122122f7a28dcb0f15f627745828ddf165d13fe0318c5e896b2ce45ca8c2f14822fac34f83070746209c0c2903a869b1a3c2b24341a15620543bc88170f0e018c36c83cb0d32017c36183870cc22d8c7b58f2707ee0f3432484bf06820bdc8cd8f590cf200549c784ff17ee3d941859399211e0d3404381a91bf50d06031890c840b0b6c32c406380c60d0410282f309690e461c88b4a840b1b0c10244b5a6a234f433c828701f6413c87d441394c2429c5da439194aa47a45d44341872204bc319834107b6104a1a0c391025e018c99b834100be146c0ea912e87234cdc1a084b514c24cdc02f8b5715de0e5417983db0566112c6058ce904fe334c184921d02ce0e4225ac4b5266e0d0451d806303aa326a25ac4b526a209fc22582ff266e018c1a0805f112a0dec28d85010b3a2d0a28dca551696429c5d444b580c64cdc1a08665225e075457144a180be11ea24ec05f07b62cd21a0c49d068212843308a41214e12045ca44a186824cdc5774341893a) (ReplayFast.packedGroup 6 0x1ae42e147039a5e42ca24ac4950dad1bee13e92748ddf032489146a99ba607540e98c188d0f112422380cb12a919fe7128cfd08a2388a311ce8b1a2e11447444615848604fc8368a8c8bff3fc40288243219517de954815f08a23b5227ec4fd1e5117b655481e115c516a68ce85ed05fe0ef41dd8ec90b5117be018801f045912ee79d84bb1e8117b66c185448bbf04bc1e645dd80fe042c63342c78c861b4a0f6c1ed058e1cc22e6cdf31c06398a01ec6bf007916be18d89508b5311dc06f44218d721b9c8e286e523220f1c9bc84c90ab616ea20cc64f1caa108420c45a78c9e177a2b8c57108f2162a2cbc7af238617fa2aec5ff0c02018444b451b845a4d3472544ff964e12a220dc6b30846141420d8a2a826b1af409a44e98702308226ec08b003a00b404688c9045a188a255c12d13a100f618d92ea801300f400444a7848625ea1eecae703aa2742198c0df1ab64fb211ec57d0272262c9ca4203863208f40fc82031bcd071695c81c507b90b561fa8139026609dc16a42458d7a0914198449d957e08345954499841a2b9223bc4df0cf10f762b783dc8333066467644678d720efa1eec4f519510ee60c290b486f30174116433f8b1e4c2a19cc47527d904d609a8db0866319249a042ab851205f2141c3c7164d08762bd8331082e11dc15484a6842719e437386e5038e2c9a09dc06f1faa17ac819828309c20ce4082811900be17ac09d932d0d860e1c26e82ab088a0f2c271806f06f208747b284f30ce234b403f8d8f08a23d8c249865b0426468a19cc28309c20414037857f0d86401405f8fd7060234b42a2850f0e321adc099937918d10c06345868f06710a0e1dc805f020a01bc36185eb070e0a0c461853d060211e427a87a886030f2c73b87691a2a469403f8bc90ec50a0e02f838723be15fc33c90c3070219cc177830104de0a0c05f8499067d0ee62f59033020a017c36183dd070e0ee410e43dd8c92041436183b900be0e1c03781830bd609241e5813b06f23d9c7b2844d08aa3d8c6c7850d21f209bc134825d1d0e388495b8f591e6e0f46021871687730b9c2a24379820a452a10ec105043905263b7878702910b9e33c88df23b225aa141ce5727f108762f58742842708b40fb90ea83c7084c10f8af90fc106fe10e852b128d05f62b9922102f905be82683e28293428c3c89324815f0f740578782820b47d4037410387860f0484c87250d124ce2077c90107ed01be02f806e81ab384c3098e36818b3e443098f4880df06fc03780c5020602d41e8828f19e207c41b3913501aa041436388170ede03bc0f18307203241dc107820b03b61b1c40a877926a6205c3c381490bde202408484eb09e2281c42b86fb1f7a4c543af8282829328245218fbd10624c540a48283020e05ba0f1c06f016a0d9c89a81050d8e20540ed89ed13ea27dc4fe84eb03c503be062806f016a33c40f88367226a0414363881f0fd6205c3ea876f0af603bc18390770bde202417b8ebd0cf2133424985c90b024212077cb7301de27ba082d135018a48b408286c72076205c40a878705ce0de43b58bf917de44246004379949a295c8848a4485cf2d945d58ecd03c7175c98d4105978a2dd450e8c3d188e30cc0b385d709d6203480687d90b021554234908481ab0314081806f016a0f4467881f106ce44d408281e30d8e205c0ed80d483e3005438c90d10dae07c41e441e396262bdc4ec8b030d3e41543638b11102e1c643c3867e820b2d0457e89e3162a2c1c34f81670d8e40444184103818a0f4424e8103020a0b9c1bc83b903b603141f989ff14261a7c83b81e31c9242349ef43b996fa289467a909686f32ebc4b08a5b180a0de466642e7851e0b9c0f090ab102a3f1406281d507e6286c97c89ee85cf42ac410879d102e1dbc0628961245a0fdc1e68321097e0ee41ec80f1058a06bc84682e71a121d9448589070fd90ee65e28b75143a30f41bcc167104d041646586c7102a3f1440b878708ce0de40828b49161627ac6ef8b00820b076c08243799682258457e89e30e222c1a082c3f313aa4be44f04103818a1b0c24e83d100de17ac2b8847922b23b9c36388170fe21e1c27a8599122e47bc2c5813b081a16040b281c1020a13a436085c106f212ac2ea865b0bf209fc081820f041645dc1dc8bcd1426076c60243b99dce1b1c40a87cd07ee0ee44b0853108660fcc1688e4103b640b426888f111de06b48e0410382062d4458e81db13d5040e1fb8103116113a600a911e896b2404427449d87a233c4037447d8bae1852233d14d16390abe270857708f2405c25282af0cf10f4603780c5056f0e7c88f424f8c9219ca062c0c5037f18ec2f5813a818b017c15b80c481ab275c4ea89e113ce277c18580d4818b119c1e8806f23b203140df868b0d121a5c181865708ea426437585810cc6362426684930fd204a477c907515290316127847d0d3e198c06243d180de47641968467049e14f41e8866306822a72233c06f093a119c05a81bf0d6e198c4de8a6914e6059c2d44467849e119a24ec06f23b2093c196846688fb198c54444678cc629ea1e8c9d313d6284c5cb820d1ca50cb63b484e10aee19e498285a706064022127c05f07b6093c15bc9f100dd093e331824f00de42ac40b876f056e0cb48f48699260629f2196c2ff14ce29d42808a7309ea))) (q (q (ReplayFast.packedGroup 6 0x440068e0880d3143479c400d9e8a01a479980fd1aca01b411884391e7e031c07188130f8e1f0c07987dd0cd2003439681610a2220e2079c231018e419c7da8a510a223b040b0883881c7020c21c8f3f046203ca034c08300da10e479f8231058a03ca008c00b1e763d0421c8f3f096208c407084d901ee01b421c8f3f096208c407087c70f86419c0718065116e00443968efd086a144495c400b801601a470480e381f2038a034cf41001601a46b280fd01c7135c799406988723cfc258823100d21f1c38780e2804f01dc063872d0a66009a005c4391e7e3d04258800b1c1203dc0348d6500ce10e479f84b101c21f0c45b872d10aa3bf2034c23108723cfc07084d8801710e479f8f41096208c407080cb0106002c760806903721fb439487c30fca134c242848d09123ce479e8fdf0a8e165428888068017020c21c8f3f1e8212c4243851110561e7c032800b1fca3cf4244846c905708c421c8f3f01c2032c3e184d3091a201c79c44879e8206bc04184391e7e12c411880e110561fb488587c30a8e134c2428489090d20ae1188533129112ce73787671e7908c621c8f3f019620ac1188f4308be11646b28f3901fa03dc40387ff1e66382428885331e82171c0d78ec100d212cc26bc2c51e8912ce21c8f3f0962020c07090df221612142448547090f3f7c79e42319056032c7a284871e82135c79c88070a663b0403481b90e5a10e479f84b301c203f407b8f331c120b1404187010461135e2438f4108723cfc25980e108b6359407e80f71e66382424688090b8e135a243c4391e7e12cc41580e10196031c3ff93af0a563ce479e844308b6022424380331aca03f407b90d71e6638247608809058a01a40d58700905710e479f80e11b023cec07e80f700da12bc22684531e66382479c8f43010608c438a90711e8a0b143908065105508c602a880909123cf41fd82311019202604d82691e4508c640482310bfa3c8a3b3c183030e3bf408b8766887310e47a2483b8a1a481221cc0ff1aca10e47a088278e5a058429789791cdd10e641381011e6603fc6b2806701f6382406384bf035e22b48338439240a03fc06580c7222e1cb221ccd650e5a058473780270a2214cc21c8f3a9073009c737482b835206ac7a08efd0bc63b02413c0ff1aca0584406c50d1cdd2026212850d090a1fd60868e6e8fdf35943968161209639ba3f0cc171c151f4e10493368ea702a4434817508f244fc763865b0d1e1a44344828723de1d4c1fe82ba8f5f068c13f8d128f130e7485583a5102e20843c3879d18760f6417081651a024832155c3a3097905d60ba850323dd02961ce82bb056602941554765a0da418a3a9c57f23e63efc2b145898c9e44aa25ec8d10252428c3b6876f20fe1e647ce910e86b70d6c3b28c530f120784670435b95e212f4578875313661064327803106b60a348e242cb8b120b2a3c8c3a501521e443cc876f0f0e428c68693248f2342c41708c3b0de605946e5478983ea1d9462981d314c51d963b2874f0eca339c1ca911f27791d963c88a630eca1e223d4c3031fcd1d9657884bd15e230343a987910a7a330c02f876516b11e465788fd10ea51e260ea8ce08ecb107453188e701da082466a909b02ce13ac3b689970fa609fc69c8554897b198c67344718abe4d120c4c1890086041c042806d097a0b14060872120a241c40b580990a8e121424143ef87de122c238912901311d7e2628838824f1a3c34881268e5f1cbc34391c3088e4e3c01981551a7d1cbe3978d2326ce3a940b08db88e5f1b4477846c1963207845a646b380424e0231ac5470b711376397802d0b4e151221cd11908723dcc3098f38805b00b429e85a8805b017c016801d005647748f8813f05fe475c1168d8323be018c26e886c8c574b3472442018402428a163c6af058d0d161d58b808453176432186af23fd0576114815d18d647140ae8c6b0c9e1cec99b415d82ba31b44a689490bd60e046388f4b17a20d142d18c6f0c56083449c82e120dd18ae5598949129a057463685eb070231c47a58bd1068a168c5678c6e8b470e9431a8d090cc60f341fb8e4901e206bc6b5434597a20c240ae85eb070231c47a58c6d182a168c63785b10c6a1b1c9158663102e0824559837b0f0e0e54849834526a1168e3318ab308370e1444a422980be2c820aec15d023302ec08c415d82ba09142d8415d8bc2057467942278eee1e348e341778d8e42ac0bb421993d229945089233144505de34d8c86824308a410c803680c319cc04884c10bb644ac8be85a3246e0fec03084e5257e035c82c8177044d0186895917d00c20fec26092370b46176c04884f501ae1d7c315841b0242373220dc41b0d8118ae2ed912b22fa130491b84f50b46035c3af806107f6024431586b30d83421c2a2462ba2560fec26085db22fa48dc27a85a301ae1d7c7f4862b09ce040407f86ef0b661d9436086cf03dd1d962ed912b22fa130491b84f50b46035c3af86b10d76139c08080ff0dde017c0f792e1070d1d7e34a81f902463d4a2d1c5a31aa619d22d1c4c1225648dc2d1904e8b671bac264864f225619cc33a92370b66354a3adc197032616ba235c46b27290cce69683328e874f3c08c47038e0634bc660443d887a248239dd1b50ce91c5e0fb805f04591c4e41986208e23431422145c38d7e) (ReplayFast.packedGroup 6 0x460068f43001600146b2826910de43e41378f231cde3824799808301ca062c879871510aa178c79d8f4109763d1403681af0e69003600592b90a224acc0028d65000204bc42a810b0bc63cec79c84bb089e44643d680530fee3c8c2fa8f5b0c7d002e0028d650002002c9b290b91e8239bc000810b1e72012c77e818500a643e47918e09033603941f78f3d001a3d0c1378f3320be43cc79b87150386435c79d84bb00da135c45b400d9e4642e479c85f5001a3f9479d844f11ce28ba006c04b0a2214cc79d84bb07da113c3c79118801700146b280011045001603b81610e5a39bc08a8005001614cc89b8153026a036c224400b800a01dc0088f4102c239bc396811501d63cec00d8efd0076002c28680d71e72481402083ed00be04fc12180571c12061c1f78641091a3cf424284ad1e7d002e0e180cd022a01dc2868f39240a01140aa8751068649341b692990d2e3cec1f680410306070c79b80db01b23bf425d8f41035e03ac033850b001638240d0802707de19041ce800d1e7a1214809400b8306070c79b80d91e7606bc075806700ee00bc289800d00160fb402081c31e6e036c04281af01d6019c032843700521c3403e402983ee3c8c0f3803507da3cdc04287a10de200a420a8111090a17c42fa8483236e185c79e8f3307ce4302032c7a720ce1e843918029058612148db8f32805f3cec02080eb005d011603b92051e7212ec79d81150a2214a429a80271c12015c192403b80ee004425d8f3b02c239bc396811501d6054c288850d1e724814020802fa2ba446200dc077002212ec0028f41035e0584737872d022a03ac0de92291c12508495c85290a224acc0de8f3b022a01dc01d801b1e7a00bc28680691e72253c2459266805f144435f808d1e7600bc0fc805d04360ff41458f39240a0a3c207911880374ae429492b30d7e06f404681151aea200400d802fa0d205e200dc083257214440de8067000214340348f3922321e9c83390710e46206c15e90591e7d001603b80111e8206bc0b08e6f0e5a0454075806700021a4c3468691000a3824041803b00ca0d0c1b0831906263cdc2868f3900d2022c79d84bb0036011477e808d0302454c0de92b92502060c01790590a22025c4008f3f052a39ca022cf41035e03ac0c380448037036415e801b0e4614448339118808b3cdc01d8f4100ce011404b800d9e620b24006409781060a341478f45012e0b44380408b8a664ae477e818707de3f9479e40698a1a3ce401d8077240a116c2998fe51e7e08ac95c8f3d04863bf40c183ee80cb0014704807700220584737872d022a348c89b85111e7612ec41d804580d2009e1f6903108690016348807700223d040d781611cde1cb408a80eb00ce000402b8005004e348c89b9145015a3fcc301850d0a7e48142d84027837a3bf404281c31e6e036402b808b1e8206bc08a834306320c4c836814f027e0fac0c183cf0a1a002c79882c9071200345f6854b1e7a100479d84bb240a4722006c389010a41041c4808502da06cc828933e8017346c146400580ae022c348868d00221cb43f7801b06c21d9428885331e6e48a41f58f3b09763bf42868085240a10d4833872305a23d12000c0c3018e001434680011c1203dc6b2800b030605843f78e6f0626015c30a400b8002382407c8f3300163d0421c8f3f0b8e12c4118800d1fb61d1a006c0011c12009c07c8f3301ee002c7a084391e7e001406381e507ae3cdc1b087ee8003002c7a084391e7e171c258823101c2020c00684d30f8a1f0c3e490710e8a047c0f280990002011401d80651e4635941308f3305c60272013c0f70e59002e04d8027000a031c07b8e09021a002a021c14713dd009e04d81830017002c79c823108723cfc07e80f71e663824246881b0e3a1f2c4c38f448017001400580f308723cfc07080e31aca03f407b8f331c12020c3ff8f3b00da12bc08f850d1cde010c01380970e2a135c3f6411f800a031c0c1810d830e453c77e40f3835a06ac79b811f1d81038e03b809b80160014348868d018e006c3964027800a1a3434980c9051e0a4c04d400b81c6002c2958f3a8017009c79c80f71c12011c21c8f3f091a144430287a70f7241c400540e38a22009c79c84391e7e35942958f3b008246ba04dd37b1e61009e2978ec102b62032006c439091e3cfa005c0f71c12043473780e1018e02640718183030e151c0bd8efc800b009c70480f3000a3ce421c8f3f091a03f479982311e8a261c3e2867720e22022002c0f301fa3ccc0138e0908723cfc0068f3b001603840658005090a122479e83fb08e23bf428681a91cde06247a2400581e603f479980271c1210e479f800d1e7612bc11880e1000a3c8c26a809a800b03cc07e80271c12003479d800b046210e40dc8005070217f433d400588723cfc257823101c2031c63b91a50b8a151c26987c50e6e1ee483880e3130a04340028f3d1cde157c3b389791dfa3acc0b541b98a5a14bc29283710d2a17ec29f85b081e7004400540e381c2031c0868099130a12ca013c00b01ee00464138d64801b002c065800d0022382407b80f904f5004600587ff1e7208c421c8f3f01c212340088f3301fa359401390c71e89009e3e29071004e1fd2008c00b0872032c00682e10ced003629585391361002e21c8f3f1e82171c7a0800b1e76)) (q (ReplayFast.packedGroup 6 0x1a4400a81790f0615f40be855f0cba0aa40d24125848608c490d89f900be1afc00a867d0afa15bc09285af043e179c2ed85e9215a00da121c23113f21afc00a84f3128a090c19285af066a13cc126c3f5272a0492121c53f090208c429e84f305b2090c9ca8063096d090e00a805b1a2108e601b913b027d08c600a924a845b12ac53c422b80be2cfa114c2b104da1eda111d0a3016d086e02f816c827b3a8407b854d0279010e9ad81d50085084e30f86fd0cfd07fe84d80b68033006499241f980be0e1a06fc8df1fda31f406f41f7825e1b2a0f6d0b127e634220f3c6af0d9e165c83e41e585b6061a0e2c69d0d8a207c3f58ebf0b0e0c3433486670e3e17220dec69f1dfd06e68ec87a8802f03ec00b4007a7ba001a0dbc6bb078906ce31281fe8363176c18b41259bb2049203ec07d1da106b60a981ab8c9e026a0a9c15317ad069e09790aa82a7069c0a98d8b035a054c0d58c1b072e0bfc87f41ab82a606ac642884f0a7e05742c78b5f18e906ae6428343035a20b4419876f0f0e1e748ab8fbd216208247fd81aa835b054c517854318c1054e6428c830b6204bc6838153025a28ba0a9c5b1035a054c60d41ad990a320c34c85b1025e1b1c410879d102e1e1c9158209074a3424858862b035709fc1708be51571069e02f8b248137026c8be416d83422d3c025816d0e9e2d2c24081048343012c20d816c82230df41f040bb82ce02da025c04b169a05b445d81110176131c5a781a7025e06820d3c5e1227e4e5c143921f00a60d9c17e85b48343012c5a681110176131c5a785e1227e2d049cb827f02da02dc58a8b51177a1e2485589e3102e059c3c3838e817704440258b4d02da02ec5a5813b159e2d3a088cb3102da012c5a680bb0341012e025863323ca05b2025c607162a05b414788b500962d443508111169e2d6c40b881510421e1c7e287790f3a069c57e8d0f109e199c05b90b11f7a4c540d780f103d9069e303811100962d3c5ad88210f3a20547e28b51162a05b414788b511722ef42ef8ffd07b2199c3348d628223360c329853f16462cec2188afd0c0e0442025c075009506863308b4a809705b40258b310cc21d3c5a5404b969e1a6c36388170fe205b445d81a125ea0e742bf80a916960bdc15d85d70276082402541a1962a2d3c34d816d11761b1c410879d034237bc5a541a180de062e35c8c7d030d06261e39044830f1b9c6e38212809731f435c85f9081a1b9c109804b078e11d4822417f8d5e26043238d7082f71abc3218cf682db29d40bd816d0b1105ee3318b4a82db29d420e816c82df1b0c7ee416d8cca2cc20b1c4f507ea21a42cc818f23dd054e1bd92e282634f441b7411fa5820fd2086c6d11d1d001e2bd8006816f043460180b717aa017c583811f16ca1a7c0988c010c721b1440b876f026b357c99b413180be1914583411f821a15142d380b6821b360c08640b797aa2ffc02f8b07016e300c31d811f178a198c54a81b105ee04c410486f306ad04c63318a951a6a04a409688d11415047e5ff811f0cc62a5208fcbff016e300c240811e816f2ffc0d88d83016d0436086813117fd043629f810c826302dc0db411f827606da07acc7326e6440c18e40b781ea017c5838653023e0e1490886b1016d047e5e2865300be2c1c5b28353180a047c54a820d0fc1047e7ea835681eb04ec60140b781ea02da088c1470e5e3de434391c3271e4752086cbef17aa19346c18b65021a3004218805f160e04443b68d5f0f81044602f8b0717de2d940a386ab0ef21f3417485230742160405b8909070a2582086c2c7045220d205bc73317de2d940a3811f1a2a3b444b08111141604b41f183e7021a0e5424d8e7d016d044608f8b6517de051c68a8110823f24245f78b65028e48b418f86ab17aa047c50591e9025a1db43ba810d0ef21c14691850d04860d440b192a90bee08bc22d822b068d047e6028bef0afa047c5fc858f1ed23b644b0839700f9047e0e281119da208e44b040f5a45a2d945f7814707422b2480a877b0f021dbc3e891e9141603d476c8d7f180a0f2c2c7839717f213d494c816e81eb2d945f786ab0b0203d4936852317aa10c43258c00821b2d945f781471c8e345495989091d22035c602858f17f1035606a8e3e80ef04c403b84e525f501de2d0807721c61baa07ecbf5028e2daa03bc0fd0b4248542b680dd0196036c97d84c109b6088c03b875881fb15b47f540f98b52313a07bce9b1f9503ce27a856507ea393c69340e58bb63a52071c5d90c861abc8c48cf7049a0b1a066d2b50c01030e35088e4815f39ec73f908d1ccd02b605684e10c9e19ca056c64f232245f403088c31fee471204fc64f0879027652089dd140a342450b409b8e76471204cca9b15ea0e9455640978192031c04f84fe81173d6c4dc407d9a46466203bcfa5015e1a2c2cf4069874a03ba033c4f502ea44fc696827680cb015c08b818f027d014e63e8679050648d2025cc7d246a0f1c0d34045949610c4519403b8b1e30fa017c57f073a02a43d788f4805300d4011822c804f0e942ef401b8aee15e40314011819a07040938036801b31642dc400b8a8e3f5a002c54702fd000600080051aca002c760815b104639ba005c0051aca002c0068f4300223cfc000810b1e724ae4288885504d209bc79d90f91e463ccc704829b1ce5) (ReplayFast.packedGroup 6 0x184c71a40df90ea02be352926e802f005c2a180af1132005c33180bd815a26aa057c913002d02ae4028130802f02ac00b80af03aa47d443540b38fb61e3406f40af80be02bc0598089017a3ee429f91f503aa215a05ec7d70fb61f3c3c688050e9a124405e853f11fd02f62758583205a23da059c085011214fc45788a909d6160c85a80f70fae227c3e7837d205a37f424840b1a32a2012057c1d523ea2162055c017133e25fc29f896d09d60214044805f0aaa06843ed878d100a02da00bc0af01da005c8cf409d8106182c3068e38802f106c46d86d10c8e1b342488249002e11e404e8303227e02ac347801f0ae102760448083010e386c0fe8e311c1d005e46d80850106005c04e80b1016637e434785610cad02ce9bd82f10dde19e2058c083010e385a04eccc5013a02c200bc8db010a020c04380171c2e0a04780401791b607f400b80d9077a49349bd401783fa021404180b3247a02f492681790cae4dec6fc801724c102ce042808326f24004281802102f202cc6fc40ed81da236c435413180be231a076c44b1132060c332866312ca26ac20e80ec81bf201448c40af810a020c02f80af01be231c48c88050f161d0446d886b031a04a41fa81310ade3fac44c41318cc626ac332841d12c9048646d81d51081037e06f88db03aa1ab43318f3510c50446106899681bf236c0ea844b107d02be02f80850106267c0d088db10be02bc44781110eaa2382057c05f03421ab4057805f034202140438997016d02be1068f35132502a6497894300ee24c2052c6610cc6041409d80a526922b12052c6c3020a17ac04bc04f0a89024e0a3814480b33b1c1ce8573014a01640be409188521ef201ec0dd0671007617f8679112a007417f84df09c2139401e807f00420f9c80083ff06d500f617f83db003a02b426f84e1007a4b8c139810f0b9e174482383e71fee03cc1b5403d805a3eec32c85e90e4e0f9a00ec2ff0cea048405480df1fd60bfc01e801d01224fb201ec3bb07cd007617f80a925c6037c99a8feb0b524ccc35f84dd09e6080c00e833101260b6401e8760812716ac7f584f30ee6146c28780c901c20a3404b8055015e4fb49578cef012608b204bc8370c1d007699a84dd0e36037c7f583db04920bfc359801d06f216a435f84f30a1a025c3b98d1f02620324146813f04ba17fa09fc67f0c3e15ac1ee4131904609cc3db8241209e0cc204bc48502c6025c4ae88231d32187c27e8213058a481a090d2e30152137438d80df1fd60f6c12482ff02421acc00e83790b52018c2868163012e208c74c8273095209049998b26812f007404b8c7f135e04fa090d3350a8a4b8c05484dd01be3fac35f84f306d2080c28d806305b231a401ec14d007a097492a40df85fe3972054c2ff1cba0bfc9719335233e193c05483db1fd6037c06481210d660de49e14121a66a467c32782ff01523fac86a850f0a8a0484091c1b90a91037e99a92e3233e193c17f80a907b63fac86a91d90a8a3f9c06f850f02430f9c92a81c306ca054413980312699037e32782ff0d660f9c1bc872a8153397405490d50bb902a607f8678813b406c1f3401d803a3742046c22302d9013e01180090a7a049201bc015013a15f401b804f034a023405482a503621962027c04f002a02742be92f70012037c35b805f09e604e409980650472200414482b8809f005404e800901be017c279823d009e04cc7638238809f15f40cf4037802a02742be92f70012037c279804f047a3b1c01b8133033d013e04e800901be017c00a84f3009e04849ca404f827204cc032804f047104860988015013a15f497b800901be1adc02f808d0362434c7718123063a048414482b28263005404e857d25ee002406f86f303c614344684125896e01bc699409d801202740f840df80be04c204ec0151fd6476c7f382f900b60aec07d867880b7044c44a40579e8e0722027d0b7057500fe3308cd0804715f433e400980be049418d80090046451c09f40238012015c06f4009824a0c6c18c86910d7e0054004808d004615a41fa803f06b9008e01181250d2213cc00482d91fbe195a011c009043e04943488009004613cc16c809d0a7e023429e8063029e013c02d895d0cae4d1425686e306b21eda0a7c00901bf00541ae409d824a0024046801d06360c6434886bf002a15bc2b48d3b07ea221c727803f208a0aea046c015177100268a3812506320c6c00a8009128a00dc29f897b0a7a018c24084b68013049434893d5024a1a4418c831b011a061429e805f09e600dc10e814f0726068c29f89370a560c64348831b006e401c1f58209060a0054288848101be031c827824700fe35b4004809d04fe0bdc37b40df89921a4414785bf208a0e0433c80df0226216c07f82070002303c30f867f07a2188a0d1c5090cf9002693e85cd001233e20c2c01509e615f49ca81850345053e092831b06321a4400a84f3029e15f49ca81a5030b4244154865c829f005419a8125029e0d8c1ac80010a7e0d8418c831b006e0874046830500be1afc00a86e907c624dc1048343051e092c04e8c0f055239ec0c28f00813b086409786cb013a205c330876f064227920a7c12506320c6c01b86910d7e13cc29d84010cad0236092831b06321a4435f84f3011a00dc11881c1029e490c0db83f9049908c609283190636)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c3198c170f2d02160038817002e1b2c02f889f010e02144cb820921ce028c471866111b1020e00b8553000f020c3c3831f100a001c43b8663015e02ca003c0b1063e1e1c003820901aa464c05940d58162005c05ec6c3027602260048cf10a89001e2428787100a005c18f87d50ede1fc40428089064e0c846bb81290d061a144678007025e02cc2fc840d02c6155448140b18f0e201418f88fb0cca21dc330874f0165028e00b813b11c5020e02f87870042021404388a312b620c41c788cd113e0e8491a404d8c720e02010c04d00be0084040c37b00390136026864f233e0082026c0170042041402688e30d3e35e43638016809b008440b80810106017c3c3844b01661e1c00b804d0209020e40b87870faa017c05882090ede021404480bd0e3602cc05188c30106240c48d918d016d02f600b810511c635dc45f40b18f0e005c05980b1020902ce41488be8163005c8fa80a3223e018a051c787072a0136331804c8103205c3ea80850112020405180ad016e02c41ca89691236463498b89028163017c45180afa66e21dc3ea876f010a022410483210cca1a1447d8555232211e448140a380be205c04080ad0e36020e40b8787100a05b43ea8085011223348c68121116502063c3876f010a021c02f8081100a459c44f408180be228c09a88ce800f001c47d404d8bd60214041808710ee2014439828506ee42f402687171c2e3c04914818f207d008600b8021015a24d4040813b01ed020602f80170102250c0d388170f0e028a040c05f114a00840568935010a021c16e88f1022221ea010c01700421f4c49a80a500be1f4c49a8017048a124431880a28043020440b805f114a005c6a8802081031e1c02f80a280431b2c09788d2802f02bc00b805f114a008404080b10e7e1dc48f48d8311a502c6057801700be22940418021025a02140c640af83a60082055c7852161027633181528043008404e88431b06020204ec02100be210404e883f010a021c055829d132e2112055c021013a20fc02f8841060e020404180870376082410687c110c502a62c18fb909d61a9c2188e9e813b02040108089013a017c054853f015e216442f884110ae02ac7dc40af802e02a40e981d5126102ae3ed878d100a2112054c5430101028e452880511e1027604e80a90146246a054c0a300ee02dc05480a300422112051c021013a028c055887100ee078442f40ab813a020405480ab0a862682055c05f00ee05b4058807700be04b40b640a9813a076c051c5470042005c05580a8813b028c98b8021002a02bc0ed8845013a215c3c68712815f008400b80ab83aa211a051c081002e028c2a18930814f017c02540a38042074c42f80ad055e218c3308850813b008400b8085010e21144ad88468103005c49e802103a621aa010c0210102027444c40818042060c6f08081123202ac3c587d9014e2624051875312c9028e01080a30cc202f2053c0a300420214044853d241e25da051c021133e028c44c805f118e029c4c480b3010a022485a918d12ee00dc4dd40a78ae600840c180a31132378436b409d8262008448c8085010e0272051c021010a021c02f88c7123202764cb8209041a4cdc4d54021802e150c04e802106fe021404480831c4e053c789409d8042028c042808901060f2c04e80af1236233c1d480a6815f028c010809d079602140448083015e23ac1d180a6815f028c010809d079602140448083074a029e78b814f1c590276042808911e2250c49888d30756423c3c5878d0fb220cc8c69021176e24bc2c092811259008604280210b0202746c180a711e2234c84790af1741029e02f8d83013a00842c08085010e029c45180af113d029e8a380210b0202746c180a701aa037e0f080b681ab0214043926f132e1a843528209041a12449b488e2814f021404380df10ed027605189a103c2250a010c087013a029c0108083029e3872053c021013a028c0418087029e03540768e1902a2029a076c083010e05441e540d58106021c70f40a78db6250c48d83a311d502766b7809d228e07f4041813f02fe12444cc80ec813b008404e81271ade451c041817f092241bc26081fd25760404338803520ae23040b986d5095a4f4c06a860b0c12383204ec1270106451c05180a7028a020c0bf84911332027471f86d11c5505160fe8e15027e171c7a74127827e35ba010c127228e07f404280831ade051495d802102fe194c24881791bea381c3058e0482f3125c4d241458cea04fc04280830da237e209fc4c1092e03ec2734127810a021c4508f09027e3c1c8e291470b8e049a09fc49709820dac32c85730699049e5e9888e814f02140438931134202dc47e86a102fe1242051cd7f027e451c0a280a3010e021478680a70cb2021404385e109224d8c78186130c123bec785825b1e01029e05188a11dca02042d6865906d617a42bf86d7014e1d840cb852f024d028e77286ad010a020c0fe86550e66071c9bc9049080e156c05185bb1bea381c29b8d41107a37fa0a2c6ad228e05146bf87330a3e4de20a2c13f029e020c0438d7f0abe060411d8de9022e05120a8c37f1c2d04fe09f814f0e66451c0428089010e3c1416d93ec829f064c0ca86d6827f1ccc0418089010e386c700813f12c505160ad8002827f0dfc71340f78cc2249a076ce111c7a) (ReplayFast.packedGroup 6 0x29c09f863300c605749cb82a10ce905760388aef029f029c3198071027e053c01b8966829f45647f2923a827f4764319834300de33a40cf86750d120b8432c827f0f2e301a053c34300de1a7c36388170f0e029c0e7813f14ba1dac603413fa0ee0824031869f0d8e20843ce813f272e1ad490481e5240104fe1a181cf0d3e01bc36388170f0e01c4530876b1815029e1a1805f00de02160e989e480e31a7c1d48071014e1b1c1e683f7102a208425f81af0ef21e741ec82c501e20212053c0710c6604fc053822f068601bc88685e123ee456209fc34300de01c402f813f05c243bc5a9413f827e46e2042c0850cd504fe8c0879a810b1e543f1813f029e01ac1a54071868601c404291b90f3620640a990aa810b017c1d4834300de001c31c83cd07ee19a43338581035e03c43b48063041241dc59988bd010901c60a98070814f0ea47768707212901c603783a90d3e1b1c1fb8817102a1dbc7e2807103b6161452784b5036e017c4f240718d3e1b1c410879d07520f34333866914aa0f640eb81cb131e1a7c36388170ede029c753807082a718e40034121835e01c2088c2c10df902762268006810b1994038402d87562c2200dc3a90ef64052003c007159e001c0518153010a2db400d8007013a102c3298d8324ca2a0433a8d87122a0b8455b892b1569006e00d9335000d006e0f88a9e800f06b42d881ad02a6078c04e8111005a07fc00d81530cc204840f181f71042017c0be800702da306411380b6800f076c0f1812f123e0024122815d000e30720bec05f1096276c5168a1514061a640fb88151f8a205c3b7812f21364a44684802702fa082c16541ff835a0e040f18111146a054c01684e90036076c640402d835a054c0ff8395005a198488f859c805b07fc1ca81ad02a600b43308213223e3172109c1e303fe084c0ae8b851a55084e00481ff83c606b41c0809d022204bc02f8a6d157e27142e9895e8223078c0d6809d03fe47d43a1811100be054c1c081e310fe29b455f8abb12be2a7c34c817c83ff006c0a941e383c606ac2d841e383e22af43a781f1157a04440f18c6303e233c455e41f1813a06b62f581ac83cf0e743c841e38cc2054a0cac05f0dce0cbc37282d705b619e432d86ef032a11e417a895683930bdc39241c598fa28c418a41c380be127a0e0d3df1ff60cec98a41bb8f9a1de418383a7028e0d44308852083731db46bb41b780c6357c4fd41a781e205ca0d0d1f505fe19d406682670342018a0d1cb6723d228320d0c6c323b206e41968544819b017c00e40a38146193493240a38a7e068c17f805f22e6193406687c104be1b4c42e80a3202e1064910839e8147068c0518d8305fe0682071c88d1b6d033632681a301c61f0412f86d30d1235746ee82610146110406680ad1eee079c2a040cd8346033412f87c0819b068c32686d30d1246241308d5d019a109c6c182ff22e602b42868eef24aa055c81c904f20fa1aa20d1c64d0ce906863268061879601848c8419f8cea402c373419783fe05b20cac4950cf1014e3388052831348d40c486788327451c04f418f831e064c65e418fa1ee063c61b81951faa074c52441519a1e213c25f83a9060e1e743bb870707b235dc7fc80f1035e05420cacad3032a064e0c78c37015a078465b418f83262b4c0c781958cc632f20c7c18f1e6a194434481951dde32320cac1930cca2b4a0c9c41b031f08ac1ad818f197a04143318ad312d20dec2ab83e917e64c0c524418f86b6017c59f818f173a07dc40b876f266e082484d8bf2831f1f4c6a840c5846e03120bdc25902f5027e9709191081202b42c4841d268e108404f91c5232216cc4b182db2242035a0c2c0d901ba0f0481b411d823a337a0c0c995112105160a287b0800f001c0e2417d800e168a05cc007017105e6003851682ef001c9c84173800e1be20b1c0071021054600392928283001c0a0414f800e48ba0a2c0070de104fe00387288183001c0604135800e1c82098c0070de9049e003882480e3001c830401b824e04c42f58381025e017c00d849d228e2f741a08a348037230c0988127041a09140168135003601c40318cf1153e074c4e24071800e1a647e9807110fe2aec2d18a9e824f198c09388c2826304fc331813500361b5c09888170a7a3f0c0ae413f826a006c36b8663024d04d612282091186198c09781270bd60e040bb8131102d049e02f8a6d073a244c09341318ede396484d80711bc5049e4ed81d3161904864ac8a9e822300242a241019e223c3c2288d44807700ec62840f783c22b62076ce85168903560ea81d3187902ce03a80828163198c55240af810a020a051c64d06a5021e02f916e810b06ac1c0408398f2017c5a4808719b2020c529812d015e0214621808719b218e41ed8cd68107021462180a304124cdc669866315c20bcc37980828147021c66c805f169235445d3812f0d96205c3b7909b17f902160518084815f47b45fe40a385a6021c0518fdd19a5028e33181f515c1021e99a80871885026e1c2801c810f150c042c1e11999020e3308c98808314a480e402f8082456a010cceb00ee337200bc129005d001e00b8007102e07dc00b8021010602144678007102e1a7c363863312361e6404383d90742480404d84911ace243a043c2e1263d021604380170042021400388170d3e)) (q (ReplayFast.packedGroup 6 0x205c3c3881500ee004c7fd8bf101aa13ac0dd8c06804f017c013805916ae1a7c0418d510a2a205c40a882100921e1c3bc879d0382302a02cc027004a017c1d4805919960c1c6eb851480b3009c02f80591612052c29e8b3c80b33f0418383a9102e20543b78779214a06f2013c05f004e2ed45438aff0c4e2d9a013c02500be009c00c89fb15fe2ed45b3858d2049009e0128023010620547e28027176a2e6c02c81f5175101665b4909c804f001c013863900be016404181d9102a20845848fc502a1016660581d107c9009e0118b97073a15f402f86c7102e20544108fc50f3a009c1ec82e100e201645ab81491815016681085810b1e01640094071967a05245f8402796d200960428027004a04140d084b9082500960428071002604140128027204a205c40a876f0f0e1f3404d8d770a7a203c56880a117e1026e3b78105014e350a042c105004e021404d80a7a3ea461a04dc007020a009c0128071002602140d08083103e1fac40a87791f8a205c3ea869f060e4d4c04d808723ea104a043c5850e12021a04dc76f1aee1e1c66f8ae3014202da043c58525f24a5c60f8e7107660ec49ab84d102ee03043df905102d246342a884f108d902160d081050106205c3b790a30a2a04145b34071820a009c0d08083102e1dbc03890a30a2a2d9a038c1a1020a020c03888168107409475d4071804e04140d0876f11b6104c0388815204901c60d191871246104a016c3b90175009601681a1020a244c01391bb0826409401288170ede0e42012c02512e2307a016c9130d86008c2a24027a37604140138a7705fe2bfc003802d0cca427c599402d94ee05b417f81a116ae0f6c5a986390cca2ccc0168501002500b601680ee804f0bfc8dd81a1020a2d5c489816d0a0200962258013802601d404180250a7e004a012c027004a01c45b98c3100be2c4c18380130a86009c012807116e630f41a28bc280e346ec04d8012807f1edc0034025804a00fc009805f01462d0a012c02500e23f5401f808680e300fc331805f14e500fe01f8663015e029c0098085060e0ea45c0853f00e102160138084815f02c40098543015e004a042c085002502c6331803f804a02cc01181e1016602c401f80a70db20f540128cc9195a25f40138ba3123a0c1c0a390151c8a268c3bd877f0e0e1df4003820b041e16442c9876f0f6620cc3cd90191a1e254c1ec812b017210440b08163026210a423140b381ee02c62a18012815f028c66440a78166004a01fc0a30025009e6c18013804a004c0418193228e11bc01f8027004a004c0418193015e2e940fb88210f3a1ae463e80a7187e260c0c340af804a451c05380b101da004c057803f0d3618e4363866110421e7401380250106451c331888b150a062c56140ed804a451c07687430cc62b72076c027004a004c041803f228e064c02f80a7168630fc5d28adb199e07dc900881710420e843b787870f3a0f649678bfa804f009400980830326476408780ed004e202c66740ed821e0094009803f228e017c057863b0e8603b483b8b44821f00940098083007e0d0c8a380af032618e4013813b08dd009e0128013010600fc053869f0326017c5a18c3f17f60c241d1821502b640ea009c03f004a1b640138fdd027e42ac0098153199d004e01f8027014e004c01286d91fba2e945fd830b187e0ea49cb827f12de0e2a013c013007e04ec2f58025014a07d42374013807e07dc410879d102a3f1440e87f3102e1e1c09783430d32029c01281830226053c5528889152642c40139291035e0b1407884bf021e04d43988737002607cc0b592c8829f00fc0fb80250db23f74331813f902e1dbc0538c3f00be2fec5a18127a1360c2404a4113a28e0092087c3a5248e0e3c3418311061e05ac39e90510fc6049c060866b00da186206ac62d0b4a132a053c025228e029c06a846e8117022c08240a7807e00940d08fdc81430a5c9cc403f814e325c01f874f014103567e88024814f00947ea80a195be06ac774409590421e7440b878721624fcc9234025804a001a042c0a3174900960538095010a00940e98c40804b029c05081d3004a02140568c3e814300942e280a1014e035409680850c7641d40e98bc281ab029c02f808503a62c4a053c025014e293c3318661139233c451b40a7815a009204ac543004b0254012808501a9025604280d514350216042808b80be0202042c08b010a02540d0806f01062e945278699264d0256045933519a2025499a8395223e379204ad3352309022e04580e5266a1d3c1f8408b810a039403182090e9e354496b408580be4cd45a3806f1686017c3a78a7301ca19945974071814632ba026c08b18bd006600c834300de017c58b8307212e287a00cc34300de017c042801900e215ec1a180a7009a073c83b80490d3e01bc36388150ef21b5c410879d102e1e1c04a84e103820caa04ac05f0cf20bdc1cf40718032018c8ec80710c66067c33a8689257901c600c80710686018c045820900be01bc83b875c811701dc46182ad054e11dc1b5407180c6017c0148d7b0412029c303834300de044c1038263000e043c89e8639011641dc13489e514ee2ccc04a867e8033017c00c88171f810066038834300de2d5c530876f0f0e2da400c8c0a814f01c41a1806f014e18cc0a78a61027e361c30d413f80e2) (ReplayFast.packedGroup 6 0x4a033c69d087d012e02f804b0cc20adc038404b80964764033404b8096198c1b9804b22a2024c0fb809101521282033c04b0cc6024c0fb88210f3a04bc04887870fe2017c2a486b918fa119c3a184f5246a1d5c9f6937b07420b949b1865901c217542f482d5081a19842fc8aa1151e29bc1ec908d221d012e02586630126019c557806998fa48d419c83c70629019e2f580930106198c02581e103ee20843ce8aa70302062c08e404b8106198c02580b703c22a2a025c05f0106198c049812f00ce012c53581dd00d2004a033c6990106198c04981f7102a3f1409780910ede0c2484d90a3041e082c04a8aa7048a021c084887d10f2019c009929700ce004c27889a9183e04c41d781df02f1020e04981f7102a3f14048876f014e138405280ab0cc602bc34c80830612426c8518095048a1da41248aab0b021b74339867904ae06d41378161263102be0538093014a198c0558007254207dc40e87f3102a04bc1a180910ede227453d909b2146083c105824515e61a6c2eb931b021214f456b847d086213b430c82cf028902ae05380930cc6477c052800703ee20543e68a9d0e86019c54c801324a214f454840a7812607dc04880a70106198c8a8837301531dbc2f583092136025457740a780ee119a049c5eb003102462f5881703ee0062043c66315162aac18490e0810719843318083254229ba041c663027607dc40a8fc50af2138491f839b14d229ac53d939b252101c60378063041207dc40b876f0cc6221423d4061902a1f347e288170faa3b142c7806105a23ff2030c4eb0a3a40b4048854e80770d0c5b18136804300ec03880ab00760084030403b99ba021c01d407180c2020c03883d519d6302419b8309012632fc8f386a30f261b84170882d10661dbc3c382272136491c52f820904fe0a445f28aec812714f40ac40838106024c52f81d3189d024e0c18087015e024a052c6b922720712049c0870af23294270867905de4c1419c8314810f029466e408381060bfc8778d8906b6001c0918cbf010e1a2432b84690126138405a8cdd0152004a049c0831949021e0418d890dce1b941e183c1098a0c54652408385f60e544d686790cea2254807810301f64bfa038c34f00e213ec02f8b5511b6021c652866d010647bc604833702ca029a043c8db189e07d40ac4071810e33ac8d3839d00e1021e65f8c090d46236c627805f16aa0e9418480930dc220b43c380870719024e02f8b550612236c62783a50ae6060c2a385810b26024c3b7878706460c84923838d020e01240f5816502d6159c39c874b04220a3c23c8ca48127164c2c8858111b6313c1d286a300be2d544d38799105a0f6436f80f1058a030482880b1279604a41fa80d7122e1fec04940b18b26017c5aa830911b6313c1d286a30306151c0b5893b09de0804191827f0eda18f437f40af9bc2230a010ca5f004230240098575025a428c0b3876d0eea074c83f8741189e45dc057818c8043171452f812d135a008460490a30eda248c5d981d30a7a03e2057cfeb05322bb2055c4b9189d029e627809b097a420414e8aec814b15f40f09003189d02866f091a6813702ac68240938ae606941ce8aed1a160e6c5aa8c4f181205940498991128234143c387991b75024e1ce8082810f30243b790a3213615cc0948165053e2bb43c38309052e491c041cceb00e34014652406180be2d5202ccd470a9636a202bc05700b230d43318acf15450166051805780ae30e200bd09b2146082400b4057835630d43618663154630e48a38a19004a017c0978b11025a47b45e0403b83aa297a013cedf02be368a012c0190e9e0064327809f004a176c7778060804b4b8400cc019004a0294037853d03ea04ec331866106522a3c0498ac0804b009400c80a500de07d409d915080330094361800700be009c4998b77162e006434f83070afa00ec62286c9102e205440f87d51f8a1fac02c8c3500462aa48f5812921b6015c0098665010e30a462882e7092602fa02bcb77178e248c628807100ad016601d805880e3178486786b501e90166288932c807700940138b7700be2c5c1838007007601dc29e8013186a051c02c8c4d22be480202cc4eb0d3e18e40dd908a80772ddc5b48bc7007614f461a403b98a23f0c81e8815124600ea013c02500be001c013805915fe01c429e8b9b1f86205c3b7808303ea461c6a140838a7a2e6c8b18aff1f8620543e688170ede01dc00984eb16ce0c2406a8bb108624294290407180b22d9c003802700b2020c050809b00e10286319863912ce2ec204dc57d004a017c013805915fe020c5438301017e0c2436591ed19fe2084094879d0a1e1fec14e83d907421c64375823f0335020e8a380719752076c4fd4059804a006402c8071228e17b2038c69f004a1b0c02f80590d92205c3c3876f051e006401380710136020c35b86ec81370a3c2a440859c9a0a2a041d1d909e634b435b80831dc60c942f4813305be059441880de8107020c35b8691010a42844cc8656810b19b42db86910afa195c8d4808521b61fec0cd40858252078404640838d6e13cc0df40718d86151402cc05f0a7a016459e80931611016634f8025004e14f400c81f50d9220543bc807700260c1c02c8ad109d640540dd83a124022baa02cc0270a7a009400c81f51aa21a7c36488210f3a))) (q (q (ReplayFast.packedGroup 6 0x29603980bf0602476402f8fd7092a0e7c05086b70e320cbc10286910bd21fa4696813311b90286010854480e7008402d82f70cf202840398fd5133a0652039c021209e01cc37783c90df61baa050c1ab0022008405a80a10cc20252050c0b500b606ac00880210cc2025c0ed80a101f101de377897480c747642154021815633c42a180ad002202ac02d82dd019e03cc2eb81f500be430c0108077002602a40528097012602bc2758063060e1fe40b383a323f502ae861802100ee004c2a180ad0022017c4a580a9014a119c05584eb015e08341df85430d6a03cc9e281b88043150c010410381ae230a040c4cf000d016e8dd8081072a230c17d8679201e016c69e839511da03ec88f84e70a8a3f9c1e940178ede1e1c00b40fd8cc60042010c0ad0cc2004600880208143004405040f980220b3207bc01101f903d600884b68133004404c404580220112079c01106b503be008819881db00441ee40df8022329206bc0111bc103560088bba8183004473c40bd80222e7a05dc01117e902e60088cb8816700445e540b180223122057c011172502ae0088aca8153004459b40a58022323a04bc011185902560088c9e8127004451f409180222742047c0111635022e0088ae681130044556408780222bd2033c01118ad018e0088be880c3004454d404d8022284201ec01115a900b60088a78804b00444f4401d8022292a00cc637000d0046008801900c6464c008801d005a0094699402b8222000200cc019004b017c0158011003a317a00cc02500320094015801100be050c01e805f004a00ac9a6831903f6141490c932c807b00941fa803d06924cb201ec1f70056119c04a40258c9e44ac2fd80250c9e4b9410b92ab23e241b42ae932c8057007401e86c30022018c110804f0a8a004401e80630056007402f804c80570094122801d007a1b0c00880630442013c2a28011007a018c1108061003a1b0c027802d0cde00ac008803d00c608842b7801d005a0094097821f0412017c1c9842501e6047c2e78b17010e2c22030c01d005a004401e8063044200940fb88170ede1b0c027821f0412017c00980610aea019c0d88129064e279459e809116ad018601281f7003a00b4008803d00c60884009881f0fd6205c3b780070d86013c104805f0e06065c7388061194d019e01e88c301161962015c02d0022017c015403d804a1b0c044402b94c2302c9818b568023009400886bf265a15f436b80110d16009435e86bf0d72025c0158769004a025c344865708f211d42e1402b812e138490b858107be004c0d5802d000e00940fb88150f9a019c0498681198240b46744011815214148a38025012e02a420f8417040600ac83686950baa02ac0ba8013011e02bc008865b0cf21b9c23a82ea8023019c04b841f004a080c20b802b066602ac8368695011e08940ba81330afa1b0c057801102e200f44d78544807b00f42df40118266025c20b841f004a15f4996875b135e053425284c9002216fa033c1ab004a07dc40a857d005a14f436b8093014a302c0338cc0811f025c20f802b0afa023c36b87fd213d023e04b8025083e105c83686c3011d02be04b841f0056009420b906d0d86124c270865b011f07f480083748057023c0158c688153025c012857d01520d2427986bf027204cc97880ab84061d82054d32d012e001c2708fe3228243e47f28229213d029e27a8012814b06ac01281f7102a3f1400e805f005a2c5c59e8b57039a2c2204bc025012e15f405280771fa6119a052d32d012e00dc2a44097804a07dc04b802302de025204bc57d0dae4cb41ce816f15de024e0128245000e0e740fb88150f9a20743d9812f014e024c052843124a2004c27a914907be119404b8d85081a19e42668460812f13d48a483df08ca361404b8678814b009400e805f005a31340528b528127007402f802d167a024c56840a7804a0914003802d03ee20543e6881d0f6604bc4888bf1180e494400984f507be11946c28679099a3edc206809787ea173c0c882ec812b00b400e80a7012e2bbc04a911280c300940fb8007005a018464540a7805a070a052c1f7102e1dbc84d88210f3a04bc0f64097805a2a5a04ac8170ede049a049c02d186a189c5f8401d80be00741bd8024812307dc40b87d5005a163c80f81671611022e153839d00c500b6330802c80df0fd4009404b88d61a52016c04b228e01bc0458063041207dc40b87d5009600240498091012a112c009805f012e2c145028beb17be39642c78913005a407a04bc01300de07dc40b87d50096002404580a516722cb419f89dc812b018c104812f185e2efc50b922b161e0e6446181d5184d024e048808b0096017c0d08b0f228e02945df40918126024404a804a8127024c045804b016e451c47c4091812602440458bea8127024c04b80a5811601bc0318b8b03ed025e8a3804a81270244049805f0116012c59c809585ba451c03740938116012c02f816d03b6451c4ee409187aa024404585eb0d86012c02790ab102a3f140498095012e017c0b686211659025e02f81f510c102568558309012a48aa049c0912156205c045804b0126230c0fa839900c628145828209025a3962049c3d50bd61b0c04b804a812317ac0978018811702f4025408783ee20843ce8e432161012e045804a8107158c009407181ae) (ReplayFast.packedGroup 6 0x4400f8023006b00440e981308047008c008866300b60024044803d012201cc0ed80f3006a022a011c02323ca0214059805f004a011406b864900b60024079892500e6015c11388330dc2160467880c100f501168f288c30c92016c00480f300e6011402b81db017102ce8f28015001202ca042d1e5002a002404280b38c9203ba042c02300b6479400483a500ae01cc32480f28047016c0598cf1004501762bd8009014e0174006807b80ba013a02dc009021e1512027c0a701fd008e01180b6809b198c030401d80ae02f4155801c805704ac0b94029a72a012c0998e61036637c2011c1db0099006600c8d9101563db200cc09d0152364a004c53f0a7a0024011805b01e9002629f81ab005203ec1ed8015020215ec29f81ab005203ec35d86330022002427981f9079603540428f270bea3d8c20f80190246029405a8d8f1eca095413a40298a7e00a402d853f005206ac0274029805200ac0d5805f04be099c2f784f323b21cec03d81430cf604041a482d90926183a03dc53f001200a48fa81f8805314fc00a8009019a00a406a87aa805300ac27981ab00be14fc1348649020215ec04280cd0052005400480d50796363c03d850d0a6a355203dd2ed1ec602bc7b2402b8056043c29f81ab0056016c00881010af6400c076402b801214fc0fc81ab002a01ec00880d507963dac793811b0046192429e81f91ed6046403f90f904de0974710802b1eb101fe6c7807f015202ac06d8f630b7a3d9208cc0810231046e29f811a80f714fc03d8135020204740d5800909c2049209ac1ab0a7e01ec080811d0022016c27080ec80f714fc0118009023a04042798d2d00f501fe6c7876302c2412c743407b802a138c03f91f503f203541e58f6b1e4e363c338807b1eb209cc0fe908d1ead047629f8123021e04d402d853f03560472076c66301d904d60808fd10247002429f81f9002a048a080c1ab0a7e0402098c661012504be7908fb30a963ec2093cd211d5602847514123879603547b3411f9b7a152c6e040098356002208dc53d01e9002629f811b0af6002406f411d81fa03b208dc53f0022198c08d853f001214f4045900303c2022208dc53f001214f407641198cc6022a082c1051ef9044e7548eaf0a963992009c041002503a602f802481cf03a40738e8282233a4c0888e8923863a2c05080b51a2e43b47474111813e023c747938f1d15043e2a180ad00b646c406f41099b8a36fc6a74079814a02d403c410782b63b5a082cf7f0a963c52003c01902fe001a00cc0190846107c00393cf01bd040606f805b009d006600c80070202004408c8006820317ac9b991032122456207fc03901050066003849322b1001e0038018803719940764019835603ea003c6330a7e028c00a810101fe1334206805f233e00640828015000e2c5c5ab816d167a0ea47408073028e1f7c4174007800e015c0f08cb4800f0054039800718a2078466f4007828e0c1c0838c451822006c3bf876f0f6602340b08006820f051c183801506862da49984105831e33a466d8b53189a161c18381472771006600c818f002a041462a81e119c504160828c4702da074c0a38a571c8a451c24c4105802a0d0c29886c1060e2e02080cd830c66467c07f8101020a028c08381e116ed041e00c8100820b028c00c8ba8820303fc6c18bab266a07845bc40ff8a8602b407dc0f300320042003c463000d03e62148006819f10b400340bf885e001a05ac453000d02be22880068157115400340a988b6001a03dc07b000d029622f80068143115c003409f88b2001a047c44f000d01de22e800680e710c400340698a8e1e0a009c5650025018e239801280bb11e400940538ae6004a01cc56f002500de2bf81e6805b028c7ee4025804a016c01686650152198c0728010804b00940e9808e804b009401b808f004a00e40088663005a07d40f0816c807300547ee8024806f016c1cb802d0cca3f3c054403589c2093a010c65301fe43b4837826b0da6150c34586891046200c28740158142194c01080a1006a00540344021802a027c06f4015a28e005200fc661012d0056039801518fa1ae402f871b0dce1b949f6839f038e132436b8559062a0efa00ac06300e600dc36b801501564e3c05286e523b201cc05080370dae02ac029801f0d1e0e0a00fc073014a1b9400f849b006e1b5c02e80ab23b202840298021002a1b9c37d800718fa1d7c07d80770ce23b1c327828f1bda39a432a811b0d2a06741aa80390202481c33f861f058a373a00fc0370dae017415380a50dce476403980ab0dca0284029802100ee19c400f8657080e1a541aa835e803f00dc36b805d00e602ac8ec80a100a6008400a80a50dca1bec34786550b16007c0d8405d80e600dc36b80ab23b202840298021002a029437286e70df631f43af80fb0ce2193c02f8659056a197c347825123c2143c133805d0c2902ae05286e523b219e40c482a30992196a01bc6d5262e00dc0398c7d014a1b9437381c723b2008413e81c8814b1ae403940a180e647643a440759046143a01ac653006901ce03a8035835601cc01a900501bd00d603980a10a920efc34486590cae02940558035095a4d1424186790dd6036c8d640ab80420a3480089570dd502960108d89030a3c6c25640a180e6008405081230a89028605282e70141)) (q (ReplayFast.packedGroup 6 0x214004805f00c205b400b8067001a0114094806f0c6a00947c48f95011e3e3c024c4c30e2101169e590a302ca1db47e28044801b00242848505076e001c7c8800d1f2a009428c80131dc1003626292c5225a003201cc05b0436016c01c922d016e01840318e430091018e0348a27202a01c45c1877a8073002431a80a7007231dc2c0831f010a018435186e1105a1dbc046812902b6143c00b859b0ffe042c77080791db9011e1a186070db2004400b86730cea011c0318f4d0db6021406240478986266420284448003011c000401380260002035c2590001019e049800080cb09ac000406384a6000202cc2650001014e02980b5014a3472029cd2501563a92028c051013e023c7c640519f0e02d47c2403f9e9238bc79791fd1ec100ce019803f013e02a46d2403f9b4201dc7c940339f0e36740528f8a805702d40508dc0803300ac00c8fb301423ea2018c233058a1e92011c5d727d6008c10683070d4a00c4035806d26a61dfc3f985f30c3100c6078812127d5008e25f90228037000403d801b0045000602680330356000402f8017013602449b3815702aa00c406c82f703dd006601580ab014a3e9c7d6854b1e3900060d5800900660064343800110de00fc87680511da6023c04c405180120064000886f0066056c041403f807e3b52000c009006600643438001002e014c7bc809f00a1014e00480b5013a3b6c7b8815b0a1a0442028ced51eda143401fc15b1d15006600480510db200cc92a850d27ea0064000803f015226dc2248d971b360f4c36d807e8033495428693f5001200cc9c7801700323662028c01500a2016c0f0806080a3014402b809101350146028801500cd0146019805b002a017c0a3851100c6014403e8065060e07542eb8089027a014c053807300b23b5204cc0171db5020e00b811080b33f944d88082807700ec04c8b94804b160c2c7806080470164012802280b336ac7d080a11f2d0046317801080430084008403b80b200ea057c0590679010e02c8042815b01644b040a380b210ca04dd0270021026602c8b62812f01641f9409580b22352049c6cf002102463588010811701644f7408980b22892043c05911e5015e02c8056810b01641e5407d80b22c7203dc6d1002101a602c8b7480cf01645be406580b23142031c05918a9014602c8c4a805f01645004003800200bc74180651d56014412c82651cea39ac0f4800280a3018c0288065821a0042031c0110002018c3688eaa80c7018c00880671d4600041bf8d2100ee019474e40678c66109c09380638002096473a82651cd607a40178e8304e23aac001d0f90006039c14d91011d5900be00082531cea097c735826d1d5600bc38587bb0b963ab2017c01100c600041358d2104da3aac1bf802f024e3a740048065900e036c0ab852680c7000413580eb1a4101462938533024d011e0bd8010802700441bf92b30b36004a019cdfd002100060008d9502c2493c747850d022a00fc85c85331fca4ae40828070800300442a1801100c6041c747805121923d7c87c8e29104603840048ed70a1a3dbc02380330c960974134868700023cb47ba81e923fa0b047f783ed017e050411a40338022018c0838e8f001214347b788230196031c9368f810b82023c7ba84431fca00cc02780690209018e00480111b064d9a01ac0db01960374262803480c3004402c80a319be312c3318ae903a6451c52d405b8a86004202cd335002101366c18010806f26d467c808f10924e12015c109006e02d40154037806e36da01ec11700ca01a403184a2806f36cc2a58d48806300c42f78278806b4164027402d8012348c80e850e804b01dc0478db48037006c052809f016a369a00dc01b1b5e02746dc40239f5602bc6e1401d803a007c011802500ee00ae08f8d4c804b3e6c2a58f188047029404f8058803f007c052809f1b59007e6e080771f3d0076084884d015204ba00dc0a901563e6200cc08f00ee364a00bc6530023005c3a78010802f004402d80170032039404b401980b6005c3328088802f00440728011002a00b4056801b002202b404a81db0125004600c80170022198406f801d03ea01f200ec019002e00d200cc01100b6007c00bc0230056007400b805f004a129c0da84e10012040c096876922223a2c7ba850d1fc643e400c402b81fa016c044801d03a6024200ec0e9003a008e0048544803b005400881f5003a198c043401d803a008c00481f501fa00f402482e1213d008e00881f50099007602d8011228e198c0444017802a016c004806d004603a4015806100f6021400b87e7105a007402b80670162033c0398587213a26342e483ad224e05da00ec015004603a4015806100f6021400e8009006e0914077401d802e20b402d81830012035400e84bd00ce4274058408580b60044330809700f60044330807d83c2025203dc02b0046060c081406180c2091400480bb00e603ca030c0150046016c015839d01aa0f2c2be805b001207e407b807c80570044331802a808b1a8c37085810b1e01c2015c05b01d20054008800901320224030803d010e0124351806d019e03e402286e10dbe16042c78593058a01c40b289412796082c10780f1005501263c9809b0b02163c0b28070808b20b43b787872136428c88793250416012409582bf0352069a011c05b0046) (q (ReplayFast.packedGroup 4 0x6487c806b001e18a40028097087600da00cc01f0769003e0048085001a005c03380010d1e1a4c28285070082029c27b800321f201ac30e8cfb0c52036c069803b087602bc0408e32800700cc0358629087601449f44001802e003404280010afa142400180230065000e0ea80968003002400b800d004a000c00080a3003a006c0ea850d012e00a400992b302ae160c0cd8019053e031c00740298072014c293401d804a000c00b806700d61ed2000c60700be019c00b800d010a00ac03290f900b201ac000803f00a24f6c02a810b0192031c5ec90d28007019c004805f001a021438880cb01b6055c001801d0a1a042c29385c7004d007600b80750065000e004806700be3f9438880db02ae032c068804f004a005c00680a30b06000c040803b0052143c03a803d003900a600b850d02160ed40528f508007019c00b80091dea07840ad804300061434014402580ce002402f80250806111a012c017001a02140048025006200ac057804527c236d2022c5c700a605846db402b808a171c7ca802b1f1d01167c68f930142368201cc52700f20ed2018c0170045009600b850d0036008e032867a801b003402d80ac801b06ac3a18009001a063c02d805f00ae02dc5cc8cbb02da3fd465a9125008e030c68180310045003601c805b016e) (ReplayFast.packedGroup 3 0x2a013400080210006000400b80050a1a142400383b500264acc005811302c20422002c0090002000c033800d010a07840ea8057001e00442be8005005a160c0134011805e02243d1808a801f025c004800100ce003400c801103c2003a00cc05f009100460018009014600340338001000a160c2be802d00be005c07180af0bca004428383b50142023c6d640118afa143c02581330639003e04a8086800b017c01a8071009e01bc0c8847f1181000e004800d0b8a000431a84c518ee017493a4001802200240338017001a0214000868f0d261414283804109f2029c00180a30b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30919 : (runProg 6 (evenMask 217) (s30919,get4 s30919 0) p30919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h106 h108 h117 h119 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z4966 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5567 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6926,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z194,(R Z4206 u100 100),Z194,Z194⟩,⟨Z1044,(R Z5210 u100 100),Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R Z5692 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),Z7120,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4390 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5326,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2126 121),Z6724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z4624,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1431 84),(R Z5445 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z6829 u28 28),Z2401,Z2401⟩,⟨Z3578,(R Z7761 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z4986,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,(R Z5597 u100 100),Z1757,Z1757⟩,⟨Z2649,(R Z6992 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z287,(R Z4258 u93 93),Z287,Z287⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨(R Z1971 u118 118),Z5737,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3029 57),(R Z7151 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4422 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5354 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6743,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7390,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u80 80),Z4671,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1553,Z5480,Z1553,Z1553⟩,⟨Z2430,Z6851,Z2430,Z2430⟩,⟨Z3633,Z7810,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z5011,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R (R Z2691 u20 20) u56 56),Z7039,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5259,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5806,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3069,(R Z7217 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u12 Z496 12),Z4466,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1340 u122 122),Z5390,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2274 108),(R Z6763 u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3456,(R Z7594 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z4923 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1588,(R Z5512 u93 93),Z1588,Z1588⟩,⟨Z2452,Z6875,Z2452,Z2452⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5046,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1839 u44 44),(R Z5658 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7061,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R u120 Z2070 120),Z5845,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7263,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4532,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1379,(R Z5420 u93 93),Z1379,Z1379⟩,⟨Z2339,(R Z6805 u119 119),Z2339,Z2339⟩,⟨Z3525,Z7703,Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4944,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1654 u128 128),(R Z5534 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z4971 u93 93),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5575 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4221,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),Z5221,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5707 u100 100),Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z7129 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4394 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5334 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6730 u119 119),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,⟨Z3593,Z7773,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z4993 u100 100),Z909,Z909⟩,⟨Z1767,Z5602,Z1767,Z1767⟩,⟨(R Z2661 u119 119),(R Z6996 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z293,(R Z4267 u100 100),Z293,Z293⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨(R Z1976 u118 118),Z5745,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3033 57),Z7161,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4428,Z440,Z440⟩,⟨Z1315,(R Z5361 u100 100),Z1315,Z1315⟩,⟨(R u108 Z2219 108),Z6748,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3390,(R Z7523 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4686,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1560,Z5488,Z1560,Z1560⟩,⟨Z2437,Z6857,Z2437,Z2437⟩,⟨Z3645,Z7824,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5024,Z969,Z969⟩,⟨(R Z1816 u100 100),Z5636,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7045,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5263,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7230,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4477 u100 100),Z512,Z512⟩,⟨Z1361,Z5396,Z1361,Z1361⟩,⟨Z2308,Z6772,Z2308,Z2308⟩,⟨Z3489,Z7603,Z3489,Z3489⟩⟩,⟨⟨(R Z754 u80 80),Z4929,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1600 u93 93),(R Z5516 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5194 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,(R Z5673 u100 100),Z1871,Z1871⟩,⟨Z2843,Z7088,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),Z4366,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5297,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R (R Z3260 u125 125) u128 128),Z7270,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z620,Z4592,Z620,Z620⟩,⟨Z1387,(R Z5426 u93 93),Z1387,Z1387⟩,⟨(R Z2346 u125 125),Z6811,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3547,(R Z7738 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5540 u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6905,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z4977 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z5586 u93 93),Z1724,Z1724⟩,⟨Z2629,Z6968,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5226 u93 93),Z1077,Z1077⟩,⟨(R Z1946 u46 46),Z5724,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4400 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),Z5343,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z6735,Z2189,Z2189⟩,⟨Z3357,(R Z7355 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z684,Z4650,Z684,Z684⟩,⟨(R (R Z1472 u30 30) u61 61),Z5459,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,(R Z6840 u28 28),Z2418,Z2418⟩,⟨Z3609,Z7780,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z4997 u100 100),Z932,Z932⟩,⟨Z1773,Z5617,Z1773,Z1773⟩,⟨(R Z2665 u119 119),Z7016,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z297,Z4282,Z297,Z297⟩,⟨Z1119,(R Z5247 u100 100),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z5791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),(R Z7172 u119 119),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,Z4443,Z472,Z472⟩,⟨Z1325,Z5366,Z1325,Z1325⟩,⟨(R u108 Z2223 108),Z6753,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3430,(R Z7568 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,Z5494,Z1571,Z1571⟩,⟨Z2441,(R Z6862 u119 119),Z2441,Z2441⟩,⟨Z3654,Z7835,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1000 84),Z5031,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1822,Z5642,Z1822,Z1822⟩,⟨(R u84 Z2707 84),Z7050,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z326 71),Z4318,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5279,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z5826,Z2048,Z2048⟩,⟨(R u108 Z3117 108),(R Z7248 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4486 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1365 u28 28),Z5402,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6793,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z7630,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4935,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1604,(R (R Z5523 u93 93) u100 100),Z1604,Z1604⟩,⟨(R u108 Z2491 108),Z6889,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1016 84),Z5199,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1897 u53 53),(R Z5679 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2923 120),Z7099,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4371 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 Z1217 120),Z5305,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),Z6714,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z7276,Z3319,Z3319⟩⟩,⟨⟨Z626,Z4602,Z626,Z626⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨(R u126 Z2382 126),(R Z6817 u119 119),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,(R Z7746 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),(R Z4954 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),(R Z5553 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,Z6910,Z2570,Z2570⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z4982,Z897,Z897⟩,⟨Z1744,(R Z5591 u100 100),Z1744,Z1744⟩,⟨Z2637,Z6973,Z2637,Z2637⟩⟩,⟨⟨Z269,Z4247,Z269,Z269⟩,⟨(R u54 Z1086 54),(R Z5230 u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R u57 Z3019 57),Z7145,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6739,Z2207,Z2207⟩,⟨Z3375,Z7372,Z3375,Z3375⟩⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨(R u126 Z1544 126),Z5474,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2426,(R Z6846 u28 28),Z2426,Z2426⟩,⟨Z3615,Z7801,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,⟨(R Z942 u20 20),Z5005,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z5623,Z1790,Z1790⟩,⟨Z2674,(R Z7021 u119 119),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),Z4287,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R Z5252 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z5800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7203,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4451,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1336 u122 122),Z5372,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2233,Z6758,Z2233,Z2233⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4730,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,Z5502,Z1579,Z1579⟩,⟨Z2448,Z6867,Z2448,Z2448⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4091,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),Z5040,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,(R Z5654 u100 100),Z1830,Z1830⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z7057,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4327,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5837,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3211,(R Z7254 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z545,(R Z4494 u100 100),Z545,Z545⟩,⟨Z1370,Z5410,Z1370,Z1370⟩,⟨Z2323,Z6798,Z2323,Z2323⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z773 16),Z4939,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5527 u93 93) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4201,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z1020 84),Z5206,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u117 Z1905 117),(R Z5686 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R Z7106 u119 119),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4378 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5315 u100 100),Z1222,Z1222⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6719,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3324,Z7290,Z3324,Z3324⟩⟩,⟨⟨(R Z646 u93 93),Z4618,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1422 84),Z5438,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),Z6822,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R Z7752 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),Z4959,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5559 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),(R Z6922 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4967 u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5570 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6927,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4210,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z5211,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R Z5696 u100 100),Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z7123,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4391 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u120 Z1228 120),(R Z5327 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),Z6726,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4628,Z652,Z652⟩,⟨(R u84 Z1435 84),(R Z5446 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6831,Z2402,Z2402⟩,⟨Z3579,(R (R Z7768 u28 28) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4989,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1758 106),Z5599,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2655,(R Z6993 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z288,(R Z4259 u93 93),Z288,Z288⟩,⟨Z1104,Z5238,Z1104,Z1104⟩,⟨(R Z1973 u118 118),Z5738,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3030 57),Z7153,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4424 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5356 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),Z6745,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z703,Z4674,Z703,Z703⟩,⟨Z1554,Z5481,Z1554,Z1554⟩,⟨Z2431,Z6853,Z2431,Z2431⟩,⟨Z3641,Z7815,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5021,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1813 u100 100),Z5631,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2694,Z7040,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z318 71),Z4295,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z5809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7219,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z497 12),Z4467,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1341,Z5391,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6766,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3469,(R Z7595 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1589,(R Z5513 u93 93),Z1589,Z1589⟩,⟨Z2453,Z6876,Z2453,Z2453⟩,Z3689⟩⟩,⟨⟨⟨Z87,Z4099,Z87,Z87⟩,⟨(R u84 Z1009 84),Z5049,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1840 u44 44),(R Z5661 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7063,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5292,Z1184,Z1184⟩,⟨(R u120 Z2072 120),Z5846,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3256,Z7265,Z3256,Z3256⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4535,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1381,(R Z5422 u93 93),Z1381,Z1381⟩,⟨(R Z2342 u125 125),Z6807,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,(R Z7733 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u16 Z778 16),Z4945,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5535 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z6899,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,(R Z4972 u93 93),Z873,Z873⟩,⟨Z1706,(R Z5576 u93 93),Z1706,Z1706⟩,⟨Z2620,Z6963,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4224,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5222 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4395 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5339 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6731,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3351,Z7341,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z663 16),Z4646,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5453 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2411,Z6837,Z2411,Z2411⟩,⟨Z3595,Z7774,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R Z4994 u100 100),Z910,Z910⟩,⟨Z1768,Z5603,Z1768,Z1768⟩,⟨(R Z2662 u119 119),(R (R Z7000 u28 28) u119 119),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z294,Z4272,Z294,Z294⟩,⟨Z1110,Z5242,Z1110,Z1110⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z7165,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4434,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1317,(R Z5362 u100 100),Z1317,Z1317⟩,⟨(R u108 Z2220 108),Z6750,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4687,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1566,Z5489,Z1566,Z1566⟩,⟨Z2438,Z6858,Z2438,Z2438⟩,⟨Z3647,Z7825,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4073 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5027,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,Z5637,Z1817,Z1817⟩,⟨(R u84 Z2701 84),Z7046,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z322 71),Z4310,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7231,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4478 u100 100),Z519,Z519⟩,⟨(R Z1362 u28 28),Z5397,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,Z6773,Z2310,Z2310⟩,⟨Z3491,(R Z7611 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z761 16),Z4930,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1601 u93 93),(R Z5519 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u108 Z2481 108),Z6885,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),Z5195,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R Z5674 u100 100),Z1893,Z1893⟩,⟨(R (R Z2848 u53 53) u56 56),Z7090,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4367,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u84 Z1209 84),Z5298,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z5862,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7271 u119 119),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4594,Z621,Z621⟩,⟨Z1388,(R Z5429 u93 93),Z1388,Z1388⟩,⟨(R Z2347 u125 125),Z6813,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7739 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z4951,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5541 u93 93),Z1659,Z1659⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z4978 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u42 42),(R Z5587 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2632,Z6969,Z2632,Z2632⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1079,(R Z5227 u93 93),Z1079,Z1079⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z7135 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4402 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,Z6736,Z2200,Z2200⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z686,Z4651,Z686,Z686⟩,⟨(R u126 Z1539 126),Z5462,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2420,(R Z6841 u28 28),Z2420,Z2420⟩,⟨Z3610,Z7789,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5000 u100 100),Z935,Z935⟩,⟨Z1779,Z5618,Z1779,Z1779⟩,⟨Z2666,Z7017,Z2666,Z2666⟩⟩,⟨⟨Z298,Z4283,Z298,Z298⟩,⟨(R Z1124 u118 118),(R Z5249 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),Z5795,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7175,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4445,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1326,Z5367,Z1326,Z1326⟩,⟨(R u108 Z2224 108),(R Z6754 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1572,Z5497,Z1572,Z1572⟩,⟨Z2443,Z6863,Z2443,Z2443⟩,⟨Z3656,Z7846,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),Z5035,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,Z5645,Z1824,Z1824⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7051,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4319,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5280,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5827,Z2052,Z2052⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7249 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4490 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1366 u28 28),Z5403,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6794,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,(R Z7631 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4936,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1605 u93 93),(R (R Z5524 u93 93) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6890,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4191,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5200,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,(R Z5680 u100 100),Z1899,Z1899⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),Z7101,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4372 u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u84 Z1219 84),Z5306,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6715,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3320,(R Z7277 u119 119),Z3320,Z3320⟩⟩,⟨⟨Z629,Z4603,Z629,Z629⟩,⟨Z1392,Z5435,Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R (R Z7747 u28 28) u119 119),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z828 1),Z4955,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),(R Z5554 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2573 54),Z6918,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z4983,Z899,Z899⟩,⟨(R u106 Z1746 106),(R Z5592 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2642,Z6976,Z2642,Z2642⟩⟩,⟨⟨Z270,Z4248,Z270,Z270⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u57 Z3020 57),Z7146,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z6740,Z2209,Z2209⟩,⟨Z3378,Z7375,Z3378,Z3378⟩⟩,⟨⟨(R Z699 u80 80),Z4665,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1545 126),Z5475,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2427,(R (R Z6847 u28 28) u119 119),Z2427,Z2427⟩,⟨Z3616,Z7803,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5006,Z943,Z943⟩,⟨Z1791,Z5624,Z1791,Z1791⟩,⟨Z2680,(R Z7026 u119 119),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z310 7),Z4288,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u118 118),(R Z5253 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z5801,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z7204,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z485 106),Z4462,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1337 u122 122),Z5383,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2241,Z6759,Z2241,Z2241⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4731,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨Z2449,(R Z6868 u119 119),Z2449,Z2449⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4093,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1005 84),Z5041,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z7058 u28 28),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4334,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨Z3231,(R Z7255 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4495 u100 100),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1373,Z5411,Z1373,Z1373⟩,⟨Z2332,Z6799,Z2332,Z2332⟩,⟨Z3521,(R Z7689 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u16 Z774 16),(R Z4940 u100 100),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1633,(R (R Z5530 u93 93) u100 100),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6894,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4203,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z1021 84),Z5207,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1908,(R Z5687 u100 100),Z1908,Z1908⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),(R Z7108 u28 28),(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4379 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1223 120),Z5316,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2121 121),Z6720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7320,Z3325,Z3325⟩⟩,⟨⟨Z647,Z4619,Z647,Z647⟩,⟨(R u84 Z1425 84),Z5441,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6824,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3574,(R (R Z7753 u28 28) u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),Z4960,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5560 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6923,Z2596,Z2596⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4968 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5571 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6930,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4212,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z5214,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,(R Z5697 u100 100),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7127 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4392 u93 93),Z387,Z387⟩,⟨Z1235,(R Z5329 u93 93),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6728,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z653 16),Z4631,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u84 Z1438 84),(R Z5447 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2404,Z6832,Z2404,Z2404⟩,⟨Z3589,Z7769,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z4990,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u100 100),Z5600,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2659,(R Z6994 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z290,Z4263,Z290,Z290⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R Z1974 u118 118),Z5741,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3031 57),Z7156,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4426,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5357 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2216 108),Z6746,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z704 u80 80),Z4675,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1557,Z5482,Z1557,Z1557⟩,⟨Z2433,Z6854,Z2433,Z2433⟩,⟨Z3642,Z7818,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4067 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5022,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),Z5632,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2696 84),Z7042,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z319 71),Z4306,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5261,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5810,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7220,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4468,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1355,Z5392,Z1355,Z1355⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6769 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3472,(R (R Z7596 u28 28) u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R Z4925 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1597,(R Z5514 u93 93),Z1597,Z1597⟩,⟨Z2454,Z6881,Z2454,Z2454⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R u84 Z1010 84),Z5056,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1842 u44 44),(R Z5662 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7066,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4351,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1203 u20 20),Z5293,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2076 120),Z5852,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7267,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4547,Z599,Z599⟩,⟨Z1384,(R Z5424 u93 93),Z1384,Z1384⟩,⟨(R Z2344 u125 125),(R Z6808 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z782 16),Z4946,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5536 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6900 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z4973 u93 93),Z882,Z882⟩,⟨Z1712,(R Z5579 u93 93),Z1712,Z1712⟩,⟨Z2623,Z6964,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4226,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5223 u93 93) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7131 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4396 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1250 57),(R Z5340 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6732,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3352,(R Z7342 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4648,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5456,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,(R Z6838 u119 119),Z2412,Z2412⟩,⟨Z3596,Z7777,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z4995 u100 100),Z915,Z915⟩,⟨Z1770,Z5606,Z1770,Z1770⟩,⟨Z2663,Z7003,Z2663,Z2663⟩⟩,⟨⟨Z295,Z4278,Z295,Z295⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨(R u7 Z1981 7),Z5789,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z7166 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4435,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1320,Z5364,Z1320,Z1320⟩,⟨(R u108 Z2221 108),Z6751,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3427,(R Z7526 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4688,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1568,Z5492,Z1568,Z1568⟩,⟨Z2439,Z6860,Z2439,Z2439⟩,⟨Z3649,Z7830,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5029,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,Z5638,Z1819,Z1819⟩,⟨(R u120 Z2703 120),Z7047,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4311,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5267,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5822,Z2030,Z2030⟩,⟨(R u108 Z3105 108),Z7240,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z535,(R Z4479 u100 100),Z535,Z535⟩,⟨(R Z1363 u28 28),Z5398,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6774,Z2313,Z2313⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4931,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨(R Z1602 u93 93),(R Z5520 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2482,Z6887,Z2482,Z2482⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5196 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1894 u53 53),(R Z5675 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2850 u56 56),Z7096,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4368,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5301,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),Z5868,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7273,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z623,Z4595,Z623,Z623⟩,⟨Z1389,(R Z5431 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6815,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3563,(R Z7741 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z4952 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5551 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R Z6907 u28 28),Z2564,Z2564⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z4979 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1736 u42 42),(R Z5589 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,(R Z6970 u119 119),Z2634,Z2634⟩⟩,⟨⟨Z267,Z4235,Z267,Z267⟩,⟨Z1082,(R Z5228 u93 93),Z1082,Z1082⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7136 u28 28) u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4403 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z6737,Z2204,Z2204⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z687,Z4652,Z687,Z687⟩,⟨(R u126 Z1541 126),Z5463,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z6843 u28 28),Z2423,Z2423⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5001 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5619,Z1787,Z1787⟩,⟨Z2668,Z7019,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z4285,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z5250 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z7178 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4447,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨(R u108 Z2225 108),Z6756,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3441,Z7580,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4706,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5498,Z1574,Z1574⟩,⟨Z2444,Z6864,Z2444,Z2444⟩,⟨Z3658,(R Z7852 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5036,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z5646,Z1825,Z1825⟩,⟨(R u117 Z2764 117),(R Z7052 u119 119),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4320,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5283,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z5830,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4491 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1368,Z5406,Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),Z6795,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z7633 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z4937,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1606,(R (R Z5525 u93 93) u100 100),Z1606,Z1606⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4195,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1018 84),Z5201,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u117 Z1900 117),(R Z5681 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z7102,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4374 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),Z5312,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6717,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3321,Z7284,Z3321,Z3321⟩⟩,⟨⟨Z632,Z4614,Z632,Z632⟩,⟨Z1393,Z5436,Z1393,Z1393⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6819 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3569,(R Z7749 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),Z4957,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R Z5557 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6919,Z2576,Z2576⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z4984,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1755 106),(R Z5593 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2643,Z6979,Z2643,Z2643⟩⟩,⟨⟨Z271,Z4249,Z271,Z271⟩,⟨(R u54 Z1089 54),(R Z5234 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4420 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),Z5351,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2210 u44 44),Z6741,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3380,Z7381,Z3380,Z3380⟩⟩,⟨⟨(R Z700 u80 80),Z4666,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1546 126),Z5476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2428,Z6848,Z2428,Z2428⟩,⟨Z3619,Z7806,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),Z5007,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1803,Z5625,Z1803,Z1803⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7035 u119 119),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4289,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5256 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7207,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4463,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1338 u122 122),Z5384,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6761,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),Z4921,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R (R Z5509 u93 93) u100 100),Z1585,Z1585⟩,⟨Z2450,Z6869,Z2450,Z2450⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),Z5042,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1834,(R Z5656 u100 100),Z1834,Z1834⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7059,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4341,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5287,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2059 120),Z5841,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7260,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4506 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1375,(R Z5418 u93 93),Z1375,Z1375⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,⟨Z3522,(R Z7690 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4941,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1634,(R (R Z5531 u93 93) u100 100),Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4204,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),(R Z5208 u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u117 Z1909 117),(R Z5688 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2939 57),Z7110,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4386 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),Z5320,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),(R Z6721 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u93 93),Z4621,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1427,Z5442,Z1427,Z1427⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6826,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3575,(R Z7754 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),Z4961,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5565 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6924,Z2602,Z2602⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4970 u93 93),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5572 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6931 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4218,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z5216,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z5701 u100 100),Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7128 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4393 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5333 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6729,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3339,Z7338,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z654 16),Z4642,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1443 u76 76),(R Z5448 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2407,Z6834,Z2407,Z2407⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z4991 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R Z2660 u119 119),(R Z6995 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z291,(R Z4266 u100 100),Z291,Z291⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨(R Z1975 u118 118),Z5742,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3032 57),Z7158,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4427,Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5358 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),(R Z6747 u119 119),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3388,(R Z7522 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4685,Z705,Z705⟩,⟨Z1559,Z5487,Z1559,Z1559⟩,⟨Z2435,Z6856,Z2435,Z2435⟩,⟨Z3644,Z7821,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4071,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5023,Z958,Z958⟩,⟨(R Z1815 u100 100),Z5633,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2697 120),(R Z7043 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4307,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5816,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7227,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4470 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1358,Z5395,Z1358,Z1358⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,⟨Z3475,Z7598,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1598,(R Z5515 u93 93),Z1598,Z1598⟩,⟨(R u16 Z2463 16),(R Z6883 u119 119),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4103,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1011 84),Z5193,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1844 u44 44),(R Z5672 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2842,(R Z7085 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5296,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2078 u100 100),Z5855,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7269,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z609,Z4590,Z609,Z609⟩,⟨Z1385,(R Z5425 u93 93),Z1385,Z1385⟩,⟨(R Z2345 u125 125),Z6810,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3546,(R Z7736 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z811,Z4947,Z811,Z811⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5537 u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6903,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R Z4974 u93 93),Z884,Z884⟩,⟨Z1713,(R Z5580 u93 93),Z1713,Z1713⟩,⟨Z2626,Z6965,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5224 u93 93),Z1076,Z1076⟩,⟨(R u54 Z1940 54),Z5723,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4399 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1253 57),Z5341,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6734,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3353,(R Z7354 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z683,Z4649,Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z5457,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2413,(R Z6839 u28 28),Z2413,Z2413⟩,⟨Z3608,Z7779,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z4996 u100 100),Z917,Z917⟩,⟨Z1771,Z5607,Z1771,Z1771⟩,⟨(R Z2664 u119 119),Z7007,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z296,Z4279,Z296,Z296⟩,⟨Z1116,Z5246,Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5790,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z7170,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4439,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1322,Z5365,Z1322,Z1322⟩,⟨(R u108 Z2222 108),Z6752,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,Z7537,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4702,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1569,Z5493,Z1569,Z1569⟩,⟨Z2440,Z6861,Z2440,Z2440⟩,⟨Z3651,(R Z7831 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z5030,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,Z5641,Z1821,Z1821⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7048,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4315 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5277,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5823,Z2041,Z2041⟩,⟨(R u108 Z3107 108),Z7241,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z538,(R Z4482 u100 100),Z538,Z538⟩,⟨(R Z1364 u28 28),Z5401,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z7626 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),Z4932,(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1603 u93 93),(R (R Z5521 u93 93) u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u108 Z2485 108),Z6888,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1015 84),Z5197,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1895 u53 53),(R Z5678 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2851 u53 53),(R Z7097 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4369 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5302,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2099 57),Z6713,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7275,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4598,Z625,Z625⟩,⟨Z1390,Z5432,Z1390,Z1390⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6816,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3564,(R Z7743 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),Z4953,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z5552 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2567 54),Z6909,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z4980,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1743 106),(R Z5590 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,(R Z6972 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z268,Z4246,Z268,Z268⟩,⟨(R u54 Z1083 54),(R Z5229 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨Z3018,Z7143,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4414 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5346,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,(R Z6738 u28 28),Z2206,Z2206⟩,⟨Z3373,Z7364,Z3373,Z3373⟩⟩,⟨⟨Z695,Z4654,Z695,Z695⟩,⟨(R u126 Z1542 126),Z5473,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R Z6845 u28 28),Z2425,Z2425⟩,⟨Z3614,Z7798,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3939,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5004,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5620,Z1788,Z1788⟩,⟨Z2669,Z7020,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z4286,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z5251 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z5797,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3056 121),Z7179,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨Z2226,Z6757,Z2226,Z2226⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),Z4707,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,Z5501,Z1578,Z1578⟩,⟨Z2446,Z6866,Z2446,Z2446⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1003 84),Z5037,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1828,Z5652,Z1828,Z1828⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z7054,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4322 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5284,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),Z5831,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7252 u28 28),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4493 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1369,Z5407,Z1369,Z1369⟩,⟨(R Z2321 u61 61),(R Z6796 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,(R Z7643 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u16 Z772 16),(R Z4938 u93 93),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u16 Z1614 16),(R (R Z5526 u93 93) u100 100),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4199 u93 93),Z141,Z141⟩,⟨(R u84 Z1019 84),Z5202,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u117 Z1903 117),(R Z5685 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),Z7105,(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4375 u93 93) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5314,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6718,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3322,Z7285,Z3322,Z3322⟩⟩,⟨⟨Z638,Z4615,Z638,Z638⟩,⟨Z1421,Z5437,Z1421,Z1421⟩,⟨(R u126 Z2388 126),Z6821,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z7751 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),Z4958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R Z5558 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2579 54),Z6920,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z4985,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1756 106),(R Z5596 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2647,(R Z6981 u119 119),Z2647,Z2647⟩⟩,⟨⟨Z286,Z4255,Z286,Z286⟩,⟨(R Z1097 u30 30),(R Z5235 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨(R u57 Z3022 57),Z7150,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4421 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5352 u100 100),Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z6742,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,(R Z7387 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R Z701 u80 80),Z4667,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1547 u93 93),Z5479,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2429,Z6849,Z2429,Z2429⟩,⟨Z3620,Z7809,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5010,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1805,Z5626,Z1805,Z1805⟩,⟨(R Z2690 u20 20),(R Z7036 u119 119),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4291,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5257 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7208,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4464,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u122 122),Z5385,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6762,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3454,(R Z7592 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4922,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1586,(R Z5510 u93 93),Z1586,Z1586⟩,⟨Z2451,Z6872,Z2451,Z2451⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z5045,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,(R Z5657 u100 100),Z1837,Z1837⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z7060,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1177 u119 119),Z5290,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u120 Z2064 120),Z5842,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7262,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4510 u100 100),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1378,(R (R Z5419 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2336,Z6804,Z2336,Z2336⟩,⟨Z3524,(R Z7692 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4943,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1637,(R Z5533 u93 93),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4205 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z5691 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2941 57),(R Z7118 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4387 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5321,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2125 121),Z6723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,Z7324,Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),Z4623,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1429 84),(R Z5443 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),Z6827,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3577,(R Z7760 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z851 65),Z4965,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5566 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6925,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30919 ok30919)
