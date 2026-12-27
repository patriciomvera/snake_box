import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s36103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350985707564) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 1035927976699035702) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117051) (lf 1117021365750022244) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 7674539171474529533974) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9731907717) (lf 9328836680) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 1117018064396517434) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182403) (lf 8191075019440519381000) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 7305793443383040573466) (lf 16712081637) (lf 16712081637))) (node (node (lf 11879456909) (lf 136355146457194) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 1080980466318344264) (lf 35737416622125) (lf 35737416622125)) (node (lf 43985633099844) (lf 7305586270103599759372) (lf 43985633099844) (lf 43985633099844)) (node (lf 16712130791) (lf 7453277330577507614758) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515657) (lf 1116992775226048564) (lf 1515657) (lf 1515657)) (node (lf 100617327796375) (lf 8486484175180238897236) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586627) (lf 7305586274501646270484) (lf 6107586627) (lf 6107586627)) (node (lf 3227943) (lf 8191246185913173721150) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 1080962874132037643) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1144014369366655030) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371806279240076607646) (lf 6493884492663606050824) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 7453232285785140805654) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 1008918475777507404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 136352327336000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630151028807) (lf 828755799051681800) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175161519) (lf 828753601639006240) (lf 16175161519) (lf 16175161519))) (node (node (lf 12013707411) (lf 7822257251347178405932) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 1144034160575987784) (lf 16174817457) (lf 16174817457)) (node (lf 6376005711) (lf 7231844329804901122060) (lf 6376005711) (lf 6376005711)) (node (lf 17114587327) (lf 7453277332776530870314) (lf 17114587327) (lf 17114587327))) (node (node (lf 981886983751221386) (lf 1144013269854912564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622839) (lf 9371981933915436531796) (lf 16711622839) (lf 16711622839)) (node (lf 14295802005) (lf 8191075026037589147668) (lf 14295802005) (lf 14295802005)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 954865381221548043) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 7822284280641524072506) (lf 15369412773) (lf 15369412773)) (node (lf 869299194036617376) (lf 7305577260705321746440) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 8191210135125922136086) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 1026937272601968724) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1144019866924793920) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 7231979435594699227144) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144042963649282222) (lf 999900283084193824) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 117110136283283) (lf 1080958476085690412) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 136355146186824) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434569) (lf 7674611223571009454092) (lf 62127843434569) (lf 62127843434569)) (node (lf 3326217) (lf 882806693846089776) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1117012566435643444) (lf 4228112411) (lf 4228112411)) (node (lf 12550824107) (lf 1144037459110920278) (lf 12550824107) (lf 12550824107)) (node (lf 51683154083914) (lf 7305676346494193844244) (lf 51683154083914) (lf 51683154083914)) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 981890281211904064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 7822338323837052616762) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 828747002958528520) (lf 1613893) (lf 1613893)) (node (lf 64878099054630) (lf 7453232287984164061210) (lf 64878099054630) (lf 64878099054630))) (node (node (lf 1695903) (lf 136354072682586) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1144050657679884352) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 6051198665889813790732) (lf 120410282221763) (lf 120410282221763)) (node (lf 64877763379250) (lf 828759099465662500) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12416376981) (lf 1080958476085805100) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 8634103159368411021388) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 7453340366678639755276) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293463) (lf 936853188446388286) (lf 3293463) (lf 3293463))) (node (node (lf 4362346527) (lf 8412553067204515938358) (lf 4362346527) (lf 4362346527)) (node (lf 35738356244527) (lf 1117018066544001114) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 8191210134026410508308) (lf 53332690001999) (lf 53332690001999)) (lf 9060401163)))) (node (node (node (node (lf 548869) (lf 98965106786356) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 7822338321638029361206) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117039) (lf 1117024664419172454) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 828750302432985110) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 106507) (lf 125353386082376) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 1117021362931449914) (lf 1515697) (lf 1515697)) (node (lf 125908377182341) (lf 7010501413119470108680) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 7674737332057157451802) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 14026940553) (lf 139654620864638) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 123151745466440) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724082885) (lf 6051225687487578062860) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107160603) (lf 8043645206227906461748) (lf 6107160603) (lf 6107160603)) (node (lf 9076653869361651925158) (lf 8412724220483030745172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 7010456383720266088468) (lf 14295916691) (lf 14295916691)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 1144013269854748683) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 8412724203990356328502) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362584096) (lf 7305541231908302716936) (lf 4362584096) (lf 4362584096)) (node (lf 6913040483) (lf 7674611229068567592982) (lf 6913040483) (lf 6913040483))) (node (node (lf 774698310208405636) (lf 136353133158476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167038635) (lf 1117004870659440704) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687883331) (lf 828759097586614280) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114685671) (lf 7674593220167616217120) (lf 17114685671) (lf 17114685671))) (node (node (lf 14161207443) (lf 7822284272944942678060) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1080987063388209224) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 8191075021639542636556) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 936849888971980842) (lf 3195139) (lf 3195139))) (node (node (lf 1812111373) (lf 8486457135990288580660) (lf 1812111373) (lf 1812111373)) (node (lf 16711688377) (lf 1117024663211212884) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 828752501322055700) (lf 65426780905495) (lf 65426780905495)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 1053944576715079738) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1116998273186922554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6644342851) (lf 5682272789415183171592) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 6051252716781923729434) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 136353669611527) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1117012567240949824) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985364615176) (lf 8191210127429340741640) (lf 43985364615176) (lf 43985364615176)) (node (lf 7583957040) (lf 7305793446681575456800) (lf 7583957040) (lf 7583957040))) (node (node (lf 117110136283269) (lf 8412634126500250615852) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 139654620758088) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 7305703363693911605260) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293453) (lf 999900284157935664) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 8486529193584326639668) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 136354743484502) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 7231916391796985692180) (lf 122610245066955) (lf 122610245066955)) (lf 3162463))) (node (node (node (lf 319495) (lf 136352327852096) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 8855392020763685584954) (lf 11879637157) (lf 11879637157)) (node (lf 55530505150531) (lf 7674539163777948139528) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023655) (lf 7305676349792728727578) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1008918473160097864) (lf 4228243495) (lf 4228243495)) (node (lf 129207314800843) (lf 828743704692031500) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 909828290805055524) (lf 1859795) (lf 1859795))) (node (node (lf 1319063) (lf 8486484153190006341676) (lf 1319063) (lf 1319063)) (node (lf 65425170161703) (lf 1117021364139409484) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080987069898670284) (lf 7453367388276404027404) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277083) (lf 936856486981271620) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 7822284278442500816950) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356211743) (lf 1117024663613866074) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 8191237155624174780436) (lf 52232909938767) (lf 52232909938767)) (lf 864785695783780396)))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8486457137089800208438) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 1144050660901109872) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 7453205264187376533526) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 131950724382792) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 954868679756546112) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 6494001586253917896712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 58830449360938) (lf 6125057710773940551712) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7674638256168252833928) (lf 6863008545114027376684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 131948912230472) (lf 11879702701) (lf 11879702701)) (node (lf 114362968260804) (lf 7231817308207136849932) (lf 114362968260804) (lf 114362968260804)) (node (lf 2089087) (lf 7231979452087373643814) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 98961818452020) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 8486529211176512684116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 7674539170375017906196) (lf 1744981) (lf 1744981)) (lf 3178801))) (node (node (node (lf 1335443) (lf 100064886964278) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 1117018064128081974) (lf 12148056227) (lf 12148056227)) (node (lf 12953575601) (lf 5534689829625983565832) (lf 12953575601) (lf 12953575601)) (node (lf 6913024067) (lf 855785094336987158) (lf 6913024067) (lf 6913024067))) (node (node (lf 918828891447050372) (lf 116554004594699) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8633859947400709554314) (lf 8486457142587358347328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768159698950) (lf 7674638242969750470664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114685615) (lf 7231916398394055458848) (lf 17114685615) (lf 17114685615))) (node (node (lf 1220629) (lf 918828887084433452) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1080989262411497544) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 828753600296828940) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 7674701312056231444522) (lf 3318163) (lf 3318163))) (node (node (lf 1744994316) (lf 981883680853770292) (lf 1744994316) (lf 1744994316)) (node (lf 34638576050203) (lf 1026940568519524438) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950549) (lf 8191093040436098662420) (lf 16711950549) (lf 16711950549)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 136351925231674) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 981886979388538938) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 6493929528659879837704) (lf 14161584323) (lf 14161584323)) (node (lf 55531914428452) (lf 7305631313796454940698) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695889) (lf 119856096297046) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 8634103152771341254720) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 7453376393276635529224) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174948529) (lf 8191246169420499304480) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777031044682629126) (lf 8265096202707324796972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140413874196) (lf 8855392030659290234956) (lf 29140413874196) (lf 29140413874196)) (node (lf 62128917192721) (lf 855785093665898508) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244303) (lf 7674728336952530599984) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1117019163505508404) (lf 14966595743) (lf 14966595743)) (node (lf 1532085) (lf 136355548889174) (lf 1532085) (lf 1532085)) (node (lf 122060489244874) (lf 855785094202769428) (lf 122060489244874) (lf 122060489244874)) (lf 3342687))) (node (node (node (lf 1368199) (lf 112159246352456) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 1026922976333447226) (lf 12416589991) (lf 12416589991)) (node (lf 55531042054213) (lf 6272613635771236352008) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 855785094605422618) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731785) (lf 136354475335776) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 1080976068271767624) (lf 1450159) (lf 1450159)) (node (lf 8634058124478226456714) (lf 7453151215494289850380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 7453340379872779288612) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 8486511174787770613804) (lf 10805747849) (lf 10805747849)) (node (lf 531458844581576726) (lf 1008922871206690900) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1080987069898670224) (lf 8191246158425383026700) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089))) (node (node (lf 12953329809) (lf 8486367065097252634678) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705591) (lf 8855464099248444571744) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 7674755343157132083220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 918828891312324652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1008906378532274230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588751548590) (lf 5903588682303826657288) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332622835744) (lf 7674584207470803320854) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1155085) (lf 954875280248963148) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 1026926274868215872) (lf 58827831894059) (lf 58827831894059)) (node (lf 43435608825923) (lf 7305658325498614562824) (lf 43435608825923) (lf 43435608825923)) (node (lf 129207784521898) (lf 7231862355198526914592) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812127763) (lf 1116992774689177644) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1035947767908483144) (lf 11879686289) (lf 11879686289)) (node (lf 114362968211596) (lf 6125039685380314759180) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523595838) (lf 7674755353052736733222) (lf 8523595838) (lf 8523595838))) (node (node (lf 120409073868947) (lf 1035926877187407924) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526455) (lf 9371972926716181774420) (lf 12953526455) (lf 12953526455)) (node (lf 46734747664404) (lf 7231844334202947633172) (lf 46734747664404) (lf 46734747664404)) (lf 3309873))) (node (node (node (lf 1089541) (lf 136351656796214) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 1117021362663014454) (lf 12148121765) (lf 12148121765)) (node (lf 106115691323553) (lf 6124985639985762959368) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 936849887629803542) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 1008922871206674439) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 9371900858127027437632) (lf 1417261) (lf 1417261)) (node (lf 126457663250566) (lf 891813890416492552) (lf 126457663250566) (lf 126457663250566)) (node (lf 1144046262452797614) (lf 882806692772347936) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 5704425477) (lf 1008900880974020652) (lf 5704425477) (lf 5704425477)) (node (lf 12148170899) (lf 1080990361923141704) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 8191102043237306908684) (lf 1695943) (lf 1695943)) (node (lf 3211529) (lf 7674737340853250474026) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 136351522144308) (lf 2214846487) (lf 2214846487)) (node (lf 32438948806682) (lf 1144034160575987798) (lf 32438948806682) (lf 32438948806682)) (node (lf 16644833492) (lf 7305658332095684329492) (lf 16644833492) (lf 16644833492)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 105557948629003) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1053944574500208698) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 7453160220494521352200) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 7305649328194964455450) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302663) (lf 16643702795) (lf 1302663) (lf 1302663)) (node (lf 11611185293) (lf 1117019164310814784) (lf 11611185293) (lf 11611185293)) (node (lf 99740291179273090748661770) (lf 8191291192222633558024) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 1117009267363840044) (lf 12282224791) (lf 12282224791)) (node (lf 12416622741) (lf 8412724216084984234060) (lf 12416622741) (lf 12416622741)) (node (lf 101553901350691461298454544) (lf 936849886958714892) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162391) (lf 7674755358550294872112) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 1144050656874577972) (lf 12819095703) (lf 12819095703)) (node (lf 1482925) (lf 8486511200076538052698) (lf 1482925) (lf 1482925)) (node (lf 999919527894007962) (lf 936849887495585812) (lf 999919527894007962) (lf 999919527894007962)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 116553870278667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 8855419042361449857082) (lf 1368201) (lf 1368201)) (node (lf 97926090784102505085681668) (lf 7231844327605877866504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 936849887898239002) (lf 1892581) (lf 1892581))) (node (node (lf 5436088337) (lf 136354743804004) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1008922871206674504) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 6124994649384040972300) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7453376408669798318116) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515669) (lf 1117019162968637484) (lf 1515669) (lf 1515669)) (node (lf 135802505339063) (lf 136353669627988) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107603027) (lf 6124994653782087483412) (lf 6107603027) (lf 6107603027)) (node (lf 3227941) (lf 7453367415764194721854) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453079184) (lf 100061330079798) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96114251527134608856891422) (lf 1117024664016519264) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 140202833862875) (lf 828747003898052630) (lf 140202833862875) (lf 140202833862875)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 90117) (lf 837768490630152203) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 1080963973643829302) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 1117024664284954724) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612319) (lf 8191048005539336503318) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1122437) (lf 119856096297032) (lf 1122437) (lf 1122437)) (node (lf 1515685) (lf 9371972912422530613306) (lf 1515685) (lf 1515685)) (node (lf 125908377247941) (lf 6272631650169745866760) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 7453367395972985421850) (lf 1974501) (lf 1974501))) (node (node (lf 14026940557) (lf 136355549077616) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 136353669611592) (lf 62126769446959) (lf 62126769446959)) (node (lf 43985633099788) (lf 7453160222693544607756) (lf 43985633099788) (lf 43985633099788)) (node (lf 16712130743) (lf 7674638259462424887334) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 837768491569725492) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 8855419056655101018196) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586579) (lf 7453160227091591118868) (lf 6107586579) (lf 6107586579)) (node (lf 3260711) (lf 7674755366246876266558) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 136351521865735) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8265123229802647207990) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 828739306377019400) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7674593214670058078230) (lf 15101206689) (lf 15101206689))) (node (node (lf 112709673787525) (lf 1008918476045942860) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1144019866924679232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 7231889363602151653384) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114734823) (lf 7231871362397781671968) (lf 17114734823) (lf 17114734823))) (node (node (lf 14161191059) (lf 1116994973712465964) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 1026943867054456904) (lf 16174686353) (lf 16174686353)) (node (lf 5302214727) (lf 7305631306099873546252) (lf 5302214727) (lf 5302214727)) (node (lf 140204243140798) (lf 855785095679164458) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8043618172539877081226) (lf 1117004869854134324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515701) (lf 8855491114249139077204) (lf 1515701) (lf 1515701)) (node (lf 117112082825364) (lf 6125057704176870785044) (lf 117112082825364) (lf 117112082825364)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 102260353220619) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 864793388808405050) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 7453151213295266594824) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7674728322658879438870) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 1035944471588290644) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 8265123235300205346880) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535120437257) (lf 7305766411889671651336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 7305766425083811184672) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 136350985158700) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 1144042956669141064) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 828759097855049740) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178765) (lf 891813893100847152) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 12550758555) (lf 1035953265466703958) (lf 12550758555) (lf 12550758555)) (node (lf 51683154083866) (lf 7453250299084138692628) (lf 51683154083866) (lf 51683154083866)) (lf 3244369))) (node (node (node (lf 1105927) (lf 1035933474257109003) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1117004870256787514) (lf 15503646887) (lf 15503646887)) (node (lf 42336097181763) (lf 7231817306008113594376) (lf 42336097181763) (lf 42336097181763)) (node (lf 531481387455791142) (lf 7674593216869081333786) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1695919) (lf 136354072313867) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 954875276826345544) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 7453277329477995986980) (lf 2023651) (lf 2023651))) (node (node (lf 1237141) (lf 136350985273388) (lf 1237141) (lf 1237141)) (node (lf 34638307680279) (lf 8855464088253328293964) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709085556881) (lf 7674701295563557027852) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326231) (lf 999903583229689918) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293663) (lf 8486340043499488362550) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244511) (lf 9371972930014716657754) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701911) (lf 7305793440084505690132) (lf 69825498701911) (lf 69825498701911)) (lf 123154362793995)))) (node (node (node (node (lf 548871) (lf 98960878764043) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 1117004869988352054) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117023) (lf 1144050660230021222) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 7010483406417541988374) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 221195) (lf 126452897726536) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 1117024661466382394) (lf 1450121) (lf 1450121)) (node (lf 1026937276964839618) (lf 7453223270889304653832) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925227) (lf 8191246166121964421146) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 810742495758942252) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 125351037157448) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 6272586616372495335436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144050661371723958) (lf 909828290939273254) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 6107127827) (lf 1116998272784269364) (lf 6107127827) (lf 6107127827)) (node (lf 9076653869361651925142) (lf 8486511196778003169364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 7231817312605183361044) (lf 14698569923) (lf 14698569923)) (node (lf 3244331) (lf 8191246189211708604484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 100064618414134) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1117015865104793654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738289045536) (lf 7453115184498247565320) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181475939) (lf 7231916392896497319958) (lf 7181475939) (lf 7181475939))) (node (node (lf 918813498284261508) (lf 136353132675083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129204361715875) (lf 8043735284817523802176) (lf 129204361715875) (lf 129204361715875)) (node (lf 56630687948871) (lf 7010555456314998652936) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772475599) (lf 828755800662294560) (lf 15772475599) (lf 15772475599))) (node (node (lf 12013756563) (lf 8043645201829859950636) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 136354475016264) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 828752500785184780) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 999900283755282474) (lf 3227907) (lf 3227907))) (node (node (lf 2214764557) (lf 8855392017465150701620) (lf 2214764557) (lf 2214764557)) (node (lf 16711688377) (lf 9372026969911710318676) (lf 16711688377) (lf 16711688377)) (node (lf 531476438915366982) (lf 7305649324896429572116) (lf 531476438915366982) (lf 531476438915366982)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 1080966174479351866) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 918836583665827898) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 5903633718300100444168) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 828750302701420570) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1187975) (lf 136353669611531) (lf 1187975) (lf 1187975)) (node (lf 11879686315) (lf 8412724209487914467392) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 7453367386077380771848) (lf 1663051) (lf 1663051)) (node (lf 7583957040) (lf 7674728328156437577760) (lf 7583957040) (lf 7583957040))) (node (node (lf 954862087049461892) (lf 1117004869317263404) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140413874196) (lf 8412670172889455689804) (lf 29140413874196) (lf 29140413874196)) (node (lf 62128917192777) (lf 7453277316283856453644) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326221) (lf 7231979457584931782704) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 8855464075059188760628) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 1144039658134208598) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7305703368091958116372) (lf 122610245066907) (lf 122610245066907)) (lf 3244383))) (node (node (node (lf 581639) (lf 136352327270411) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 1117009268303364154) (lf 12416508069) (lf 12416508069)) (node (lf 55531042021443) (lf 8191047997842755108872) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892551) (lf 7453250302382673575962) (lf 1892551) (lf 1892551))) (node (node (lf 2214731789) (lf 1080987064931844192) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1026932871938015304) (lf 11879702699) (lf 11879702699)) (node (lf 129207314768067) (lf 7010429357724455305228) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 936849888569327652) (lf 1859763) (lf 1859763))) (node (node (lf 12416376969) (lf 8855419034664868462636) (lf 12416376969) (lf 12416376969)) (node (lf 65425170161687) (lf 1117024662674341964) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008921229322190992) (lf 7674728317161321299980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178785) (lf 999906881764573252) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 864791189785149494) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823350956087) (lf 9372026973210245202010) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 7453376399873705295892) (lf 69825364451415) (lf 69825364451415)) (lf 94562832187399)))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 8855392018564662329398) (lf 15235080355) (lf 15235080355)) (node (lf 140200551833775) (lf 5460866824533992112136) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 7674566193072293806102) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 16644104264) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 105558888218688) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172895966150788) (lf 828753600028393480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442827) (lf 6272631663363885400096) (lf 15772442827) (lf 15772442827))) (node (node (lf 1204243) (lf 7084369473998944649260) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 16643702856) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 7305604284502109274124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523792478) (lf 7453340380972290916390) (lf 8523792478) (lf 8523792478))) (node (node (lf 85232590957989897410068490) (lf 981883680853655604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 8634103163766457532500) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 8191048004439824875540) (lf 46734814781461) (lf 46734814781461)) (lf 3211569))) (node (node (node (lf 1597587) (lf 981884783653765174) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 9371972910223507357750) (lf 15369281699) (lf 15369281699)) (node (lf 12953575585) (lf 5682263782215928414216) (lf 12953575585) (lf 12953575585)) (node (lf 6913024035) (lf 882806692101259286) (lf 6913024035) (lf 6913024035))) (node (node (lf 139275) (lf 116557561380948) (lf 139275) (lf 139275)) (node (lf 8633913991695816810634) (lf 8634031095177303195712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113263053914246) (lf 8191147077034557440008) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114652879) (lf 7305703374689027883040) (lf 17114652879) (lf 17114652879))) (node (node (lf 3556941843) (lf 954857684640268332) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 136354743484488) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 7305658327697637818380) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 7305793452179133595690) (lf 3326211) (lf 3326211))) (node (node (lf 2147647500) (lf 1008905279020646452) (lf 2147647500) (lf 2147647500)) (node (lf 34088820293674) (lf 1035947767908483158) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843413) (lf 6494001592850987663380) (lf 1843413) (lf 1843413)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1144016568389681163) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1008908577555415098) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235326147) (lf 828744803935240200) (lf 15235326147) (lf 15235326147)) (node (lf 6778552356) (lf 7453205266386399789082) (lf 6778552356) (lf 6778552356))) (node (node (lf 1302667) (lf 123154362794070) (lf 1302667) (lf 1302667)) (node (lf 11611234445) (lf 8855464081656258527296) (lf 11611234445) (lf 11611234445)) (node (lf 58829979639883) (lf 8191246156226359771144) (lf 58829979639883) (lf 58829979639883)) (node (lf 16174948529) (lf 7674755349754201849888) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777044239291965446) (lf 8412670155297269645356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557064724) (lf 1117009269511323724) (lf 3557064724) (lf 3557064724)) (node (lf 101553310987325458780586000) (lf 882806691430170636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260687) (lf 8191237171017337569328) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8855491096656953032756) (lf 10671579287) (lf 10671579287)) (node (lf 1532077) (lf 1144046255204073558) (lf 1532077) (lf 1532077)) (node (lf 122060489244826) (lf 882806691967041556) (lf 122060489244826) (lf 122060489244826)) (lf 3285391))) (node (node (node (lf 1630343) (lf 112155286896651) (lf 1630343) (lf 1630343)) (node (lf 1450151) (lf 136351924797498) (lf 1450151) (lf 1450151)) (node (lf 55530236715013) (lf 6493974564656153624584) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 882806692369694746) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 136354475016203) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 136353132675144) (lf 11745452199) (lf 11745452199)) (node (lf 8634058123378647646346) (lf 7674512144379207122956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523800679) (lf 7674701308757696561188) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458901) (lf 8634085127377715462188) (lf 12416458901) (lf 12416458901)) (node (lf 105015777091763) (lf 1026937269984608340) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898653840) (lf 8191291194421656813580) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326241) (lf 936859785516154954) (lf 3326241) (lf 3326241))) (node (node (lf 15100813457) (lf 1116998272918487094) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 1117018066946654304) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 8191264177221939052564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 94567060389932)))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1026920777310191670) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751548574) (lf 6051162634893771505672) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510215200) (lf 8191093041535610290198) (lf 6510215200) (lf 6510215200))) (node (node (lf 42334217707533) (lf 954875280517398604) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831861283) (lf 1035933474257174592) (lf 58827831861283) (lf 58827831861283)) (node (lf 47833655337027) (lf 7453232278088559411208) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175161575) (lf 7453223284083444187168) (lf 16175161575) (lf 16175161575))) (node (node (lf 5570224147) (lf 9371765739143089799212) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 1053962166686400584) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (node (lf 17114783967) (lf 8191264187117543702566) (lf 17114783967) (lf 17114783967))) (node (node (lf 837756402512576650) (lf 1053941275965325364) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953526455) (lf 8634112170965712289876) (lf 12953526455) (lf 12953526455)) (node (lf 5704810516) (lf 7305631310497920057364) (lf 5704810516) (lf 5704810516)) (lf 3162431))) (node (node (node (lf 872488965) (lf 864793387331960843) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 1117024661197946934) (lf 11611185285) (lf 11611185285)) (node (lf 12953526449) (lf 6493920521460625080328) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 999900282413105174) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 1008922871206674443) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 981890277923536960) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177349128326) (lf 909828288926007304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992568866095278) (lf 891813892027105312) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 5704687637) (lf 1026915279751938092) (lf 5704687637) (lf 5704687637)) (node (lf 12550856883) (lf 136354877718600) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 828755799320117260) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 7674755355251759988778) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1144013269855027252) (lf 4228128799) (lf 4228128799)) (node (lf 12819325107) (lf 1026943867054456918) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 7453232284685629177876) (lf 1794139) (lf 1794139)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 918839886160166976) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 1080966172667084858) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 7674521149379438624776) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 7453223280784909303834) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433735) (lf 16644137046) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 9371981922920320254016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 5534689831825006821388) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 7453232293481722200100) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 9371900847131911159852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973625493) (lf 8634085144969901506636) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 999900281742016524) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211543) (lf 882809992917844030) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 837769591081353270) (lf 14966579351) (lf 14966579351)) (node (lf 105565599989932) (lf 8855446081551400173658) (lf 105565599989932) (lf 105565599989932)) (node (lf 1826911) (lf 7305766418486741418004) (lf 1826911) (lf 1826911)) (lf 100064618266635))) (node (node (node (lf 9740205138888510980100) (lf 116557561364552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 1117012566838296634) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 7305631303900850290696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 999900282681540634) (lf 16712081639) (lf 16712081639))) (node (node (lf 5436219409) (lf 136354877988966) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 1026937269984591944) (lf 1433767) (lf 1433767)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 1117021361991925804) (lf 12416458889) (lf 12416458889)) (node (lf 101717107859607) (lf 1144030862041071700) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 6493929535256949604372) (lf 6107619411) (lf 6107619411)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 981884780365283382) (lf 1335331) (lf 1335331)) (node (lf 96114251527134608856825886) (lf 9372026976508780085344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195679) (lf 7231817313704694988822) (lf 123710025195679) (lf 123710025195679)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 155653) (lf 864790088797028363) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 136351656247350) (lf 6644097059) (lf 6644097059)) (node (lf 106115691372703) (lf 1144050660095803492) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479630) (lf 6125039690877872898070) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1187977) (lf 123154362794056) (lf 1187977) (lf 1187977)) (node (lf 1351817) (lf 1117019163908161594) (lf 1351817) (lf 1351817)) (node (lf 117111747289221) (lf 6493992579054663139336) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 7674728324857902694426) (lf 2040037) (lf 2040037))) (node (node (lf 10805715081) (lf 136355549110384) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1144030862041055304) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336164282380) (lf 7674521151578461880332) (lf 42336164282380) (lf 42336164282380)) (node (lf 17114783975) (lf 855785095410728998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1116994974249336884) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1117012568583127124) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 7674521155976508391444) (lf 14698586323) (lf 14698586323)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 136351521865739) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8855419040162426601526) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 7010393326728413020168) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 8191102048734865047574) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 7822338327135587500096) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834057990211) (lf 7453250292487068925960) (lf 47834057990211) (lf 47834057990211)) (node (lf 17114734799) (lf 7305658338692754096160) (lf 17114734799) (lf 17114734799))) (node (node (lf 10403111059) (lf 9371783753541599313964) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 1035951066443415624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989323) (lf 7453205258689818394636) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 891813892698193962) (lf 3162371) (lf 3162371))) (node (node (lf 2214813717) (lf 8043735278220454035508) (lf 2214813717) (lf 2214813717)) (node (lf 16711622837) (lf 1117021364676280404) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 6272631656766815633428) (lf 47834326425623) (lf 47834326425623)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 981886979388424203) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 8412580091001303466042) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 7674512142180183867400) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 8191237156723686408214) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 1035944469373550603) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 8412697187890150195264) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985364631620) (lf 7453340364479616499720) (lf 43985364631620) (lf 43985364631620)) (node (lf 925776) (lf 7453340377673756033056) (lf 925776) (lf 925776))) (node (node (lf 14295408773) (lf 1144008871808401452) (lf 14295408773) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 136355548889160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 7010555458514021908492) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 909828291610361904) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 8634085131775761973300) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 1053967664244621398) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033282596890) (lf 7674611227969055965204) (lf 50033282596890) (lf 50033282596890)) (lf 3293521))) (node (node (node (lf 73735) (lf 1053947875249963072) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 8265096210403906191418) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734143692867) (lf 7305604282303086018568) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892579) (lf 6494019610548032061466) (lf 1892579) (lf 1892579))) (node (node (lf 7600842271574581133446) (lf 136354072715354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 112155958018120) (lf 3154468903) (lf 3154468903)) (node (lf 129207314784459) (lf 6272559594774731063308) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635))) (node (node (lf 10805764233) (lf 8265123224305089069100) (lf 10805764233) (lf 10805764233)) (node (lf 30239992635415) (lf 1117018065604477004) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579089) (lf 8191210129628363997196) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195163) (lf 891820490707484740) (lf 3195163) (lf 3195163))) (node (node (lf 4362346513) (lf 1116994974383554614) (lf 4362346513) (lf 4362346513)) (node (lf 69823350956091) (lf 1117019166055645274) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001951) (lf 7453367392674450538516) (lf 53332690001951) (lf 53332690001951)) (lf 126452897726475)))) (node (node (node (node (lf 155659) (lf 98965375221812) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 954863182332723254) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309471) (lf 1117024664687607914) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144037465621381278) (lf 7231844335302459260950) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 352267) (lf 131948912115719) (lf 352267) (lf 352267)) (node (lf 1515657) (lf 1144050657277231162) (lf 1515657) (lf 1515657)) (node (lf 954875284410613892) (lf 7674584199774221926408) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181451338) (lf 7674755346455666966554) (lf 7181451338) (lf 7181451338))) (node (node (lf 14027071633) (lf 8855247897879028072492) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 126450683002952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 936849888703545382) (lf 2040055) (lf 2040055))) (node (node (lf 6107389979) (lf 918833285130944564) (lf 6107389979) (lf 6107389979)) (node (lf 9076626847213796245654) (lf 8855446078252865290324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (node (lf 3260715) (lf 7674755370644922777670) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 954863185889493046) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 8486529194683838267446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362469408) (lf 7674476113383164837896) (lf 4362469408) (lf 4362469408)) (node (lf 6778806339) (lf 7453277321781414592534) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046280383705464964) (lf 136353133191244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 8265096213702441074752) (lf 129205167022243) (lf 129205167022243)) (node (lf 98530627489893313900199942) (lf 7231916385199915925512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475567) (lf 7305676353091263610912) (lf 15772475567) (lf 15772475567))) (node (node (lf 14161240211) (lf 1116998272247398444) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 1035953265466703944) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 7453223273088327909388) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 7231979454286396899370) (lf 3260675) (lf 3260675))) (node (node (lf 2147696660) (lf 1117009267900710964) (lf 2147696660) (lf 2147696660)) (node (lf 2039993) (lf 1144050659022061652) (lf 2039993) (lf 2039993)) (node (lf 531476438915366934) (lf 7453223277486374420500) (lf 531476438915366934) (lf 531476438915366934)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 136351924568071) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199971) (lf 954865381221662778) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 6051207670890045292552) (lf 13356277955) (lf 13356277955)) (node (lf 6778798148) (lf 7010483408616565243930) (lf 6778798148) (lf 6778798148))) (node (node (lf 1302673) (lf 136353670062164) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 1117015865775882304) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 7674728314962298044424) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974481) (lf 8191237162221244547104) (lf 1974481) (lf 1974481))) (node (node (lf 1237015) (lf 954857684774584364) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 8486457149184428113996) (lf 3557179428) (lf 3557179428)) (node (lf 53331750363153) (lf 7674638245168773726220) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 1117018063993864244) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 136354877718614) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 7453277320681902964756) (lf 122610245001371) (lf 122610245001371)) (lf 3277151))) (node (node (node (lf 1122439) (lf 136352327884864) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 9371900854828492554298) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 6051252706886319079432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892519) (lf 7231916395095520575514) (lf 1892519) (lf 1892519))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1035940071326974024) (lf 11879702695) (lf 11879702695)) (node (lf 8043708269824413548682) (lf 7231790286609372577804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 999900283352629284) (lf 1728691) (lf 1728691))) (node (node (lf 1237129) (lf 1117012565898772524) (lf 1237129) (lf 1237129)) (node (lf 65424633159703) (lf 1144050658485190732) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080978823360118928) (lf 7453376395475658784780) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211553) (lf 909835988728627270) (lf 3211553) (lf 3211553))) (node (node (lf 12953329823) (lf 8043645207327418089526) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956079) (lf 1144050659424714842) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418591) (lf 7674737328758622568468) (lf 69825364418591) (lf 69825364418591)) (lf 94567060275244)))) (node (node (node (node (lf 548883) (lf 98965106901044) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1117009268034928694) (lf 12013887651) (lf 12013887651)) (node (lf 140200551833759) (lf 5534653800828964536328) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510329936) (lf 8191075027137100775446) (lf 6510329936) (lf 6510329936))) (node (node (lf 1400971) (lf 16644137032) (lf 1400971) (lf 1400971)) (node (lf 32438613270563) (lf 981890277923422272) (lf 32438613270563) (lf 32438613270563)) (node (lf 1026937276964839556) (lf 7010510420318724866056) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772442795) (lf 6493992592248802672672) (lf 15772442795) (lf 15772442795))) (node (node (lf 1543675923) (lf 8043600165833586163756) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 139646433149000) (lf 16174686383) (lf 16174686383)) (node (lf 114362968260748) (lf 7453178237092054122508) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523792446) (lf 7674728331454972461094) (lf 8523792446) (lf 8523792446))) (node (node (lf 120407194820755) (lf 1008905279020531764) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 8855464092651374805076) (lf 12416639157) (lf 12416639157)) (node (lf 5704925252) (lf 828750302298767380) (lf 5704925252) (lf 5704925252)) (lf 3244337))) (node (node (node (lf 1597603) (lf 1008906381418037302) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1117019163639726134) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 5903624711100845686792) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 891813891356016662) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 981901273039798283) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 8855392024062220468288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035941177349128326) (lf 855785093397463048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114652847) (lf 7453277327278972731424) (lf 17114652847) (lf 17114652847))) (node (node (lf 46732801122323) (lf 94563771940908) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 1144039658134208584) (lf 12550840499) (lf 12550840499)) (node (lf 1695947) (lf 7453232280287582666764) (lf 1695947) (lf 1695947)) (node (lf 3350935) (lf 7674728333653995716650) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1026919677798563892) (lf 1302559) (lf 1302559)) (node (lf 34088820293658) (lf 1080983764853276758) (lf 34088820293658) (lf 34088820293658)) (node (lf 2040021) (lf 828753600833699860) (lf 2040021) (lf 2040021)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 105557948628999) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1026922976333332538) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 6272631660065350516762) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433739) (lf 128652189450326) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 1117018064799170624) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979607107) (lf 7674755336560062316552) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 8191264183819008819232) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 8486457131592242069548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170917) (lf 1026932871938097228) (lf 12148170917) (lf 12148170917)) (node (lf 101553901283135817486237712) (lf 891813890684928012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293455) (lf 7453376415266868084784) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1117021362528796724) (lf 12819095707) (lf 12819095707)) (node (lf 1581237) (lf 139654620758102) (lf 1581237) (lf 1581237)) (node (lf 122060489179290) (lf 891813891221798932) (lf 122060489179290) (lf 122060489179290)) (lf 3252619))) (node (node (node (lf 1122313) (lf 116553870278663) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 1144016568389910586) (lf 12416508041) (lf 12416508041)) (node (lf 55531042086981) (lf 828750301493461000) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 891813891624452122) (lf 16175128805) (lf 16175128805))) (node (node (lf 5435957257) (lf 136354475368544) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 116554004594760) (lf 12819226795) (lf 12819226795)) (node (lf 8634058124478159274122) (lf 8191020978444014092300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800663) (lf 7453367401470543560740) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319061) (lf 1117015864433705004) (lf 1319061) (lf 1319061)) (node (lf 105015777091751) (lf 1035944469373567060) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 5903633724897170210836) (lf 1728595) (lf 1728595)) (node (lf 3178789) (lf 999913478834339920) (lf 3178789) (lf 3178789))) (node (node (lf 15101075617) (lf 918834384642572342) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705567) (lf 1117019166458298464) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 8191291198819703324692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 94567328825388)))) (node (node (node (node (lf 1138821) (lf 1035926879402246196) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 1080963973643943990) (lf 29140078338083) (lf 29140078338083)) (node (lf 9371810785588751483038) (lf 6124949611188743929864) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321425) (lf 828753600967917590) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217674757) (lf 112159246434380) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 1053947873035092032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56629748359235) (lf 7674593206973476683784) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114734827) (lf 7674584212968361459744) (lf 17114734827) (lf 17114734827))) (node (node (lf 10134659219) (lf 7084387488397454164012) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1080983764853276744) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (node (lf 17114783935) (lf 8191291208715307974694) (lf 17114783935) (lf 17114783935))) (node (node (lf 981871590588432522) (lf 1080962874132201524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1515703) (lf 8855473099850629562452) (lf 1515703) (lf 1515703)) (node (lf 14295916741) (lf 7453205263087864905748) (lf 14295916741) (lf 14295916741)) (lf 3211583))) (node (node (node (lf 1409359877) (lf 864793392365174842) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 1144050657008795702) (lf 15369347237) (lf 15369347237)) (node (lf 12953526433) (lf 828743704423596040) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 7305766419586253045782) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 1008922874092453972) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1026926274868330560) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 936849886690279432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262452601006) (lf 909828290536620064) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 12147925139) (lf 1035922479140896812) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 1144040757645852744) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 7305676342096147333132) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 8191264189316566958122) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 8412697181293080428596) (lf 6375612447) (lf 6375612447)) (node (lf 12819325099) (lf 1080987063388209238) (lf 12819325099) (lf 12819325099)) (node (lf 52232909905947) (lf 7674593213570546450452) (lf 52232909905947) (lf 52232909905947)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 918839886428602432) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 136351924682810) (lf 12282290339) (lf 12282290339)) (node (lf 15235375299) (lf 5903651732698609958920) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1117021363334103104) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 5682263784414951669772) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 828755800930730020) (lf 811059) (lf 811059))) (node (node (lf 10805764245) (lf 1026915279752052780) (lf 10805764245) (lf 10805764245)) (node (lf 12148056213) (lf 1117015866581188684) (lf 12148056213) (lf 12148056213)) (node (lf 132505178595533) (lf 7231979437793722482700) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227927) (lf 891817192172601406) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 7822257256844736544822) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 1117015867520712794) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 7453340371076686266388) (lf 53332690034775) (lf 53332690034775)) (lf 9060286475))) (node (node (node (lf 1188989884648439812) (lf 5771952135) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879620745) (lf 8412724206189379584058) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289283) (lf 7453205256490795139080) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974503) (lf 7453340374375221149722) (lf 1974503) (lf 1974503))) (node (node (lf 9731940489) (lf 136354877718539) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 1035944469373550664) (lf 1564847) (lf 1564847)) (node (lf 42336231399437) (lf 828744804203675660) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7453250308979743342630) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319049) (lf 1117024660526858284) (lf 1319049) (lf 1319049)) (node (lf 105015642841255) (lf 8265123246295321624660) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839151171) (lf 828744804740546580) (lf 5839151171) (lf 5839151171)) (node (lf 3162407) (lf 7453376422963449479230) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1008906378532159542) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608588390430) (lf 1144050659827368032) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862863) (lf 7305604289999667413014) (lf 140202833862863) (lf 140202833862863)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 286725) (lf 98960878764039) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 1144014369366540342) (lf 6644129827) (lf 6644129827)) (node (lf 140200686117047) (lf 1117021365884239974) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008928926708908190) (lf 6493974572352735019030) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1138699) (lf 123154631229512) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 9371981919621785370682) (lf 12416589961) (lf 12416589961)) (node (lf 125907840311429) (lf 828752500516749320) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 7453376403172240179226) (lf 2040049) (lf 2040049))) (node (node (lf 11879456905) (lf 139654620758023) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 119852807929928) (lf 62126769446957) (lf 62126769446957)) (node (lf 43985633050636) (lf 8191029985643268849676) (lf 43985633050636) (lf 43985633050636)) (node (lf 17114783927) (lf 882806693175001126) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959676955) (lf 864790089333997620) (lf 3959676955) (lf 3959676955)) (node (lf 7010591510958326464662) (lf 9371927890719907987540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 828747003763834900) (lf 14295916739) (lf 14295916739)) (node (lf 3162411) (lf 7453376426261984362564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 136351522578484) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 1117012566569861174) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362584112) (lf 7231754255613330292744) (lf 4362584112) (lf 4362584112)) (node (lf 1859683) (lf 7453250300183650320406) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 1080976070084001868) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 8412634137495366893632) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630151012419) (lf 7674611221371986198536) (lf 56630151012419) (lf 56630151012419)) (node (lf 17114734767) (lf 7453232291282698944544) (lf 17114734767) (lf 17114734767))) (node (node (lf 12013723795) (lf 864785691287486508) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1053965465221333064) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 7674566187574735667212) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 909828291207708714) (lf 3187075) (lf 3187075))) (node (node (lf 2214813709) (lf 8265096207105371308084) (lf 2214813709) (lf 2214813709)) (node (lf 1581241) (lf 9371999948313946046548) (lf 1581241) (lf 1581241)) (node (lf 52232641372183) (lf 6493992585651732906004) (lf 52232641372183) (lf 52232641372183)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 1008908580441292858) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 8486367067296275890234) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033730115) (lf 8191020976244990836744) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 7674755344256643710998) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 1053958870366240852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 8855419045659984740416) (lf 26391299260428) (lf 26391299260428)) (node (lf 40136872591368) (lf 7674701293364533772296) (lf 40136872591368) (lf 40136872591368)) (node (lf 925744) (lf 7674701306558673305632) (lf 925744) (lf 925744))) (node (node (lf 14295670933) (lf 7822338316140471222316) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 1144046255204073544) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 7231916387398939181068) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 936849889374634032) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1117015864970575924) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 1080989262411497558) (lf 105015911276699) (lf 105015911276699)) (node (lf 423388398255423514) (lf 828759098391920660) (lf 423388398255423514) (lf 423388398255423514)) (lf 3342673))) (node (node (node (lf 188423) (lf 136352327270407) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 8412670162993851039802) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530236715075) (lf 7453178234893030866952) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007367) (lf 828755800259641370) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 981896874993221704) (lf 4228243499) (lf 4228243499)) (node (lf 120410416439491) (lf 6493920523659648335884) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603))) (node (node (lf 12416458903) (lf 8412697176895033917484) (lf 12416458903) (lf 12416458903)) (node (lf 34638307581975) (lf 1117019165116121164) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353681) (lf 7305793435686459179020) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244315) (lf 909834889216999492) (lf 3244315) (lf 3244315))) (node (node (lf 6510092321) (lf 864791188845625398) (lf 6510092321) (lf 6510092321)) (node (lf 35738356211759) (lf 1117021365078933594) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701903) (lf 7674728321559367811092) (lf 69825498701903) (lf 69825498701903)) (lf 837764098019508268)))) (node (node (node (node (lf 286731) (lf 918833289358835764) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8265096208204882935862) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866551) (lf 1144050660498456682) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530023070) (lf 7305631311597431685142) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 614411) (lf 131948912115723) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 918839882200711232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878448541828) (lf 6272640657369000624136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181451306) (lf 8191264180520473935898) (lf 7181451306) (lf 7181451306))) (node (node (lf 14027202705) (lf 1116991675177533484) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 128649974693960) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039993) (lf 999900283486847014) (lf 2039993) (lf 2039993))) (node (node (lf 50031738740763) (lf 954862082686779444) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 1117015867118059604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 981901281160872082) (lf 7453178241490100633620) (lf 981901281160872082) (lf 981901281160872082)) (lf 3309867))) (node (node (node (lf 1597579) (lf 100064618528822) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 8855464076158700388406) (lf 11611185315) (lf 11611185315)) (node (lf 12953575609) (lf 8190984947447971807240) (lf 12953575609) (lf 12953575609)) (node (lf 7181492323) (lf 7674638250666331865110) (lf 7181492323) (lf 7181492323))) (node (node (lf 918828891648401546) (lf 116557292945492) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6862972516324592599178) (lf 8412670166292385923136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 7453277314084833198088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114685647) (lf 7453250305681208459296) (lf 17114685647) (lf 17114685647))) (node (node (lf 7748434236364146507923) (lf 9371810775139363586092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1053967664244621384) (lf 3557187603) (lf 3557187603)) (node (lf 1712335) (lf 7674584201973245181964) (lf 1712335) (lf 1712335)) (node (lf 3293443) (lf 7453340383171314171946) (lf 3293443) (lf 3293443))) (node (node (lf 2147696652) (lf 9371900851529957670964) (lf 2147696652) (lf 2147696652)) (node (lf 1531963) (lf 1008926169741606998) (lf 1531963) (lf 1531963)) (node (lf 4353854987594686316566) (lf 7674584206371291693076) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 136351924568075) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 102260353335354) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624713411) (lf 6124994647185017716744) (lf 13624713411) (lf 13624713411)) (node (lf 6778798116) (lf 7231844337501482516506) (lf 6778798116) (lf 6778798116))) (node (node (lf 1433745) (lf 119855827861590) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 8486529200181396406336) (lf 11611234469) (lf 11611234469)) (node (lf 50032947060803) (lf 8191237149027105013768) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974449) (lf 7453376406470775062560) (lf 1974449) (lf 1974449))) (node (node (lf 10256632915856606773254) (lf 8043735273822407524396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 8634031101774372962380) (lf 3557179412) (lf 3557179412)) (node (lf 62127843385361) (lf 8191147079233580695564) (lf 62127843385361) (lf 62127843385361)) (node (lf 3211535) (lf 7453367408067613327408) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 9371972909123995729972) (lf 12819112095) (lf 12819112095)) (node (lf 1581243) (lf 136355146186838) (lf 1581243) (lf 1581243)) (node (lf 120410684874907) (lf 7674638249566820237332) (lf 120410684874907) (lf 120410684874907)) (lf 3318163))) (node (node (node (lf 1237127) (lf 112155286896647) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 1008908577555529786) (lf 1368229) (lf 1368229)) (node (lf 55530505183301) (lf 6125039683181291503624) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 7453277323980437848090) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 136354475016199) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1053954470104891464) (lf 12819243183) (lf 12819243183)) (node (lf 8634004080183119200394) (lf 7305577262904345001996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135255098540210) (lf 7231979450987862016036) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1515671) (lf 8412724198492798189612) (lf 1515671) (lf 1515671)) (node (lf 531458844581576742) (lf 981901273039814740) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 8855446076609906966672) (lf 7674737324360576057356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321))) (node (node (lf 15100813471) (lf 8412580088802280210486) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956063) (lf 8486529217773582450784) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 8191246162823429537812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 94562832187403)))) (node (node (node (node (lf 548899) (lf 98961818288139) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 9371900852629469298742) (lf 15235113123) (lf 15235113123)) (node (lf 7084410014100092207262) (lf 5682227753418909384712) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510329888) (lf 7453223278585886048278) (lf 6510329888) (lf 6510329888))) (node (node (lf 1663115) (lf 139647037456456) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 1008911876090298432) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 7231871349203642138632) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 7010501426313609642016) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 8486322023603420708908) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1026940568519524424) (lf 12953460909) (lf 12953460909)) (node (lf 112713499443340) (lf 6051252709085342334988) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826907979838) (lf 8191237165519779430438) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 120409073901723) (lf 1026919677798449204) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 1117018066141347924) (lf 136901614297269) (lf 136901614297269)) (node (lf 5704925204) (lf 7010483405318030360596) (lf 5704925204) (lf 5704925204)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 136351656099847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 9371981917422762115126) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389089) (lf 6051198663690790535176) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 909828289865531414) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 1117009268706017344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 126457193447558) (lf 882806691161735176) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144046262452797646) (lf 7674638256163890004000) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 3556941829) (lf 981879282807144492) (lf 3556941829) (lf 3556941829)) (node (lf 12148170915) (lf 1053968763756265544) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 7674593209172499939340) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 7453376411968333201450) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1080962874132316212) (lf 2214846491) (lf 2214846491)) (node (lf 34088820228122) (lf 136354072313942) (lf 34088820228122) (lf 34088820228122)) (node (lf 2040033) (lf 7231871355800711905300) (lf 2040033) (lf 2040033)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 105562176553024) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1035930175722291258) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 6493992588950267789338) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 16644104278) (lf 1695883) (lf 1695883)) (node (lf 11879686285) (lf 9371972915721065496640) (lf 11879686285) (lf 11879686285)) (node (lf 99739700883462732043010058) (lf 8191264170624869285896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8191291205416773091360) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 8855392013067104190508) (lf 12282159251) (lf 12282159251)) (node (lf 12148170901) (lf 136353132757068) (lf 12148170901) (lf 12148170901)) (node (lf 101553901350691461298487312) (lf 909828289194442764) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326223) (lf 7674737344151785357360) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1117024661063729204) (lf 14966579355) (lf 14966579355)) (node (lf 1581229) (lf 8412724223781565628506) (lf 1581229) (lf 1581229)) (node (lf 120410617757850) (lf 909828289731313684) (lf 120410617757850) (lf 120410617757850)) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 116557292929096) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515687) (lf 8412697184591615311930) (lf 1515687) (lf 1515687)) (node (lf 55531042021381) (lf 7010483398720960593928) (lf 55531042021381) (lf 55531042021381)) (node (lf 16711999717) (lf 909828290133966874) (lf 16711999717) (lf 16711999717))) (node (node (lf 3288604689) (lf 136354743484427) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 981901273039798344) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 5903633720499123699724) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 7674728330355460833316) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220745) (lf 1117018063456993324) (lf 1220745) (lf 1220745)) (node (lf 105015777091735) (lf 1080980466318360660) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 6051207677487115059220) (lf 5839167571) (lf 5839167571)) (node (lf 3195173) (lf 7305793463174249873470) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454609) (lf 954863182198407222) (lf 123708011454609) (lf 123708011454609)) (node (lf 96111964126363120197550110) (lf 1117021365481586784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 5903651740395191353366) (lf 123710025195727) (lf 123710025195727)) (lf 981879286095626284)))) (node (node (node (node (lf 1204357) (lf 1035926877187244043) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 136351656362038) (lf 55528357404707) (lf 55528357404707)) (node (lf 9371810785588483047582) (lf 6272523563778688778248) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321377) (lf 7231871356900223533078) (lf 15101321377) (lf 15101321377))) (node (node (lf 5167751181) (lf 112159514869836) (lf 5167751181) (lf 5167751181)) (node (lf 90068884478223274941366282) (lf 1080969471201968192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834058006599) (lf 8191102041038283653128) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175161551) (lf 6494001599448057430048) (lf 16175161551) (lf 16175161551))) (node (node (lf 10403094675) (lf 837764093523214380) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 136354072313928) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 7010483400919983849484) (lf 5436465223) (lf 5436465223)) (node (lf 140204310257855) (lf 828759099868315690) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981886983952621706) (lf 136351522029620) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622839) (lf 1117019165652992084) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 7674566191972782178324) (lf 117112149942421) (lf 117112149942421)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 102263910105146) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 864793387868880954) (lf 12148056197) (lf 12148056197)) (node (lf 12953460897) (lf 7231790284410349322248) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 7453340372176197894166) (lf 15504007363) (lf 15504007363))) (node (node (lf 385031) (lf 1026937272333533268) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 136352327450688) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 999900281473581064) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262184165550) (lf 936849888300892192) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 14295408787) (lf 1053936877918814252) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1080992560946430024) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 7453250294686092181516) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293449) (lf 855785096081817648) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 8855419039062914973748) (lf 2080595991) (lf 2080595991)) (node (lf 12819325083) (lf 136354475016278) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 6494019607249497178132) (lf 52232909840411) (lf 52232909840411)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 954868679756480523) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 1144016568389795898) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 6125012661583527231496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64878099054662) (lf 7305658335394219212826) (lf 64878099054662) (lf 64878099054662))) (node (node (lf 1433759) (lf 1080983766665396314) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1117024661869035584) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 5903624713299868942348) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 7453250307880231714852) (lf 679987) (lf 679987))) (node (node (lf 10134659209) (lf 1053936877918928940) (lf 10134659209) (lf 10134659209)) (node (lf 828761849185206420) (lf 8486529206778466173004) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353743) (lf 7305766414088694906892) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 837769592020877366) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 8855464095949909688410) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7674701299961603538964) (lf 69825498701915) (lf 69825498701915)) (lf 112159246352395))) (node (node (node (lf 1188989885118226438) (lf 9060401224) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450149) (lf 1117015865373229114) (lf 1450149) (lf 1450149)) (node (lf 125907840311491) (lf 7674566185375712411656) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 8191210137324945391642) (lf 2040039) (lf 2040039))) (node (node (lf 10805715085) (lf 136354878021734) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1053958868151468104) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 7231799293808627335180) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 828759099599880230) (lf 17114800375) (lf 17114800375))) (node (node (lf 1515681) (lf 1144050656337707052) (lf 1515681) (lf 1515681)) (node (lf 105015642841239) (lf 8412697198885266473044) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151123) (lf 7231799298206673846292) (lf 5839151123) (lf 5839151123)) (node (lf 3211559) (lf 7674737351848366751806) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 1026920777310076982) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405495) (lf 1117019166726733924) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862815) (lf 7453178242589612261398) (lf 140202833862815) (lf 140202833862815)) (lf 136350984929291))))))
set_option maxRecDepth 524288 in
private def p36103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba48788caf1e4238b46a583b104020464074803b05461e2c3c487d50fb21cac3c0874f0032096406390ff8886129c32e851b21fb3d5487dc073097543c61748069011643c487cc3b104020a8c3c587d50f02403a878ce27194a070417490f08e9304342b844998bd2031a231cf131e9a39f47978cc51c7e358403482e10116080407981bf023200ec15e829f20ae1e2c3c4878f0cba1f543ec87cf0e561cec3a787930e92006403d80c7061a0284231849921ef15047bc8f7d1f5e3e0a82ace611cde3454735806905d2022415e9054a1eb187c0e8860ca1e73294878c0f3203943be045806905d20d9c7168c591c4e340c07983b1040200ec151878b0faa1cec03b50ed821a15b23d0c7cf0f41428e17480690382428c80787810faa1e7a83dcf0b06ce38da3dec7a30f791e1600c907b0f0943ae08a814ea1d3024c0eb90d4a1cf073407250e582ae04ba7d2c0951f49438e17b86c0a1c317bc86fc6f50e2943760348254a1b703ec29080c68ea71d4c06350d9821e14ac07250d78af63e9a86ac10f21a714b40725033a0660282189c31301c9434618a80e4a19f02340aa50cd8f561cda39ac065011e1cd485850cb873a0e22856c071215941fe83f81eaa193001c03b425784ae031a863c2e5201d431608790c48f731f643dc50c5812a0bac07244f1812e13c285fc065018e1d343eb873700f6001c8095039818e40e40a847af818e1d343a887d70faa1cdc3d790bf0959430e1c1842089eb025c27a42ed80e20bb407250c18986154a85dc1c1011642ea85fc00900f542f61b3901ca17704641b38154a1731bf437050b78076028285ad0610f1542c628e8065089642c2859c0652163130425750af8f7e1552856c67109711d5e3ab80c6a157031c3a687d70e6e01ea854c06502a13ed63098fb4a14f41843e150a58e9a031a809d01304a9426e032909aa1470ec41fb50a1a0c21e52259c44d0965427e078909d80ca01fa84dc03f00ed426607882e12039425e032902ca12b109418750438c26156280ec065206e1f3c3c282530026001c80e503780ca1cfc3b0904284af40dc12b501f818e407c0f550238032031c8118728a1271f3c3c7509183b20e22812c0952049423e07185708f531f543d447b58f461ed2819d033018d42363a780c69f6b031c2ac8fb50e99422e8308746a11304640a7429d87620a72843c57b0bba170a842c2ef0839420e046829ca1030f94213507fa0761dba3a5c7c70f461d2a83ec09102020b5482c47318e621f1a83dc7cf0e5d1d563aa80c6a0f30cac1a74fdd8f0e3f7418550558402415480750778dea41d62f18716a0e70cc41f883b4a0e303fc803506f8a5e0392836c0fd0ef941ae195834ca0d30a7c06390230f11419e3eb8786a0cb02340639037201d418e3ea8780a0c31f5439d505d80d241720aac067018e40e40aa505f81c21082820c78920820c3282ec03d00ed1d163ec8744a017402c186505b8206416602b80a8a0af02340348201208e415614f90538efe41463ec8788a06f40dc3c0504f80d2411a819c74d0fae1d0a3bec091009e02a239ac7b50e63031c39a87568e4f1df43c287270e621cdc3d99032a09b1d440635033a06601ea825c7d50f5d41263be904784020952822c44b0b4e12c2821c077000a053a820c7d90f2540fe04b903d8a52039281ad035018d40ee3ea875ca0731d7481bc7d50ea140d63a98fd7029d1e663988798a067002425750078122401a818c7d70eb140be033803f01e240b603b9009818e402439b502b8fa61da280cd0190ef940a60df814ea04f1f5c3be47658fb21d92812c209056d1eae3eb87aaa0471f643a750218872107280fd0090ed5067e049819e8ebf1d7c3e98782a03b053c03b901b8eb240663eb8736a02302548084fcf812e3f3a80bc7310f094056315868ca0271e1406387310ea9404617a82b28347024c0d1500f8402094a0d1c12503454036185900b818e1e44804c7d70e99401e02a80a8a00b0334801c0cf0841400629e85108837024c0d144198836037c20c4fff81c21072108c21104261bba7fec54b0c290d2e098821b06953fee0c681ac9ff315dc2cb4ff78df2128c2d54ff583ba10747f9c0e30c193fc610680369fdf1bdc38b4fed8af6170a7f5c1e708513fa63778fe7806200cc3234fe585ea0aba7f1c2f305611e9624185108b0715e42c1847900321e943eb87248ae7139428845698ad203442b94fe18aee16527efc01f00661232167c209059e0aba7eec7d70f213f6e06680d10c0d1e6e3eb879a9fb301cc2594fd78fa61d7a7eac4b50ccf199c33786ee9fa7035c06e8036841b082c10686ee9fa301cc29884b29f9f14cc27a4fcd8a7603927e5c1230b1d3f262968fc783a2181a7e2c51d0aad1f263eb87c89f87032c06c81f89f830f4c5244fbf8c423ef629685709f77037c0fc4fb9887e042c1924fb78f563ed63eb87be9f671bfc38286889f630bc435f4fa9812e113c7d44faf8a561826039844d0969181630480e10c093eb629585709f570744310852d0c153ea6284852909d9091e29584b2846f091c11b80369f4f13442e04fa585ee0aca7d1c20f055d3e8637686e5073a098c1c64f9f89a217127cec12d03393e6e2c38589006d3e6618386ca9f2f0cc41ef83b29f2b083c17982669f2717747c8c57b0b813e3e2a3854b16b9) (ReplayFast.packedGroup 6 0x1c9a797c1b9205d0a76046829c9e3703d48604f138a42410a710c2e32129360e17490ba8fb3149482247d7837243aa3eac07321b11f4e0dc90a88fa306e484c47cf8a3e42ca3e6c089216d1f1e172905680fb019403e407980ca01e2129c06904a5028604480a0853f023414f41938116064a257c06b095d136604784d8895b01ac25644b180d612c20a8c06702a1054e0338152829f019c0a744d7811e135a3dbc5490a010a8e04682a28e571f5439547798faa1de23d3c7d721491c963eb87248f471f5c3db479d8f461f423c9c7a30f8d1dee3e7877a8f1b1f4c3e647718fa61dc2394c7d90e511dde3ec87a68e671f643bb40198e660062397c72f00311cb639680188e571cac00c47298e520062392c72500311e2603490c68f0f046403390288f0314ac856477d812a3f8a3b6c0951fc90b3e04a82ce848f01cc1234769821a3efa276c09709d902c604880b0815b024405644ef812e13ba279c09709e5099e0388266856f025415b42af812a0aba158c09505610ace04a82b28e9b02547d142b5812a0ad20adc06f02b502ae04880aa8153024405440af812202ba2f3c0931f390676049819c8337024c0cd41a18126068225bc073096d12e603984b888c711547e8416b80e23e5203dc2fd20dd01de03b807b02d63b1473e81a51bba05847af43699fba0a7a0b5c1671ebd031e37d86e080f701dc0b580c70bce0b8c1b4807b1cc234547358e5301120af4100846280f71d3403d8d3f034e3aba3aec63908bd1d3675381a71a690da61b4815d05c602343a68d8f1cc2319c68a8201057a0a7c39dc78b0faa1cec3ac474d811a057417183b10e9a0804151878b0faa059c3ae474f988606a4615474d9a6a06a46dd40c780ee031c2f3ce6f1e8a059c75a84b5834a05846e640c780ee031c73583691d5e06946e181611e4d12ce321803686d3059c79340c782d601dc259874d00f6319c72984b51b1e058473b407b84020234171806f076201ec15187890fb21d3c3b6879d02c60ec40e08069011a0b8c6218d9d01e610940f580c721460fec1b485e70e251d367308ea7034a36ec0b08f0a896b10940dd80f3040201a404682e30122417439b873b0fae1f543a687870ede1e54063829f03d6425415c82bb0a86396c82d8e8c80f70b8c046820107620a8c3c487d90e9e1e2c3ea87810e761cac0e08069022e069463e80f3007a031c823801900f6146c32e8443093a12d476744b3811a0b8c0b58077096608040b3815d0eba1f543c582a3076239da3aec73b1976375c3acc0f320b912ce03b81671e150d6e07f82a181220b64054416b82d60a347a2416b80ee0a841ad82e3011a08040b284b302d6345472982bd08c70a7c3c487d90f26118a0b5c16b0ea3355c0d38ebc8b7b16f40d381a519e116f669281a91b39118e1718462896712cc1468e768967080404682e307620a8c07e877d05720a3425944bb834a375a259c7890fb21e4c1718ebd08c703dc212830a85433bf473081651d4e109407b83b105c63c2c04682811db607fc15d8fdd054501de03b82a1051a3d7a150c2a11cde3c047908e2d01160ec4174820105461e2c3ea875d04b10a8610382a106b70a3479342a185c60a846ff836704020234034900f0f021f543c5829f0576396c1408e768543080404682e307620a8c3c587d50f0201a4171900f051a41ea12cc1c100d20d9c84442558c423f22103c28d1e1501de12c82071e263d3473e8f2f198a38fc03b8f5e80ff19642474077837e03cc100808b05c201a41508ec5034a377412a9057053e19743c587890faa1f6439d874f0f2601dc03f80c7061a010425090f684ab03cc10082e100d2024415c82bb1de2015c05480b101960344081835b1f0609543ea8751018e147c7be846306d701a41b584bb0e6e19743eb904888c700d401982490f4a052a1b5c077008212cc7bc425580d21cec3c0807f04aa130432e84b91ef90d8e86d85210c261d343eb876b0f7e07ac1838556854303cc100808b05c20a8414f878b0faa1cec82e81731bb90a8607f809105720aec82c8ef0840f09642318f011dfa326c7308e2105c602341d8806501e6070408c875920f60dac1b18769032616ec1508ea7084a081c78d85bd0f121f643b6879d03d60fec30887110c0916f604682e3054607fc24cc2831db5081e08c808d0b7a126415182070dc10a862dd80f300ca023417180ff05421e243ec874f0f1a031c78d851b0c3e3f1a3c6c0f300ca0b8c24c42a1811a024415182a103fe0ae482c8eda89331e2c3c487d50fb21d743a7849902a11da607980650762023417187670ed21f543e9873b0f1a360a3c7c06500ed1d660e080f300ca0ec417190890eb21f5c39b8065011a40dc3e7878f1b074324151446384b2024403482e908c641ec1b38dff1c5a3164713808b038203cc1d8820105461e2c3c487d50fb21cec3c0874f0f261e7412a80c70cba146c6c18e11084a42541fd830b0d861c4415c82bb1c2e1afc02b80cf0151360e079817320ba360a82ac6230ae1118e174846318ce39bc6ff80f3038a4072231c2e900d2022c87c81c105d23c848798e2684b3118c12c907b20aa398469a81a703523a9c0b98dbaa0ab0d9c8778dfe84b3118c82a84630116070412c8f011dfa326c7108d3505c60ec403282bd05421e2c3ea875d211109660e0808b00d2)) (q (ReplayFast.packedGroup 6 0x3c8617880769c4f03a47134f0181c615aa77ecf0b1dbf0a2403b4eb583ba0da2737c6bf0d7a39ae31e86989c5b1114256417b8d3e039203bc17b00ee3d1203dc1d900de01ea03bc17b00ee3c9a6a5cfe3092112d629d8d4a86d30bf47e6430f8a6e12e2103c6370d3101de0bd8e7700ee069c1b4407782f639dc0bd8d5706d2081c0bd8077096a0c3c65d42a180aa0a82187c4bb00aa3f440db80f71dd238b406780cd02063dcc187878f213a01042608f67205e3db2187c0f7011a0b84034830e9c5b12ec02a81b720823f747c64dc3889a14dc7ec44b582ee12d26a5c721216912d6859817b896a05ec6e18d4b1cde069c75a4dc39cde352c0d481731b9905ee25a820705c205ec07b8dc31cd6345410082bd053e1e2c830828d1c59370e6e18edf034e34fa771c32b07653b7e0d38fd1050634b276dc52b21d53abe10080690f1e1cdc81890270f4e1c943e9904f0a36110c25590a29cc3069c6154dc3834e0a34615417b840e0b8425a8dc31cd634547298201057a03b414f878b20c205ec716cc671c4f00ec3c74dc3896a0da469f8f951d5d329628a848c840f39841038efc896b0a346528f011cde3c84657817f1d6a370c7ac80f1036e022c71684b5011604647134e2d82060b941008069007201047a7850f015a0ae414f87c70f16414432e9061211a3ebc84e84a11ea9389e172820100d21e3c39b90270f4e1c9487f904e9b8703c40db8dc3096b12d47164dc38232022c6e1803f05063b8a6e1c2e5040201a43c78737204e1e9c392904f0a36147c2218dc29bcb05447eb872c9b87197487e4dad8a5615aa652c28d00ee36b477e8e6b194a0b8404580f31bca370c0b08e27037e04640b98eaf1dbe01a40fe909b007e3cbc39b87390e52146c81890270886054486e84a90cba43ec79b4de59cd63e1c6f28f3b020600f473580f301160b840348091039e10dc0b38e27037e3b6c3ac83610e6e1e9c28d82fd01ca107c03987211e6e149c79e4de59cd637947c3c1a51d5d37960798e6b01160b84034809101fe37940b38e27037e3e726f2d0430a3e01cc79b4dad9bca040c85b820105be0a3403b83dd218e03dc6d68c67212a363c02a81611bfe1f440dc83651f0e0ae4056850f1d0601043c7873720ce0ed41514dad9bca431c85b8fc91b5a01540db810320833f747c3c0f70206080403482df011a0a7c3e390410f16414432e86c320c242343c7909d0a360104250856d0a1e12e47c34de5851a37948608c669bcb42ec07f90d9216e3f240bc8de4861f1cdc39e873f0f4e42943b8879908460c3a6f2c1a5219206dc6f250efa14a1cda6f2c0e701a201a416f808d1bca1cdc81387a7209e147c32e84b91bd5379607380d1213a37942608deb21d711347ec50db806a123a86cc3691ca542ee85b828d2176319c84a81791b1d42ee8638fc902f236b27c6c1b701ee080403482df011a0a7c3e390bb0f16414432e9061211a427428d84a109723e32864c1a51be1431e1b4817f1ca543067e882831cb5425610082df0eb23f4439b8e5b20ce015c84a50bb85be023414f90410f164144830908d0a8242726d6c2831fa206946d650b7840e3982821c5212086077479e50af8f4e42ba821c51b208542d617e86bea16712ec1b450ad88420f3c20f4fc986d205e47e44cd78a36148428f8cd719a2077403990429fcb0bf420b4fc9851a1cee0d28c4286d3081c100808d00ee0f741b480f30e763f247f250a98f1e00ec6ab50a58402409c833909984a60a8c1b083af082d3f2639d836901e6081c10082df213205cc6ab82bd00763f2284cc73b06d2081c0bf9098a147197487d8d6ca133080416f8d571bae0af43ac90b5053d42567ee829e8e771cec1b48ebd1fa20a0c74d473b86d21cec103508986b63ba282ec20d0491415e83080788e770d6c7e88ee91fa203fc079820100d20b7c046817302ce1cec6d68e170572045c3ac803d037e02a439b87250f4e008c02c90270a363bd482784450cba43ec77c4de581e61d643c780411bc91cee079820105be34d414f873b1b590da61b480ed20ae349461580ed02f6355a82bc36920ae081c0be835b040201a464582bb0f8e417462181731975417616f8c8b05760a7c3c5903b0cba03ec66a80b5011a045c0248cbb0e56110c0b38c5902a212a4668905b8a5643ea82cc0e3082d3f9669282bd1fc90da61b49057a0ae31f2820c2df20820a7a82bc28d1d790da61b4904982fe32ea823c7bf0aa540de39082fd083d0da61b482bb051a40da822c7890ebe1e1a821c2fd01c90da603b8369040d40de1428ee886d30804046836907ba10a2753c659092136ee1d78423082d081e1038ea71b763c2a187c1eb0a860c3a819d061213936ee0d281791b7540be2d090298cb2403e22684909a6b07fc01f8fc88933023415d81ff06d1081e03b82071e160f7469a900f0931404e80d878ea01f03b415e81df011a07fc7f2c42906d13f8e22984510ddd3f7615c80a89fab070c3d34edb8f1e406c3c34207840e326c7e88edb06b7015c1ad4fd181e60b7c01f82bb03fe3f2614f878b1f7f41843c74fa3821a15aa7ced0090eb13e560d481731b853b7e1418ede871f040c0544387870e1b9c1c7436381f60d8a1b4c2df06d13de604490328b0701a4809425780d2095a2c0c5810b053d360398fd48e6b148c39a472780d6) (q (ReplayFast.packedGroup 6 0xccc1af4ee98906196a76fc4e50ba13b5617a841c9d9f18ec31c80369d8b16142e84ebd8ace1892757c6a701c93a6e0ef86249d1f0c1c1614e8d827606c2741c4610a2139f61e38e778256066a40fc3d5103d396e19583b89ca708241584e3f8a92140a70bc08b011238460f381ae9bff14b42b380e49bbb18ac3484d9d8af217123d9c0690f66412c80b8d8fa09a003c86e4d6d812203fc0724d6980b202aa6b0c4f109ea113c28c47a183a2043486943f785c610943aa87a107ed011e07684fd008e028269ac041097e34b62578d15a19a01e2665c04f0155322e17886d10a5e1aea62cc02503391f560e9812503351d7e36783248ea304ac19a819a8e7707141b3814e8b7b047c25dc1cb033512ce077804709fe0282224c19b033e04b42e843778f0a43721b6c64509650dae2dd8606850f14b430642598c8e1bba0b0c2ef0649057622c84570ddd02ce82882a280ef01dc05982891e4d02ce0ae80b5016e3bf403b816101e203d407480b31ca63a3468a828704b2363a143c091007a0a1c1778439039e1f548528e870e6e01f425f8e830da6143c3118568850f39f413d8dff02ce39da13dc367022a1e243af814e816705740b080e900ee02cc1448d56816702cc0ae816101e201dc13d825985ae41c2059c15d02c201dc05980f104b209ee1448ebc84b303d41448f73039e10e4073862303f1061e7f1848c816705740b080f501e23bf410080b3016e01a40c38ec51b3a3b4c1d88117007a0a8c3c5906120c61cac221807d209e127432e905b1d9d061e0ae816101ea02cc05b8efd00ee061c1448dd7022e00f47af820100d20ec4151878b20c2418c395807d209e110c24e865d20b63db20c3c2011f060ec4151878b2076096472381671ee5058603b828702ba3bf403b8161051630ac0758c7d089232ea0b0c36b051632ec02a813102c231640b98c7d01f2335413d8c8b040202dc073904506ca1cec05582b90a1e0a7c665878b009a1de40c3436b8516412462181a518f9061e05482b9069e08a20aec15d1dbe3c9a0b2c1fd21364064129415d9dfa01dc0b2815d030e0dac68a803b05ca08043c7873720ce0db21b5c1871cee040417782e5086a09ec72d909b06d61cdc0da90a486d70bbc172808d00d234d484d82b90e6e0c943d390a50b7a07747474187830e070c0db81b505de0b94100836b06ee349476a803b0f1e1cdc81390670f120a8c1b083af0e4210821bbc36b0512061c0da82ef05ca10e41bb44a58a3e3f647b6418786d612940c344a78a421e9a0c3c1870ea112961b5818705de0b9421c81cf06ef429439b90a8830f080417284a705460ebc1bb84a504f6080417284a7053e061c172808d007e0afc6818d2502323aba252c377086a0bbc17281cf214a105c13d873706c2426c8228e1686d70dac17284a50e6e0804833829f05720a2475e84bb19af0404803474f80de076407244a5a1360a2413f8ee886d70bbc1728439039e43bc84d8289211105760ae836b00ed0db614f82bf1cb609ec73b436b851239da0aec1651dfa01dc0ae810102160dac3a78d6086d73cdc17282010762129c15141879a5a069c74d415d82ca3bf4172820100ee05740e0836b1ac200ec0c3436b83823cdc172820106da41c46ee803d030f1e3c39b9067030e0a8a0aec0771dfa059425282e504020dac25382a3076235840d48ddd02ba1d3e0d38ec4894f0b9404680690f1641448309063211a1e3c84e904f0a36010401d84a10cba35a43048d6c86d701dc77e8165094a1d3c172836d06d63b140d290071bb90dae03782e50402023403490711bba045c01e878f0e6e409c3d38725209e146c22184a706d63df23a7c2e50402023403483b105461e2c828907d20c2418c846909b0f1e4274827851b0082128432e8ef50c123be2252c2e50402129471f83b105461e2c830909b0f1e385c01d874e894b0b9479e901d06ce3d7c08c84a504f63bc2252c2e5203a0d9c100808d00d200fc84d87372062409c3d3872502a2413c28d8443094a197487d8f7c8e9f41f4681436d85720b5469a8ef082cb3bf403b816506da0a1a2dec5210da23a321b6c36d020e040408585bc86db0a2c1b68c591976058462181a502ce31f21b6ccbb06da30ac22481a718f911260b9874e86db10d47088c7d012204640df82e504020234034873b034a41f415c8c4319160a7c02a878b20a202ac81d908d0f0e054466b836d06ca33542878ccb009a1cac2be84490dc138460df82ef039e38440e7809105de146c072801b1cc30b5c054437783b20bbc21a8377082d38461728201011a01a4826875520c6424c84c416580ee059408381010216319c2dece6118f9059603b8165050f319c1438e7682cb3bf403b8f2102ca02641728201034e16f463e8ec507620a8c3c5903b04b2057c708416581320b941008165198a1d3c1d882a30f1640ec12c815d18b105967a282e504020ec4151878b20c60594143907b0f113c8603b8f2105163cea7a2c2871ebd3c867908efd05ca080404680691e8a331461583b103820244151878b20a240ec84682590a36316403790e69e8b3bf4172820100ee3d146b083b105461e2c81d825902ca340a7a2c2e5040241b415c829f0f1640ec0b282871ebe096471b4f3d838206fc71f4f3b98560b5c39d4f37838206dc762473ba0da02a463e80550e75) (ReplayFast.packedGroup 6 0x2403c5101a036054a861c2e10b051c9e39390dca0af1ba437682189f13154c82b87c29e93147427c84d708f23bb63d487ba9d0b3f4c87d4e6b9d4a130475442f985f2430a72ac0d1019e35ae39086c09a83143469dc44f09d9237e08584390c3e07e246ac5cb083523462df8192918302340458ca7079231a245ec45d0ddd22de06580c9089e017401b48b38252056a44fc48900b6196a0fbc1f70ac6189244dc5350d26117427748919ac21452443c18d1c99220e23888818c56193236bc6d70b2d21ee38384070e45212e237864c908f073c7e445938db6164c328483989ca145a41ac6290c9920b604f8506901f177c2e047fd8c5e1a323f3c0590161124e04b80951cd5021e6498f07097e3c2203bc077010e21421dcc5db0c31021e03b83a70b6e1a1c3f3884b108e035c064883f0ae2152c04880951ab23ca415e82bf1e8e09fc775407780ee16dc043409b812e024428a408780ee20b41d380d701aa20040439109013623948789107118e1af204dc8010662063404d8e4d1201026e8848097012a081c34c863d0d11021e04b8091012a024c456809f010e0a5c480820701360ee4472409b91f222b406a80d3012200bc00e90f1220e23342498421121211d41f88d5c810f024404a8d3a80ef01dc1d3882d0662021c04d90f111ca200445680910126027c1dcc18d1a19026e87888e51002035c06480970122007404a802d0136240410388f90a2a15c41ea86d1104e09240c682251ca9026e400829721e223940c683b8810f01dc400882d06620e9c46687fd010e203c480890511ea035c0648571012a026c2a5889490671bec31786e0901f025c04a86990c4e18f437086fb11fd021e043809701221b3428a47fd812e024c2ba85790bae23923fdc33107e2439a043c077074e021a3fac2c11a75026e14b8f28810f22b446688f501ae0324017801d2226225203bc077010e0e9c3fa90f101351fd604387f48137035c069809311a2181c04d47f5874e0244017801d0fea22cc440809d113e027c236848d1aa501de04b80930bb6175404383a70ffa23443fd80970126025403b85bf0b6a0244686802f003a1fd446a809f040e227c248880f0a251ff646887f5012a024c14b818d1ccd1fde2a386c48fe318a437040878b6a021a149c44b2045021e1d380d701a60a4c3038093010e22f43f888b68137063473d4087a1e60e9c14987f701ae034c30385770ffa021c04e809a810f1774441808711be20c62a586c4810f203c04b8091005e007436186810922144c043480f81ae0324406c6cd0ae11ff60488d5b012a3cac15e82bf1e9209fc77647fb81aa00b433f82668fef035c069860701261fec3fb87f1831a177473d4293812e024c87885d50bae176c2ba809d05261fec3f887fd052b152430a4293813a035c0648097012200bc00e80950ad6123414988bd113621ec04f85451a8235ac14b846f11810a4e04e83d51ff2165409d880c813b025c048802f003a443c06b80c9012e024434090fc8137221c451846d0b29021e0438687114d021e06b80c90122021c017801d012a024c7ec856b091a026c3438890813711b42a28e851c863cd47c48d6b037e04640338293052a126c24f809d0136408a3fec6870ff92036407846d101920b61d38097012620e441a9111106643c441688312202176c2ea51018aee185c0ef85970262069488051138ad612342a2846d1ed144460c68835210e20c241cc5b71071231e04b8095040e0244017801d221d230646382071181361e6ca8d87034e33a2887c4910a2d4436194834e9a130894684510b899a133c8115109812e02442b08514a20f025c04985f90ba94416268868ca1e3025c04990f09caf18ac14b84d10d21395604880950126342472a82bd1cad43c62c285d68ccb19943774e4d852e0ee26cbc62b0c9d347e04880931a1f343c8788d970352347a687cd0f1c99440e2bc85c2a20302440498e4b1a1a06ac6c350ff86560ed287ec5710a2943e601d807921161f3287bc3df085143ce01580d302b536262bc85969a1f36240d58d0ea1e306940d38ceaa1df016405650e7852e0eca10bc215042e1bba86cc08d05be1d52864c06903fa1c92863c1191f0d430604785250f4d42ee17481c9209942de07680f7183142ce0fe8228a153040416680aca14b07541e4819aa1471a2c15850998de61c5284ac10b2113073c072507b821641c60e880e4a0b714e425c504f85d60b24824c209055d3f360e78fcca0873aec7a18f5d2083073c1778439082d40e63158650914b017c6a54871a07221c423888a4a07311d42368888a05f0c1c2134d159a2a12b280cc10d01fe33ca7e8c5bf09ad3f3617784169f7f3efc3a34fc9812a0bd40724faf81e61e3a7cec115023233727cac12b08353e3639487389f0f019c81c4f83857a08048414f7d80be00da7afc1ff057e420a7aac63f0e121bba7a7c2df03fe0aec14f453183a604940ad44558a62115247ec1d507920bd420b48e987921db2462c6290c9d218e08f819a903f022404581b111fa3d3c4748e1710c616d440f88c49e9f16dc47e456f8a761afa24ac1030add115622a90fa8917122c01184949e8b0164286844f09193cf6194834c903f04ec40f4f3b8dd6196a79bc5df0c2d171e2f585c69e4316142d14efd87ca0eda77cc4830b453bd6120835e9de3)))) (q (q (ReplayFast.packedGroup 6 0xba41708ca1196a32a416584310ebd22fe25e806d196e00a400d848d09ee1f7c0388c9311be321c0fe80f900de314c0dc851f1f0e128c2c1489991f636bc0368179197921c6438889908de22fa6e0c06d1b5e01cc7c588fa9b5f44dc47d8dc1097e130c23080731b5e18746e24daf80e636ba6e0d13711f601cc038806f00c6370430e861f1be603c40bc85b31ca221a41168f6f1c7239e4786808b0232237c775803f03fa426c39b90310e4a126c3e9422d8052006c248864901e201cc038802509823c2446f8ee7007e07f484d87390e6608b41a3814a9ca3447c7b44df380e605e46f7cebf09823aea6f4cec909823b2a6e0cdc102f205d47604dc180e637046e2c1791ee137062608dc10b6637126f3c2891ea537166e281791ed53716014801b091a143c0bc88691cf6069c6ad4dc182f23dd26d8cf690c3a3daa6d7c17919a5364e341857091f7394447d80731baa1c3c6c988f09b431c3c2dc4d9391f601cc0368c411b2637b407a91211bde01bc6c080711b72394406580290036187c6cd81b90b66237c2488dab0c9200fc0fe909b0e721cf43998771045a08ac0f583470572108c1ed80a919de069c15f8d8d078637026cfd1432241364e03988fb1bde187489b4d918a1e02aa6b8cd8d1b36069c67748fb91f613046c891111bea13046ec83a7051235c46e74d9191f612fc2608e51019601c403780290036364c30e8d851b7a379c30f8d9f01e206e42d988df092236bc324803f03fa426c39c873d0e661dc4116822b03d60d1c15c842301520f6c67981a7057e36441e18dc49b2737d46f486231b4203c48a184f70a1244fc6f98d930a46112c62c85bb0ba2135c2ce87bb11be418484d8db0a28700a400d91418b66123289fc50f034e33d289ed01b0fa544ee036807118720b8489cc2891875311e0bf8c3491f701b4623913700da187462291210b6600a400d84910b6e235c251867911f544de728913590ee23c2728c6111ca13e2e0bc8cb8991b0a0c6464ed1851232c2753c2e921793a2e33e85709ca3216c30a4ddf850636ba6b8c0711b7a0b84079806f1b0a03640bf8d9f03721f4485e8361206e377a689c2891b9d334e7b78cd1897e3da246fc02900363a9a434c0d9004a006c43183d10295216e43b807300da10f442d8cb9223e21a46ea85a10b7121a642d8073087a01b47b8806f1c6a01c478485450a9a152c06c8131022a21a439b87390e7e40c43a287990e763d746688d5519a6237c0c14cd380e601c478480cb00363d0c1708fdd0619334603680731972036401387cd035606a415c8ebb1cea23a446f8f25057a3d0a434c06d00e632e401e878e90b721dc2a2843d02f216e40bf853d01ba03640398869224237bc6cd859d0c0e0364039802503ce334467781a71b1a17340cd851510b5334606c80cb004a006c05580a90a1a175c454c3d3033521a643b843d18ae16e40bf84c301b2032c0398025003621a47688f8b0b3a06ac6b881a501563a2c28685d1033921a643b8545087a05e42dc817f0a7a037406c860710d222a242dc3cf10b521a62c285a30196006c668850d01520f4c4344cd180e614542e68c99993239440d48d22993306ac0d28d1298af10f4036807319a633440388c9900de315c29f854d01ba0364031817902fe310463d81150372183489b903506ce44d289bc07100e601b464c82e9226b1c846614cd180da01cc047808b19a23194481c5cd18b110f62a58877087a240a898c5a30b0a181a897c8770b7110f625e84c110ee037406c806d087a32dc66785b90c0e16140bc85a2a233112c26b4c6b837e431a62cc0d918b130961f083b290d30364012819b0bad10f6014801b087a1a0c248443da232130429f854d0a96168421e80d9019607e42ce85a110ee01c4037806d00c6009400d8c2505720f4c0cd8869225202ac16b82d30a1a175c6358c6f189631c462e8c73011a0b940df900a98d7037406c806d034a181c6354c2581b2032c0368025003602a461283d1225d3096065801b01520364038806f00da018c01283db10d244a41df83c3033a44c460e8c15183e30646128115011a0b9c0dc913386ce40d2898c07100de01b40318089008606ac6408c6f189631c463b85cd022a0b9c10081c5052631f2434c06d186a079c434443d81b2032c036802500360f3c21e83d7015244be0cd912da25230d460981a7186544a68948c1903523172894c1ab034a305a891c2250ca5446625e84c101b2032c0368025003632dc2d08c3d22320f3c1eb80a90336308c0d48c60a23301b40378fc303051f7e0368089011e1f7c611850d1975444e3f08f86910b0b843678ca890ef444c38788770b6a01cc03680290036221465c9119223d221603680290036130425e912290ff447c65c48778e1e22142da8877225221fa696c017000e34b2895c329106544a6037806d1ff2185c098912783be060a892c04100f211ec3bb8738a247446465b512180e6448426084c31bc54486039806d188212f461f511f8982130c7b24251a1361cdc12887a69a6b111469a511d8eee11e288dc6f30e25445e1f58feea22716d41d6911301ba036430380cb0052006c3438571222e44663428490a22f01b465e80731ede037406d8f69097e21dc33f868510e215cc35d51158df21fc2889cf7522230374065880ca21f1cf43d884c1095a) (ReplayFast.packedGroup 6 0xd640de806d00c630dc89d8c3b188603dc04787b320151fce065801b1fb91cc6398828900da30ec1acc3591a251cc607b82e10e62036403680250fe60f4c1ec8d130336304c6198089218d1cc603688bf07a2344c61b82c11825128621d807100da324c0bc8c38887701cc03884a108763c240bc8db88877128408c80d900e61cc4623862319a606f421d8dd51a260f441ec8863183639d40d38d549a27009400d85b3029510ee07880db01b201cc03781791b0238dc689843b0512372c3e890bd1bb60d8420b83d11a8110ee21d842f1b9623846ed4d4180e6032c00d80a919de01bc6c08e3701e20f6c85e81a71bb60efc6c64d1380e601bc6c08e3701e2036c06c83d707a60a246e587d1217a0d8420b8dda99a701cc6cd81791d75311e88887318e62130c25080731ede05e46f648e186ce1f42434c7370f1d1f6616080a08e6301cc11684a11eca05e46f144a1898212fc08c822d00e612843988cd32222169c7a94731823208b425f84a100e205e46db82891ca237222f7c2891ea112860378e3302f235fa1b1c6231d7108b6014801b094212342d08363045a046406e80cb00de01b42d9817f0ad617bc6188c351b8a31122f7c07100de13046c28dbd1ca2344a250c22d02f212822a7c07100da327407c8c6e8943153c23084c9045a04641b1854f0bde12842d381c70a4e01c414487310fb2143c2868dbd1b9e23846f847d980e2018c6798ce319ce1424678808f1be51cc629384f70942071c14485a700e2018c04480e90e62142414188691b66369c3ec909b04a24402434c0e90076022403880631be61e3c6d1873905821d1405047d980c637346d387d9219a426a398c7311b9d128627b806f1b0a143c3118cdb1aea06f425082891af51286037806d186203a401d80711af2018c25082831aed17be2a78363023201bc2f785a7222236122f7c54f02320d8c293822d00e201bc2f791111b0a36f40e3886919e614346f882891b9e238604780631be521a688884f71a261cc6074803b00e236f403184a11bbd17be03691111889153e08c83630a4e08b4037806d098230c42d385ef10d201b44708659186e44ec0378c31038e13dc031854f0e6203ec89c47318e62155a2a7c54f0f652386044808f1826143462147b380da01c461c81fd227601bc61881c700c61d5c3ce85f30b061c4436180dd01b6197435f45ef86c61304116806d22761c3c08c806f1862169c0e38071187213dc29388e10bde1b0c2a786890cba0a0c3d98c37096207f400885828bdf01b489d806f1862071c06e806302fe30d407c85570f7e1f2486087a70bde310c04485bb1a82304a470c22d06c601b4260811910d3184c6234363845a0464039886911c237b41b1861302fe366a1b1c07300da310471b870f00de36040e3852101ea01c46dc80630052006c1b18d93209a1d5c83090630f26367c24784f70aae1b0c344865d050643740fe8daa9b3f19646d0436380e601b46208e370a4201bc6c08029003605fc6cd8363091e367c32c87e31e5e36aa1b1c07300de36040368c411c6e071c07a85db00c613dc1b18cef0a1a37ac2e890c10b0a1cdc46f8da1a13636aa1b1c07300de36040368c411c6e071c29080f500c6022401d8f7906c63682760c1fd04a538de03880731b720b846d0c2891b95364e06e80730112023c6778d411bd523860bc822c91bb0a5c7cb48cf87d64262434c22d023221a40bc80730c4600a400d8d9b228201cc0378d81038e176c06c85090a1e15846f58cef011e14940d38d8d089201b40398c4101e201bc6c080711b72036c0658063075e0f3c1e983bf064a376c6e5836707ed21a608c85db045a01cc06e80cb0ad605e42848deb1b4216742e885b511c201cc2df8c591b1908b606e80cb00e600a400d822d1d821234248850f119e37546aa8d9300e6188c75d8869034e39d2467c22d0052006c760848d0a1201b408c85db00de237461e8c531976169c4348c610baa233a46ecec9045a00a400d8ec1091a142424881190bb601bc7c58f530946169c4348e371bf217542df867911b93e2e06e80cb1b253d4e2db88d69d9308b4014801b1d82123428784f700da046406e80cb00e201bc0318d7d1b6a33a40e3803b01d2237c6d484a11b8e1b4c2b8862303053b06116806d02320374065807300e201bc2d08c3d1baa35f46da8ec11b2a188c2b886d31ca2371a760c06f00da449a116c07300da08b42d08dc1987a37542608dd8845b01b408c807100de018c11685271b82376465e8e391e1a071c2d388df02ea3bac75f803f01e21e3c39b87ab2062054c3e9800d002a09442584dc1823208b403685db098230f40ba8c750c261894036806f1b82314a116c0731baa3dbc0ba806d00e632e41168eba919f16fc4674e518a4e018c0e385a70fc237ce07982e10f4e3e1c39b80050f1d37163098dc18b4e234a6d7c2010b05323e1608fbf0f9931964548c649907032c00d80aa89430b840fe82c10941306e065801b015112867bc80a109421d1c83190dc91f701c403682e105be323a45fc0db00da009c15c82af117e306c15d8c1e917f0af41608c829133175c3074119a26e23ec0368daf0232187444c41199b5e23ec0368119113305e465f411991f644dc6d78dc101b6032c038806f00da187c44c81790b66324c6298c7510d2318408c88bf05ca)) (q (ReplayFast.packedGroup 6 0x2054251881c883f00f406580710052006c75b8f511e0603c424888df0c923b9484d81fd0e7206ac3998d4d1fba08aa1ddc3a70b6605fc14180f3007a1e3c39b90272062045403883bb098212fc78a8ecb1dee0b8420f43bb822a03cc01e878f0e6e40c481384c100e601c4014801b092219541dd8e6b0356069469b88a91cc50eee07984c105c21cec312888507760d843e881651d3922162608ec71de6107e3e981fd094643721ddc0db01b200a4012841f082e17e438f83bb10d3163c377482f87a602a23efc06d22511f6e2858c26887f10bc61c443d85120d8e21d80eb00de01b41b18c53022a30c465e851f087a071c2d38c1b19521f6c62184f70fbe01b41b180eb00de314c08a8c31197a10ec28f84bd196e10f40e385a7183632a4434875b0e8a30dc0388c9301b6032c031882f11be321c0fe8729089632ec286843f184603bc0508f8705722214192482f80da01bc62980711926036406585b303f210e41c38cb506ce20ba621c06d06c603ac0378c53022a30c465e843b0a3e12f465b843d038e169c60d8ca9186e00a400d848d087e16cc7e147df86c601b421d8c31197a12f465b80890fbe308c27b8c82983701b40378c5300e2324c17080fb222510f661b836300da10ec618843d197921a661b836300da10ec6188cbd01d601bc629811511e210f665f861f087a44d23edc04904fe321a1b1c7db01e603a421d84c1097e0d8c7a38f41188a350a1b1c7db01e203a421d84bf01ba032c43486d30ada15c460d850f06c5306e3118d1c90d31f6c074843b0982032c00d8e611ab11dee3bd822a8fb703ac01e878f0e6e40c421d84c101d601bc4348c37186238e408a8c1b0fb6187c4788f748fb703ac21d84c101b200946218c830fb5310e06c80250a1a1f6e6ac81a91f861f6c73c4c1b81d610ec260806f1c7204540388f0d0e721cdc01e80630052006c7b9808f089643243f98eeb1e5219642478c1b0a2930c66238c3691e3071c2d3815090d31cdc818843b098212fc075806f1ed238cc08a88690c4636c475c85a70fa521a621d84bf098244447b447db879e066a21dc0eb00e6310c21d8c31007a311c7b780f510d2310c21d80eb00de01cc71a81151862311c7b780f511e2187c7b881c70a421f6c1ee81df0196006c818814f06c2316482187b307a639d405481a91aa9316603980711e1201b4031802705fe0b8462d48f18876310c03980eb186201bc71a8c471ede03d408a80711e1201b4031802711e23dc40e385210fb631647a182e10eb21cdc62dc7a7011a02240458f251aaa39d414782d111d13166621843b01d601bc0398e35022a30c46238f6f01ea23c47b881c70a421f6c06c80cb087207e262ac6850b711f6e03780731c6a01c47848063070e3d7417483670fb640d2478cc4300e630c46238f6f0bb621dc42d88f0988f188c8884c458196006c6c84c4382fe30c261fc307085930c60398c311d7630fc1448eb2988307147534c3f81d601cc0378c311c1e04540388ea508760364012875905c21cdc83390310e763b0c61f8d23193242940cd8ead075e3e0a61fc0eb087630c4039806f1c1e04540388ea50eb21cdc818873b0e7e1e6417080f30196006c05482b908520c2a614c611185130ce3ac82e1201130c6618843b01d601cc065807100de006c6198625186a069462084c3187e326472f8e81015602a428682d305b23a1c7348e59011e14746fe82e51e5d31060398d6f11523a2261fc0730052006c62c88a90b9a359c28a9140986730c461b8c3301d601cc61f81a51d1130fe6148c3b875a23c2619c43b01e201cc03888a9186606e461a8d33051235243e88361074e30e417090bd1abd30e606d80d9077e105a61bc0eb026201bc0368182986b06ac0754c3381d601cc03781ab1a0122a606c80cb004a006c45480a898630364039806f004a30c40dc81b7037637f42f98e3c986310ec07580d900e601c40378025035630c46998c991a02066c1df83c31abe09ec69e4c318196006c055850f0a16032c00d80a9034a03c401e80d900e601c40378063004a0b4c16c83d303363a1c72c8e691d02397c6fe8447213604543f987389853184c42d4c1b8196006c16880a88fe7023410087288f67036401285f3877e066a21dc06d00e632e40bf80eb00da01cc63d807300da06ac61480d9019601cc03680250036069463280a8845b1ba42d140eb81d6444421d822d00e601b42f98cb9196e12f465e45f3845a10ec2f9473180e601b463c8c7f097a31ea2f9c1790fe50d6625e8c9c82e730b425e8c26823332b425e8cb081d710ec116807300da03ac08c835918f605cc620435980da0d6461f817318f112861448c7286b301b41ac862302f230d21acc4bd00da1fcc0b98c7e823303ac21d822d00e601b465c8cb718ea12f43118cbc81d71284308843b045a0464039806d037a0d6461e8cb9196e149c25e8445197a17cc0758c2318360f6468940eb80da018c012808901d61d5c17482e5196a32840d390a518c117ce0368073197201bc62985a70a4e037406d87b50f3a12c42f9865d0e221eca1acc43b00e601b4398835918811cc608c843b0e62128245fc06f00da315425e8c5a8fe701b48908c448f671b3435f473180de01b4398835918611cc614185a70bb6077c3128527037a1844065801b0e620a24055850b0fe6) (q (ReplayFast.packedGroup 6 0x18c07b82e10e62107c81a85a706c20d9c66c8cc706e618440f581a5084630e4634437381ba036430388770b72167445485d682e70464039836302fe03ac065806d0052006c0b98373091a123c2d985ef087a02ac61645ef887617bc450889d0b4e216a2f7c5450a8e10fe46988eb094619d4473443d835631fa1b9c43d023214340b9807306c605fc21d806d0052006c1b98089185a306461487e30b6612443f084a30cf21f921b9c1190a1a13dc0b9807306c605fc21d80eb00da0dcc63f8c731832147c07d8379038e06fc640890318b90de6021806d00e231bc17080631ef20b0460f4373823214340b9807306c605fc075811508760364038806d004a30d46168c1d1842147c17087310b4e30bc89483598b9a06720b9c5090e7d0466039836301d610ec21e81190bde44440bf81730da610fc08a861d0b660de41b9806d0a160d6429381ab185d0d660368359035630821acc11500e201b40d58c1d06b230ba1b9c0cb003602ac1b94379837201c40368c97195a333c17080f70b4e149c7c3437381ba00a427784ed085e21c43ef86371872173c1bc83730ddd1b4e08a80cb00e201b400d8c6f18e60b84888861d1902071c29385a71f0e42dc28580aa887f045403680630fb6111460d80c5018602e4293841f182e309c369843f1901309e036843f19651b4e21286d2982f01b421f8cc88fb7045406e80cb00e201b40318c9718f232b466082e1037203dc212841f03d618440d587db0ad517be21d8073023205cc21e836302fe03ac08a807100da018c2f78c170a46112c60d8c9718f232b466082e1037203dc8994c1b822a01c403680630096306c6378c770e761d6c39481fd183f0a0c6364c1b80960454038806d00c6306c6558c910e761d6c39481fd0506321260dc1b90096045409880dd01b201c4036806301ee306c64a870f084a0b8c398841f0b4e07ac64f8611226216e260dc0f703720454036806305c2413481a872b06ce07f41418c88982f01c4036806318fa326c6578cc5037203dc1708425083e1b4e0f58611222117be1b1807301d6036c06c842f0bde1b4c457c0cb003620ba2f7c17f0bdd1cc60dc80f71f0d17be21787df073a30e21acc1c70b4e03dc1708f8682e7022c044808d01b201b40128173182e307c1e1819a82e7022c04780cb00da006c45480ab0a16319a08cc073087601b408c8089011605cc4548c69097a318a08cc43b00e60d64036843d02320b841b1817f0e6203dc0dc80eb022a018c20f83bb115e0d8c0bf80730e6201b421e843b023203dc0dc851f185217bc0f548af80da018c666844500961ca40fe8c8c87771d6c1dd908c8bdf01b4039843d087604641b1817f0e6210942f7817306b20b8407b81b901d603640658063004a006c45784bd198206940548c630572066c85283af19460804461d08321264362460c36111f922be0bf8731084a0d6417080f7037204540368063199a331c222804b115e42343f98ca700da00940d290a518d122be21180db01b201b446086d3873a105a2f7c07306c605fc61a8730883f1dbc3b5903b0f4e0eee24f815086b301c40368359192d01ce1b1817f087603ac25f80730776107c62285ef05123ac22f7c071188a3a8c08a87590e6e40c44788ecd087f1874888441f877601cc21d84bf01d600f41b1817f00e2107c7518d1905061cfc0748e9109ee0a246478e9e883f0d8c14483bb00e60d8c0bf843b01d610fc20f80e901e6346a20fc73f0a1213dc0bf811501ba032c20f87590e6e40c447885ef0da634a4361861d0ae11cfe06e80cb0052006c8a0856a8bdf1d6439c8745007a17bc050441f807a04540318d1b083e0a0c74a46d3807a04543ac82e10e6e1cfc3cc830d0bde3494141808f0896432468b45ef822a1d6439b90310e7600f40318025083e0af40d482831d2e3a4c8528e48887f0eec21d84bf01d600f41b1817f022a018c69080e9083e0a0c74c43bb80e610ec25f80eb06c6037406580630776230c2f78571087e1b4c62280eb11520694736443f81ba032c2b88063118612fc21f86d30356351a21fc0f1007a404c06e80cb0ad614242b880631186045406c88f10fae1cec43b83610b7206ac2ce88af0c0e175c369843f1a8922be3698d4e8bdf00f408a861d115e06ac2f788f10512353a457c0f1188a404c4788de6877701cc21d84bf01d600f408a8071222218742db83bb0bde23c46228f168bdf03c480943bb8c3a03ac21d8071035634e42d388d680e710ec075803d06c605fc1dd807301e222bc2f7878f098212fc0388f15022a037406c873720621e8c47887d319063c7424d849f09ee14343038f190b76135a2f7c0f1097e130401e806311860a0c3c785ef00c6230c260803d022a1cdc81887d31906126c28682891eb23b9404790c8918706e407881150eb20b8439b90612062409c3e984a3093e363a457c283022a06ac07884c101ba03640388d371a5e426c39b903111e21cec6b98d63110b1c84306441f8112107a039c4bf098200f408a807300e2018c6f48ea9110a349c04480e905063a7420fc1fd083e426c24d8f8c910b22141418e9c910b01c4754803d00c607f4641850d05123b4c75b808f08963e343ac441f83fa0224074909b0e6e40c481390c902a2127406090dc877716cc25f84c102fe0eec144841e903b22bc25188c2902b) (ReplayFast.packedGroup 6 0x42ea13dc1c504f51cd607a873486d302441b447d9808a1f62408c1c311a11fce01f90b28fcb0bbc84a45c78af6171a14ec2e705391f8e07c8f128fc303dc710424d8a3a093209cc1d702711f7e0eb835880e7040403942f983b20be23edc1dd206d1f3607487cc8777075c1dd474d85e61d323ebcf391e6a12fc65347bd80ae09223bec4f109de161422785a28eeb022c0468e5a8eb3033c06882b1006a13ba39fc53b05ee0392393c2250c9d1b4e11282c48d730cec1c446b78dea1c4a33ac0ff0151182e079854e8be71bb41c645efa03601e22d4c103015d169629a82f70d2e1aea2a7cd2d0e4d128629d81dd0e42182a21fc05b029510f637c86f5181510ee4cb813b15f5107e5cf847516cd0eee09688d486d301b407e836886f307f4174825286ef03f466543738b0a174a1b2c1d710c50d8e3208036849b111c27c84d6840b19ac25b4173841e1df209cc5330b9a182a08cc03d1f5d03ae35b80e30d7101ce166806380b202a2014c3290dc100661b1802902fe01bc0368019087603ac0318c4b00da006403780eb186a01cc60a406382fe01bc01e84c122220a0c70c8e1301e2426c39b8139204e01bc0388e2303fa0b8486e849d035634144548e010116045c864402980320d8c21d80eb0052046430e862301b60364038806f00c6030405a8173036e06ec0de8e031c82389414183bf085e105c70d836102c905ce03780d9004a38540e181c91bee17cc7054063897e00f430e862300de01c403181731c1a381470a8c450512149c67b8e07011203a4170902c82e712fc30e807100de018c07881ab02e608147228e1f19fe149c14488a91c5637ec170875901164022102c06f00e2018c622850919f2341c68182890a4e023c6198cfa82e7032c037801b0156450c67f41198052188c037806d003203ac6258173023230520b9c06f00da01ce4548072823301bc03680190052188c61a8c4a805300640b983630876046401480ea80e70694624402980de01b4014801b02fe16cc625849111be1924626807305123142039c06d00de01c462781fd00920b84126902700e60812126c06d00de01c462781fd0092032c00d8775035608ac7ee8c14840b018c81390dd0cba128c40e87e10e4a0e8c09a881482e710ec00c811900de0d8c07580db00e200a400d8027007a1304711817f1c2603c42d98491091a237c32484f71c3207f484d87370e721e8c39981ab0456341415c82891e8a38bc72382bb0a46112c26c90a31c5104e61448e2e823301bc45f84bf0982390a06ec5790b2901ce24e90dc803303ac21d836302fe01cc0b9811906e6006407780990a3e14f40368289027216cc21e8c3518e603740e38378827300a400d8ca481bb03ac21d836300e604640b983730b66315c21f4019887603ac1b18073023205cc1b9851f0a7a05fc038806d0032153c6378c9b183a30a404780dd0512324206ec06d00e205fc63781b9022a009406e8f8705c623ec64a81a5214a317a06ec06d00e205fc63780db01b2169c64f80dd05c6325439088af085e107206ec1b9022a01c40368063083e40d40f58361084610940d28c951872317a00cc0eb08760d8c039811902e60dcc0bf811500da018c1dd85b3003231f406e808f0896237c14484a318da31cc02481fd05c20dda00cc1190052006c1dd85b3091a03ac21d836300e605cc1b9853d0a2a16dc308806d11ae128c2d485a5003204e4102808f011622a4633420581f206e428f811500c640d41b290c3040a1b8209cc0eb08760d8c039811902e60dcc07c81b90a3e04540318139011e107c81a81eb06ce109a09cc06d051232ba00cc43b01d604541b18073023205cc1b983bb0b6e00a400d85b3091a235c24d8063017a0b8425087630fae093400c8139026e0e8c40844a1887603e427b86110a3e1e4c363855681bb00a400d848d09ee147c08a80dd01b601b40318c7d011e112c46f828918da31cc02481fd01f60b8400c8f870f6a1ef40e381c5096213646408c770cba1a2c6b543bb887603ac1b18073023205cc1b9851f02fe045403683bb18fa023c21f885b0a9a071c2d38f8705c2128221fcc3b06c510f6014801b09ee15142a3843f091d0eee075843b06c601cc08c817306e630a446985a7087603ac1b18073023205cc1b98c2922690dce0bf806d0052006c1b98491091e16cc27b843d0bde1b4c66a8c7f077603dc76843bb822a01b476881b90896148c04780dd01b201b403182e10e620eec2d387b90cea3362369c17f06e600a400d84910b6610f42f7848f09ee045406e80d900da018c6228c2b1832023c291844b051206e461080f705c21cc41dd85a70f7230bc33ac36b09ad17be038806d193a311460e443d80e201b4369809901ba0364065806d035631fc63e85710a46112c21e828918e642dc2f781c7038a32044428c76887b0b843688c7286e705fc0368373087a0dcc0bf873f09060a24038806d0cea1b4e0d58c6e8ceb026403681ab18e631f485b82e10a46112c2f781c71902187489745ef80c606ac0218099011204540368025206a0eec1b387f318ee31c4852912886e705fc08a80dd01b201c4036806306e6311439f8c2b1832307427b808f0a46112c0dc8289184203dc17087310776169c3dc8c2f09ae18741b5437382fe01b463f8c2d1da206e40368cd50a46023c0388c9d022a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c66588f51097e3d5a6f7cdef18e933ee6808cfb170939863848e690ddd396672c8e6093b70f944ed4e9794fe178c5394e95807a01e2749c88503053a461c681290ddd3a2606780cd08393a1e4c2829713a93a0634c86a1055d39b619b8339006d39a619e8e689cd7033c06886c09cd30cfc01b4e638a5a15aa6f9c0691be5398652483f113e530a61c68e6107112df66148b7c9cc30bd40ec841c9cbf1bb41c449df87ca0fac4ef4b7d96e217ac5be49e994820fc44f44e5987d60f944f24e518942076c1c34e498242048c3774e4787ca4262722c5470d9535862c584ee89b714546b084db1f9d1fb600c87ec9c8704c41a94e418de62f3271ec979044a274271bc25d071938ce27c889c9c5f113425b4e2188ea3882715c62b217138a64be822513ad389637a86f7143d388e068860e9c4311c45794e1f88ea11c45734d078af2341a680c5791a0118fe2b1855b01c90d8e31f83629a83350401b4e1b88fa168a70cc2251bfb0d4c1a681310dba37f42d14e15846208fc01b4e138a3a408a707cd970d8e0aec6f848c385be230a706c47508e22bc2705c8d31bda181a703c329217138162ed87169c0717742d54e018a92186a6fec4610ca12ed62ef85e3176937ee1128df7869a1b743274df18c561a3a6f6c53b11a537ae30084dd0ba937a629986069bcf14d445e84f49bc708941a64ddf82ba43ea6edc47501b9373e070856a9b9b14ec3034dcb899640026b9c5491ae537262a48545160137162ed83dd11a536f626887fc9b731bcc5864db78bb6234a6d9c0d10c1936c626585029b5714cc2774da388da3f826d0c53d0bb618526cfc5db0e45364e01080350919364604880970192035c87e4d8f8aca14526c6c63b0466196a6c2c53509e13606317868e98bf134462f434386820d0c01b4d7f8c76086262dcc5b0a2d35ee28b8d79820615c26bbc44f09dd35d62f186149ae715144a04d6b8bc61ada624c5750dbe312264dc7091935359e2f586b69ac70aec3634d4f8bd61c4a624cc490b45317e2bd8c5e9a9b1a3436a87149a930c1c6254d278a92027c2814d19860e1b1a665c5490d95312e0f3842c89e7113c2794b5b8de6332a48bc9170b66349c5ad86870996312a5adc9170b661a1c1e783d3122e349c2c285d3030a35242658b5b16d22b74691897a96b72d6c68c89729a93349c3418d4907a627542308c01224625ea6a4c9170b0a174c6a485850b46146404c8131030a06c26a4cd27079e14f45fb88a115b90c5618a828e9a4f1a1c6934d47a21a24626a2ca27191a25b26a0c7090c8319043774d398bd6177c5df4d37a0da1462693c3cf1a4d34ce2a285009a5f0d4468b86509a5b11842d14d29877e1c8a693c6831a0a245c26585b315aa2fcc0f38bc90c2e178c60286a31a4b1ff45ff4d23813e384268dc25f0c82086268cc09f0a0a06c468bc4610262168a689c58500be016c2d14d078af62532682c4cb2029340e19d83cc9a0315ec5bc4cff8af233ee2bb8bb699f311d42388aee99ef11d42ca4cd988e2165266ac05f092131fe1318c7e99a711d42cc4ccf813e06ca666c22511bd332e2f187128823065c20885d3198b1b943914cb3827644345184caf9106267a48bc683122d30863178c20995b10b465682c6922f1a1c48b4cad83560d4a655c53d0c35245e1e98917135a2e944ac8c8f172d245e3418916994b1c241c64ca184360d4a640c3dd0e2d245e640891702761a1c7fc8bce990f06141e6491787a6320409d84cb194232ac643813b194a44343fe867b122d32ae650813b0996443451887fd0cf628b2651c5610c49328609d84cb19420f3c6518c870d0e24b2651c33b19461a1c6524ca788e21662652c8831285328665083cf0d0e2b52650c33b09963284651c13b06a60d3c36e869105220afc15d8e8d084e06141ee83cc99431a1c4bb4c819902327264fc2ff084d327634389d486470c8c8684c818996405426587fd1902272264dc2632195325e0f38e11057a10aa64ad10d1415324602b80b0991f08946cb4c8d844a3cf245ec45b117932260c285d2990f08941a94c8588ea2202641c09f0a09320633d89cc98ff1c2435c4c7d813e0b12415c019105531ee22e864698f316340cc85d298ef14a42774c73881e31c6383872298df079c636c5450c3531a623a8fe098cf079c632c5e30c2d318e294857098bf17ac2e04c2f83ce30ba62ec6f50bd61c5a62dc4f50a52146262cc399070d225e00c889698af006444948578032215a628c18d1cb5313e0ea841c989b0cac88a4c4b97ce2fdc7c98bce989304c41a74c4786520d42622c1df0851310e37b83eb0e2930ee22e84f4987304ec83c4c3783ea1892619c53505ee30ca61ac707071130ce15b803509e930c60e98125033930be2ee8616985b18a40144c2b8e1e31d2063c329018d30a62ef85e316dd309e0f386169843128c32f4c1f8df21b8260ec3e520ed306e09d8ff8983311c47f04c17829a16b260ac13b0b2d240e09d910c91f7121c122865a91d704ec5d448e78396039246fc13b06a5235e11e865a9013006440448d583ce0bce2a5861a841f083c17982b691a71bfc39148d1823e052a45fc1e715bd22be0e581f891530bdc35e48a183ce186a44ec0f51f1101fe02f807e910b076c0ad487181ea443a04ed0f10139216e2238f48903b11bc41a481580d2) (ReplayFast.packedGroup 6 0x46b62d391ac9f6b14847da489983ba1c8434b8898a38b33a41358ce0a38701b408380e4a38306ec17187a688d3169423486cd022146fe04682e72099059e0b38ce8a18b0b841728ce7218a33928dec52f0e42187430651bba03246e628f851d19de46de2318cf09efb3f8c7be51b582da336a8d9d1a919ce03ec01f80790e6e1eac29d853519ea33c485e85a702d2336a8d8c2bb19c946be0829019182646a401f91aaa35b056c66d42818a4e0a0467a40138026094a8d5c0f500f146a6260817d1825469e15d830c88b714cc22d513f82b20e2a861c37519d142ee2318cee9b5f02346d74e5999ca23f466e45558a1244fa219c2bb0f8d0a06291851f19e233cc04b90c28183304c1408ce8816713dc0598ceb0382071466e90bb19b502ce29980b5018206d439084b51d3a10cc20e86c30d161a5c1d7855519ca02cc3e04a37946e33a26c3c26b19d12a1e6718a8384ee33a2522c16f19d128de51b816719bd28de0db853119b927c61468ce88ccb19a433249e3815214624f0cadb1b0d24be4f88a8707be28da48eca3315ae0f7c541491b923627bc1f88a4492370fac1f289e0922727c41f583e513c524464888913123a0fc449749119222246c1ef8924947b396451e510f956e04ec4c54d959a1e443c56d8d94a21f109456d8dc6883f107c5ff50f981d243e2744c05d029536e627c910e9a7f113c2484ac1802a12b24edc3eb13b529d650b8a6d07be2ae2510ca7514420f7c5604d0b8dea36e2432c43b1ff121861df8e8890bb16dc302483d804200d424847e98fd22194430885d107a212614b809701220254049809f1a7e342c268818d109146962418f14a347177430a4eb181ae034c04b80931d61369e15f82bd1b4d35c610d82da8527148c1494c99993235c203bc0d501a601dc20b51a1812a024c2078d02a33f025c04a8698a33b16842484ed181ae3b428cdc03500660d12116c483045a3ba2320c7050c814666019858b232f175c89a85d0a32b341428a5193812a025c10351918c7608d4774432f865e04cc1a7518f859a41b28c6c5352169422e84587cca317176c76f5189936e152c4c851878b9a3f1a101c1fd04060d32866d0cd2179461628581030a5215b28c1c2e121b9460609d8af8a2ff143c6b4517d84ce0a3a438c0f510e145ee27d889ca2f304ec5c751778dee0fc438a517587be109a22dc45b0b9213d28b9ce49006d45c62078c7e86cb175c1b285d0a1b7008486d516f81e6426a8b6c05501613ce629d8f38865b0cb41a7515980ca03cc16f8752a143428484d5157a1a6101c22081f11d5d3bb622384d91dda11ea56dcadb22ae4562234c6cf0b4908ae160801700121dfc3a287330fb208ac31684690c9945ae08f81230ba5397e2b0851095b706ac8ac4a478dca397a4f8cadb148e0fc44f8516981d201e28b3c0eb0d76459629d8722a2c70bdc15b51618a5612e28afcf350e4545762e984ec9c9f0e642204d219c9e06a40d28d209c9f34440d58e4ea2b7362c0d38d98a2b334740d28d0ca2af06a4725515591f220041128826a2a700fc03c47978ee21e5a8a8c02f091d453e10b82aea29b14cc2e68d3aa29707541e48448a29314cc69d51478b7606728a2c6592215450e10b876ca1434284185501f85c6407a8a0c0cd01c215b289fc5291aed44ee4a1809f15e544e60cd9133803e44ca89bc331076944d60eb819a86f70e0c1bd8440a26700cc2475131806a00cc1a28fe2a0ff06e483f814ea25f023416f82bb201944a600b8582a24f113c6d551218d8a093480a5115a0761cac2be8150a22713942eb51118bf2174a887c51d0aa9442e02f8248a2031ba42e985d708ba36aa87ec53309d943662b884df0a2d434e0f684050881434607d85212019431e02f8ea2892b142c24a460b85c2182a81ec1cb0126043481e472d888e01343965021839e4082855c0652155430e084806d03ba434a85ec523089612b285dc1250fbd22a634b88a8a173040c294850b0156008c27650b78a9218626cfc3dd1b3d42ce0988f20a1470e741c35095822a15fc2d650438d2e13ba81bc225118940d60c69086a02715dc2d5500982760d3a800c13b0b353f763758fc38dc60e327dfc32b0dc13ebe2d380048f0b07f43c2837898671a5c619436983ba0da23ecc0ed0fb1094603482509f1b023c8854f8b80ce40d21fbc1bb07ed1d7e178875e894b14742524d1583720542438c4c3008201e23c1c7830e7a1e3c00390dc800b21c42608fd70fa600540028d149f130bf44694f838af63d660c685c29eaf16dc51c448d80ba12327a9c5ff0c493d46086906e9e9319fc35d4f41860e10aa757c6a51d5d3ce6178907a9e6b102c20480e49e3f17e43124f198bbe3fba78bc0cf01a21af278ac091012e145a789c093012e175a781c15707193bde37286e7025d3bce1f289829dcb1bac371838a9dbb18ec1198ed384ba0862768c0d30c193b362bc85989d97077420e4a3d947a2b82764c2971cb53b1e1998f549d6f128c5ea4eb38902161c2d147f59e3e1fd476e4ea3812e3a8a488c3eb07ca2442175c2eb05653ac630685d49d5b0bac1574dcf819a373a752c20905693a8e227803682a304540a84e879d0e243a74fc45b09d9390669c8bb70bc62f72711c0cd1c4510f621e8e409d3b0bf43604c6b8b4e31aa51eca8d07be28f274cc3e50851)) (q (ReplayFast.packedGroup 6 0x291476a8cef19b61c840c9851f050240646098cdf0fa20d848564193885e33ac390802b063a339c3b38025036a478415180e5148a336c0df808b00ce02f4089908d0eca17d41b08421075e064c2dd8e228beb022c5418ce3148a336c0df831d19ce47840aa865d017a095a217c31d19ce2a0c6718a4519b60d9c7ce431d9506338c5228cdb037e022c76a8cef017a044c012802b036a0bc41fe82a301ca043c679851f19d231ac7c58cf506c20d9c8e38cea8547291466d81bf01163b546778067017a146c29a853b0a5e1d5c6788cf519e61ed41514155948a336c0df808b1daa33bc03380bd19ce47847da87570f6a055429a853b0a5e33c467a8cf30547112c2d382c90959055667391e1148a336c0df80bd0116019c7da87570f3a42348288a8319c60554674836719d60d843b381b520de33d418e8ce5215a2a0c67182011daa33bc5228cdb0b4e06fc05e8033036a1c442fa85bb0b7e33c427a868b05460ebc2178416863b3b546778a4519b606d4673876702aa0d845418ce306ce33ac674906f19ea169c015802501ca47840df80bd0116019c7da87570f3a42343b2811300660c7438885f50b7616fc678869709e90c760da8e6b08421a5c1d7831ca0df10bc3ed4fb5948a336c5418ce302aa0d9c675836119ce1d9c76a8cef036a149c67a87212159055667387671506338c76a8cef148a336c012802b036a3e7467581550a36147c14080e52032304c3e88cde82ab339c7ce8ceb23c2291466d81bf01163b5467780bd0226009401581b502aa169c67a853b1d6a1c848de90f513e204427cec76723c22a0c6718f9d1daa33bc5228cdb004a00ac0da851b0a3e039467981092032304c4708cde8ecf47845418ce3148a336c0df8ed519de02f40898033036a038c17e82f719d633941b383b10ece3e740c985270a4616ec67a8cf109ea1ac43074faf8e42388a7ceca4519b6022c0df8113017a3e2a76ac0330409001e03c800704a51d9e3b3906304023a461b3825282cf33740db81668ec31a4c3a9c5d309e917be38d86ee87fb009401581b501ce360c072852f19e509c689484b0817b0b7401880bd04e219b41334271817a09c467382e321850c764088cf0859313048ee417387a605cc1e640bd99c60ba41728ceb19ca0ef467182e119ce06d401582dd017a470c60982e919d600943f28cdf01ca17bc67982e519ca031405b803300620adc3b6831d082e3b5419f872107fa1aa467a8129096e336c7d78cee817b009467185ef19e60b9467282e119ce0ba467580b705ba044c01881b50a7633d405e82c90842408420e82b706c20cfc66f8423086a1a543098e91070a41fc66d42c985ca339417483bd19d502f629a8cf10a7233bc225853b19ea0b9467282e119ce0ba467580bf017a0b7408980310d5e0ac415b82c9075e0f246708cdd03fa20443b3872b007e47722f7c1b50a5e43121fec71d0d2a1bba1bac1c7037a336c0b3c16719bd0bb60de8fb484d71c4466f81b906c2039c0648ce7036a01d40888ce906ea33ac176842507fa1e7c830826b23b1153e178906e836b47740da876119e6153c67780e10986475a0dac76119e606d428e8cf10a9e42ea0dad1dd0ec233cc6c18a8319c606d40458003001a33740e981d519b633ac2f7873a836b3e7466f876119e6360c3a98a8319c606d48f390bf19ea0ba41708613213a1cf43b8842703d546d63c985529f3b1d846798d830ea62a0c67181b513e2072c0e78c1319ba33ac04582e9217d360e07a91dc8ea719742a78cef01c212e22a7ca8319c6360c66d81d919d60ba43b08cf3039a337c07c8f9d1826130428f854f0ec233cc6c18cdb039a337c07c851f03a6337404581b51506338c03481d919d60ba43d387bf03b633d43098f9d182613042a984f71f6a1b0c3a9878d01c2037c32e86bf0e2217c42dd85bf19e242ac69d804119d93e766c191b49be712f47164d838ec233cc28f8a8319c606d46c18cdf01f237cc2d38cf503ba075c6758cdd1f3a0ba41b3808b1f1537ce3b08cf31b06337c28f80f9000a47726c1c76119e6147c5418ce313e2072c0e881cf1826337467a8ceb01ea169c6c147878a4e37cc6774761a3ba2a0c6718069036a1d8467581cf03aa077466f8cdd19ea03c4045878719de37cc67482891db6339c67682e1008240b26f9c525236d1e1e3b08ceb03aa337404581cf19be03c40ee8cf503b2336c7ce8a8319c606d429385a711e237cc7eb8ce70e7a426c8f74761a39a1d8466d81cd19be03c40da80e1019a10943c381eb0c2220323c3c76119b6073466f80f103a6337404581db19ea2a0c67182e900d206d43b587710f4e1e0c293865d23c633ba3b0ca8319c60d9c17487610f0e337c07888e102ca47b28f7c27f19c11d863b090171506338c1b381b51d4e0de407991ed99c209fc67351eb8da215c28f4c217056d479e5418ce3036a076c0ee8cdb23cb3a9c67551e38a4a115467851e181e647728efd0eb19dd1e1e0e681cb19b61e1c66e50c3a18633aa8eec9f11825476e13b8ce284eb09d460951d9a1363382138c27119d1475e8758ceca3ab03d485551d383b2056a8e2c03f23890bb61718ce7021e14bc17651d18a3a111c26c51cf84e6339a13ac27519d1473667391cb851233a28e4c2fd040a14e401780e4a38f10d43ed4dbb85be0aec8508dbb2105) (q (ReplayFast.packedGroup 6 0x337c0dc901d19d20d8421a800f011a022c72c400f948a336c003810b19be06e40878cf301ce03444f88c1300ca1e9c81687370082427467684c123bd00365228cdb000e039c4f88c1319d6071401591cf000e039c4f88c13148a336c67581c5005627c460991c5148a336c67581c513e2304c032800701ce40b46758a4519b6000c007800d19c2095c39b90271d22361c6714257800e039c4f8878f182500360478cf1148a336c6758007001a337c5418ce306ce0de48138737235e42ea006c9f11826022c66e808f19e200345228cdb038a001c0738009036a109484d87370e7a066c3ef879b20621dc41d78cf50fa607ac2f183fa8327187c18e4167829e406c84d4007800e33bc05ec66b20b5001e00380bd19e5001e24b91cd1506338c17089f1182647840da80070982147c0b38ce5012a0bdc072806f19b6064c3ee8256832707141388cea82cf2a0c8e68497000e064c67582fd04d609c466d874f0126059a138c2fd036a06fc66e80930f660392135ca8319c6023428f89f1182613048e682e123c2095e032825683272a0c6718201011a147c4f88c130982473417091e100ca064c12bc7a704ad064e4f88c13098247345418ce305c247840c98253204e095e39b909c8327071466d8361146d05be16f91a682ab14242b640c1898246aa003ccef19c6001c0aa8ce0800f0b840358d830a3600240da85350a7633c467a808f08960b241ba87550f4e413480b8737209612b48d68361000e03020aac2e105fe14d4678853b19ea0b240478d830a3627c4609803f236642ac0de8cde818b18dc32d40bda396339c67480bd04ee338c14181091826338401f82e1019e02cc66f91e10d9a14bc38780c504ae33bc0aa81930cba01e435d87370d16419c0b78f4f19b633947978469011e33c212bc66b0c12081434484590cb5064e17091e102aa128c0b78cdb1e5e426c006913c82ab07f417091e121ba409c39b909a818b1e1c67a801702de336a05ecce923b6472c6738ce9051a0a0c6098ce105c202cc66f86cd0a5e00242b8861d19ea1e1c0b78cdb11c23cbc675808d0116339405cd0a519b902ce08686cd0a5e415203fc44d040900b60de90c0804b043c2a7401799be304c05c80c3018a005c038802519c6339c674802d19d6471c1b0901c805b02e4061807100573a9c6714017805606d400b82f121a900ae004802d003a00bc04b8cf10a4633bc3358e84804b02e406181b500e2338c3e888e100320d84675909d0fb61cf4211877103d61844012401799be304c67380170a3606d4072802b19c601fc059826b017a37fc09cc66d0d7d02f628d81b50c1902ce6758425182602e40628d8719c219b4850816b236101fe66f8c130056338c28d81b5002e1c8430681b51bfe19b425a402b802e02e406180c5036a1f44470836119d61f6c21180250c2237fc0f584b50ee219743c140258e42146c306401785f60bf467188e119d500260da802b004a00cc5228cdb1daa33bc0aa8cdd025604b4004851b0a4e148c28f8cf519e233cc2e684f509da1a4c377871b1f5604e466f863f05f60bc417e8ce319ce33ac4f888e1182500260aa8cdd148a336c05e8113004a00ac0da819319ea01fc12b82710a7603940048cf3203243a466f873119cd002612b819319ea09c4151807f148a336c05e81130012337c0dc8f868013095c0c98cf505463b5467789f12352304c00487b50e824272004ced519de002467191a9005600940c98cf51e72339c4f88c130c1619745228cdb017a019c03f8257054609c43d7853b02aa337401990bd095a33c400b85cd016613b212bc25700fe00246718a4519b602f408982fd05ee33ac67281c506ce433a12bd1e104ad01fe0c98cf500fe4784151825785e2339a03fca4519b6064c67a83fd04ae33ac17e8271148a336c03f836104ae33ac76a8cef00ce02f4826906104ea0024671815519ba291466d8067017a00c46d7858319ca07f41e488e911fa338482782b9084640346734275894642748ee407f948a336c05e811300fe09c47c542579daa33bc5228cdb0012338c03380bd06ce01fc138904d20c2418c12b84a306f2001c0608ce084af02f4004825719c501fe03f808d05ee339203fc00919c6291466d8067017a413483182f70f123392004c2fb04ea3b546778a4519b601fc0c98cf5054602f40898031056e00241fec1b9038a337c675853b0e4243d218ec533230d0ade76a8cef0982064c67a815519ba00cc0da808f000633c403c85330b9a13b43a0860709ee1e4c30885528013019c7c58757212e0d843da800904ce19743e7407f832633d4151815519ba3b546778a4519b6019c05e8033004a00ac0da8cf30f4214b466f80e503720424609861d0c0e16ec2e68cf1011e112c84690970f72010401f84d719da338427b807e8547009401581b501ce360c072852d19e5064e0c98ce7148a336c0e38ed519de169c05e811305e20ff47c3827182aa33740198031011a023c672827119e10a0634b9162832747840aa8cdd006600c40c9808d011e339467882f704e314d434b82b7033213d20c9ca4519b602f40e38ed519de169c0898f8682ab3b546778a4519b6019c05e808b037e2a0c671831d19ce05548f0865d032633d42d385270eae1ed41384193885e33ac015831d19ce1d9c01281b523c20a8c0728a8319c6) (ReplayFast.packedGroup 6 0x10c8ce8e3907a2376483e835f1de20f641ea83371d5a3ca47e68f6104f609cc78640479e721c8a021d19d07a237646ac804306be0ce425d8046808708e46ec919d1c720f440218f47209e09a47948f0d05de09ec7b042ef839e10e41778e0d082e0ccc383838c80870f44021811985ee4122023c1a91cf1010e6ac8dd9233a046479482bd1bb2010c0768747014213dc8ce81a91cf20f4425d812b0396067c0968033003e0b7c0448e3900ce3d347b78fe5122245fc0e38f750b9a3dcc0238f690cae123a488d19d07aa376471c811507a21bbc48883610e0e3e2c0e281c71ec23dd430f8ff49fcb149c2918f750b9a3dca488cf2900ce3f947b081c5122246fc293871b1ee93d36095812d0066118c22485371e990466830817d023232f28cecdd91d7e46748d3c1ab1ab146761ec906d0305466602b80a901fe3afc6ec83d1233238e48c4c7d52311466607f80fd029a060a8c4c1a51cf1461e01e80f10f1d45fe04682df209945a60878570a2b3145403185109da70a9c3228ed2a2a31c1c2fc8722a27b06142eb83730a661df2624c461189144a62bd85dd1fed44663228218a1df063483850e983ae067a86ed10d13c9435616982d90cb63d1434c4d71813235c2869c9db14bd433e2ed8c26a18b14bc2b850c3803a4542860c18d20e542fe0e787aea177024416d50ad85fa1072850c13120f1426e0198023029542260c69136a053017c814423b845e08ec01b479781ee0c2c3cb81eaa0ff3f7c744507187be44da837c46d0a8a166c30d90698356141a7f4ce771fd2066a831c4e50a2941562389000a05b2fd488d8bfca04f196c0629100a04307543d7501da266465a80dc2e905ce3bea45fc8bf17f1406617d8266a01b226c2e8491d834a3a6248dc91b12393fc61f290fe9fa31b9c37691e89f93049c8e94fb5825606822d5c57b0bd616aa7d5c3e50e2d380e2bd8e029f4715ec37a85aa9f3b038407180d7068639a420b4ed5827e051401b4ec78bea2edc2f18bec99bf043466f41dd83ba46f2753c4e123313a4604691589d0b148c88c4e5989f24742115c10f045537ce28f8df28057043c0154e23807645a2706c2ef204112562948494915314d44544dff8736434a21ec7110879068e0e981a29bd3040c8bf4c6b8a4e31aa1fbc0f707ed129628d84a48823180c2084dbb88c63b6c28a4daf81fe35a21a5c5cd0695361e02d8ff08e771ed43a0878e802740ec83180130e75360e02c844f0a1a123a0aac52902a935060ea8fc899eb17347e74cf385ee1a5c72945f38dca17ca43fc87f1edd327630a8dcb0b812756265851093a70c0c36349c58bc6445a4cdc9d5138a32744e98831133533c6061865a99df06142eb4ced84c2098c35d4ceb87120e2c618817299d3118c2884ce784c63162672c3e518b9338e0ea819e93ab16dc4ea4ce187ba31c266fc52f0175337602c867489b7029426d41ad827606b266dc48b0922016428a422b8a5e47aa022c1fd00d20b0402280890efe08ac3998729065e08a2609c09f058d2fae34c8bd385ee1afa5a8c08d20d12a8e3118fa2950f01748ce4a8386560d42215c42b1b8a185a522c9630d0e258251bc2570dd2444a4f8c36d0d3127ae7068b0108de2d42002c51f000923f6272836484a318dc12b80c51072082402b82d104a123a60cd81a103ae1742470c099057a1fd2460c15d1fb11f764cb898d08ea263a3edc05d1a951f4e07f80ae8fa301646a547b38e0a1c8a3d7cfe50e451e861ef83f115451e762928fd08527023c149479b839e07e406784168f0f032406981f88f070a5c6c0478186663b1c6a04767823e06723b2c11f039606723abc05501551cc60ae84b68ce739b4377460b93be27aa304d189136517d67208bfc8a9f00d4253c2f7055d11a6322825688b31524362417b8d4205ea21bc4850b450e561998395086b050c1af442f85b60f4c619851487fb25f44ba854912950fee04b853320e10de62ee8bd286eb2f6c5da8bea8697075c6f4431d84e61102164c4a31e490ade31e86370d110aa60878fbc85470cac1128ec9052e1b4c0d4835084eb1b7431384831dd20d2c2d1427183ba1832135c2a90d31095e272869884a302a406781030ae60ac20dac38f0a2d030e37586e3071102ee17e9088817304541b3878480570bc43688324802f03e4253400f80b23a8a006c0eb0d7e14d434c40098a1a43ba003ca8719d2001c170828919cd001e0038009237600244f88017000e04440068cf1001e42ea006ca4519b627c4292800c802f00ac00480c3148a336c00380e713e2304c0878cf30a42005c67a8ce319d2471c8f2402b80120d840158ce32372291466d800713e2304c6799019021e337c3e88ce68057003c67780170f0233ca00bc00f19de148467a8673061d003e5228cdb000e27c428f852719e64064006c01719e90026543800d148a336c00380e7019e27c46098009036a02ec67081fd04ae1cdc833902704a60d84674800f19ce36ec672802b086e337c797808b017100ae4f88c13036a02ec67081fd000e039c067800d04ae1cdc813825306c2419c0078ce71b76339486e8a4519b600ac47e8251037e337212bc0bb19c227c4609803f000e039c3c740bb850633a2015ca4519b6001c07389f11826023404580bb19ca3374460901c801f00345228cdb000e039c4f88c130216)))) (q (q (ReplayFast.packedGroup 6 0x267a269c6a91675063e2698687031d134e2698af28c830cac8a544d389a62c5c4cb8af689a72c0c6ed8b3283234674377418f8c8206443ee8ae714962bbc0c78a8f15de2bac5788e0f112d063e571867f15e22bac439886f15da20d44e98e0f118a1ff46c086c50d8e11ac23b89310436134c148829b05fe03ec16d818f0132440c6d081ae8fbb19043ee899915ee387c58349998fba2664597c4d120292c6e6e48af893331f74320819115fe33e441a867f166d1f7632087dd13322bea3eeca5914aa3214526419195e61f74581418f831e06448114b0791022c6a3eec6410fba266423a8881168126665978b170af2222e0c68f9e8fbb29646428a548c8319048db86a9160e1f745788ae315d62bb4314888b151e266444bc3d71261222e57381852206176c46983dd1a3243fc49883d913191f7635487dd112e2a4457d8afd0c52222c60f8932912f1f7457d86a915fa18a4580888b1a3224ca3eec6a9112e11d43ee8ddb112f19040c28b171662037444b8d9c960f1aa462b8a4a932f31a458346418d5219048ce86e9132e2b9c5768a4b193e2a3c1eb91b91261327e57886990522346449883d9193d265e62b8641233a265c67b8af716022bec57e8629111624cc68c8a9112661ac482482af07aa00844c780b11a1133de67b84751bb61f7267bcaf519ed315e52a8c57149933de5798cf7160546763578e9e99ef19042ba8cf71665315e23a8c5695eb2cc422c85b716451f7641a8b188c8319048db86ff0a6a13b422e86ef064e19fc57a8af115d62bb431487dd12623464547899987aa1c9c4c647dd95d62bb43148ae715c615e41ec89990fba1b848a1c13b0dad2bd629a84ed004600d457a8af7149a2c0457d8afd0c52222c4998afb1a322a441ea80b1131e0924684c09f031a3422445c3d911152bd657a9143162d2bd66ed8af493330f644cc4af58af214d4276802300662cc457a893b1a322a6449d83d50876052c058919c95eb0f6421d85968c8319043548af5132e2bc44988aed1a322a3c8dccaeb118a08948a5c3d51319265e3548af522961aa44cb8ddb160224cc68c8a9115fa307e462822507aa263a4cbc93b15f6295460f83d5132e027c0c68e8c983f2cc468c8a9895eb0f6434c862711162b9c5258ae315d62bb44c68ae50af23132445c88b162e2bdc5838e1f0aee2662445c88b2372293457e898f15ea0cac2bd8c1ea37315e423a8999906a2664710c13b0b31315e41a8a569117295457d8b2d132e2c2c2bc832b183d190614886410d5246dc37f88d3042e1ac42ed82af07b238848a5888b18ae15e423a88351eb2295a8dbc6a90d11452e58b8af722872c6470f8834912f13e4362464185220f7432086ff22860f6435488971c432b9c5258c9f98a2263244bcc9f162e225c57b4c9f9116225c62bca4d18a2263a44bc475106a295c77189989117295462889968c830bd4148888b055e0854320868891170f7444b83d90d52222c58b8af71632227e23a88349117222c44f8c511499227e2bc813b19a62cca44bcae7149606341db488b931e1f747f0899084a3222c37282509117139431b86990786444a444c0a30a2921de244889f0b45215e05887e700aa168a404c0b10fce015c06242ad99b615ca128c019232618dc15682508fdb139412b914b0ba90ab612b8487055a0f04823436d9606388459942298bf21ba434985d082cf1bbc09ac01906d9032e09d8b0280e307cc78f406f874e1102036c0f302cd009e1e4819e803711ec23c88c51ff204d4114401980de0f540138c57003601bc038806d01960a3c33f8317003220243f68889206e222a013c68518ad006e0378c570036009c42b868510ed224e222847890ef0f5c124485787aa01ba415cc75197e184c65e40db8a3e12b206cc6ed0b4501be03780cb80320eb444940b5816a01e2037cc5710ae032c037807100320e1c1ee806d0d0a19fc444888b118a086c64f828e819720ac42b8c43112e19fc342868701b6032c038806d0032222c44491b7051e0c941e986ff01b21ebc2ed85b710ed46de10d88c4a3671bbc1e5914ea3631a6417b914e9fa30bd47e851af89f61f328d6c3bd041d46ae288837691cf024c47351a9a352356407d8d42a35303b40778f46a33b027c0034d2b857634aa8ccc44d01a23f628b9c5c90a663a7a6d0c6131b4141f606983d108391d2e28e84fb0aa61d2c050504f9f36168a635c08b18d5411e37790438b1a162c01b4ff594762b7c1ef8a8a9f97073c0fc459f8b3e3f2a7f2c43f1d12196a46bc63711ad3f5604281f302213f362518c989e9b2a7c0f38b2884030804172829e8933109424c4f398c3a15a273ec74d20220e22706c53520851cfe04a873e9b4f022c7ea4da18a3a03e4016904696bf075473e4b4d95da2d342388b5e9223033407085708f37177c2ee8b148caf15cc6d08ede8873245c762405180da01448b942ef844a41aa134cda7000d08e62fb85d4808737641e880430faa39e41ec823904d23bc214ec285197908e61ec83d100861f5473c8dd90472049c1af8269a33206a46ac423987a2010c3ea8e791bb2069475f81cd02b5010e11c8f470086467471c83d107b20f541ad867520da3bac1af8ef1003e32f437384bb1cf209a47b081cf08321e6c30f87ae84d345bc39b906701e63104786874d1e5207fc15d829c8473) (ReplayFast.packedGroup 6 0x311431243b383ce38021d5c01b16660f441e9899f199a250a1a4c5f91dbd03761e8801a819717e48888d610ba9006e00d86871606032c1ea83491872267a065c0dd00360eac34e83b306922ccc5508b1316562d042bb88a10b2a165c29e8461019614444cf84cb07b2377414b8942876700642fc9107194607cc0f78eae8037006c5808afb07661b5c06e85bb10f210ac57f88811b2e013433f8afd0ffa216c362442b89ca1aa457e883508c215cc23b89110c0211246f542398a7a3e6200dc0dd07661b5c00d83d7047210ac598894108d62cfc31583d50e4e2672235c6af162211dc2bb84610b2910ae06e86d70766006c11c83d7069210ac26d83d508d6150c58782a31321150e7fc813b14a1136e35783d508d611dc2308fe12246264223bc4e51af615ca235c90b183624d2215c01b16160f544324239a20e08e200dc3b309ee1b5c1a488790036223c4468a9f16523d3423589410c3610ac30b83050602176c29088d3215e0f740e18c97076d11ae1ec829b933a04ec7fc8b10803721e41d986d701ba0a6c00d8a99152e11ac49388070cfe2a6c41a8e0f08c22a742b9865710722a4c2ba81030152050c31488c50df2086c370832706bd11ae1ec843b930e04ec7fc8a928037346406e86d707660d2421d893b0cfe24f441a846b08ee006c49a443b8dae21e41d984f705720f6421d84db0c82264443e81e71142185c09d9001085606b42a88543038606cc23b83031ef1190606e86d7076621e415c84db1fc211840f388a10c2e14f42ed85730a223e2426e8f4889b7136c60d8b08887710ec7fc8b0a85370eb436b401b88c213dc2dd86c51a3214f43f787eb0ae624fc33f8df1224224f414d87bb0ef21ea400d872a8b27261c817890a87670ecc580887915f22b8c6e486c4876721e41d986410bb61f742c98ae50aee165c09d914a8b2721542ed859290e719fc59247dd966221cc57546418fba0ecc43d88790692247c572864113ea15dc37e86e10fe218ac57686a915dd247e6348b1108b22c2243cc5b70dad21d622485d487671f741d98b0115e221566348b10876703741d985db0bf22154571829515f121563ee8855151e31a4549485586921b5c3ee80dd076617e42ed859315ca2ba430b8875084a1b1a2c9cc69052a2c221d9c6d70b6e0ecc571845915f10ece1a486d70fba16dc46983dd10f22a3c42a8a9708ea332c14a8e010b2a166c3db80f7037a1b7c2c98525225e0eca43cc0dd06921b5c3ee88d307ba21d457288d307ba11d42ca85750dbe32241da4875a05e31a44988c690aee19fc1ec8aed189a26323eec7dd0dad21ce14a8b228fbb2bd457546d78692037459983ab16061b5c3ee85db0bf22cac58985770b2a118430a853d0ae62d041eb8943107f0a5c6f847dd968a21ec502833116060f5c4a18b130aee1bf43f88b3b1c1e1aa45a046d7968a2a8436b8b2b219e2cac3ee8a050e0e1c8c1ee883f133e0f644a181e71e8120fe77190ff0522061451b85d51a0a2d023eec33120e23e5c0c282910ba628dc58985751c562d0236bcaa1160617e43ee86f10db21c8c1ee83b50dae04ec4cf83d9034a3d044a147dd803217e455088950fba2814383872307ba0bf420a863f188a3c7a3eec33120e23e5c0c28291222228dc2ba8b410c561b8226dc93907b226521d5cb0316662bcc6348b12872f006438286b322bd0d261a4868714b90d2652e8a4d14aa20fc06e8349072e292c11c83d513060f5c48f8225191e194c52c84610ae620e43578d788473006437f85f911a607dc205915f0a6a112411c434994aa296c52e8a4d147e0d244cc8982869319fc5278a570aee3fe446286f906921fc21cbc4751fc2293a0c7c019221215842ff869d09b63aba06ec0dd0d0e0e5a06ec9971606063c52e83ab163e15e45508b2b031a228406e853d08c217144398e10875729741cb818f07562c7a2c0c5db0b810eae0c685790b2a11842e284cb1cbd0e5e1cb83ab149a2bec1ea898f07ae0bbc49943ab872e1f740c7887510f227e41d58581162e264c177893687570eac2db840710f6382c72882731bfd16062db85790b0129464858e0f133527e61ea839690f329442bc85b7149e294c2ee80dd08c2327243ac3d7072d160654a8f5913fa17744fc43978fba063c27b839715ee29345808afb15ce263c195887510f206341da83dd11a619fc2ed8afd1eb220d4462804d04421602573c3d91266346454843978fba063c1cb8ae6900f249c6fd8986872f0e5c4038c391325201e1cb8807133a04ec2db8f4d1ff5201e1cb8806952b06345838f58900f13dc0c685791eb2176c6ce88d307ba1b1436390ff076e0b7c4c388071b4210a21cbc3d9072e2c7454a8d19126d0e5e60f8c57153e0e5c8778a02872f0e5c2bc859702623bc410d8d97118a2cfc3548b3898af15e40c68f591b3a176c26588d307ba1b141da853d0dba3a0c3264c1f96622a6449dcd1912752cde1ef8fea960f371489b4ae794a2296c51f8579133230544c1499987b2346448f47dd8fba265e5998a5d07aa267c1eb8943044a032c54147dd96061f7458f48738132132c28947dd831e21cc52e8b33168a2d046cb821b0fb921ce58f818f166621cc269489799b61442439ca5d118a086c5a287dd8fba2a82437c5db1eb11f7668c86c50d8e250c29e82ff085e02641ec818d1d1a)) (q (ReplayFast.packedGroup 6 0x1c248654dff92b2220c4bb4cd1807a00ec003487f81e207aa1bcc87f1bfe334465e404583fa01148c1437586f20dd2533c6eb08bd254e533829712a5382e342801a97f70a5c4ac4bbd950228c48448be0976b15145b54375977a2fec2f5837486f32ed41bc83749bff447c25e8cb69687038c82f4b2785e21aea587cb0f168641dc59347a588e2193236dc4710b2a1b6c326422d8f4a08b26f5c561031e18923d2d1a509063acc62d80570032464405480d1020613d43d24c25927e30942fc88750a6a13bc0658ddb8066066a612c40f22a101c649f86b30d6a18fc03880e4900f3d541b1880685330a64612491d9fe2247483c4dc9a34a08b4774813f028a1fba6e2c2411e7636ca11bd1a5028e08da122c22d0906464412280189b670e8c77a4b398af6031a206c4831e4108de241840d1af208dc2d14aff969615245c44ab18902195a538c4a30cc529065cd8b4f103a2bfa494c92915621e0c520495d80362c123f2c95d11ba29c2206cee9234a2ce4116439b87361f920b9c40d02e5260e2008982831f17e40c745ab8dea16aa22ec6e908b90016078800499971b9c665402783aa009a6d0c5610a31167e228859e966b006c59a4d9f878a3f426c3c37f1f9135e62c38e1a8237046c88a40b980d202e23c2c0690f090a4e0358292913314ec44c4d3388da34ca470c2ff11c11d8607b91c0802f06f400b445d88ba1d82396c08f0e5935b637c8c2099971bb46659110960f038458345898dda16242c3859306bd2986238846f14c1358631f86249aaf035483e45138ae2144a6a0c6ed1c360cdc0a084370cad34261839080974f17e478f8ab9a17e1c8a14ac5db052929b65d38a6d157223744ad4d058dd21bac371812f19ef076c0ec8722925f245c2ea4913922624ba677c3311c9908de2c4823699bf0cc44434ccb8bf22d7c3914c9f830a3b2264ec933032a175a64bc46d16c5322637485f920193216068832498af105489f4c4d840e1abc2764c45827a1fba60fc9330ba1305e1218233006d2cfe2018386967318e431d8140963b07bc0c1455f8ace157c3a74b1b8a6645622aec5650aba039258bc0d101c207e249fc707082a24fa584cafb22b12c1e790913906e52bee0668db295ef16143774af582fe05a41c64149882603920a0c14902812bc630681d70bad2bbe75e80e48fa314443e885149537161454d4aed8a562302575c53b10f502ee0f980ba8283050401b4ae987322b9e18f844095c715ec2f58f588f031c24131839d067e2a3c3c0433f867e3c0a54ec6b50d66039254dcd1320b90ffe1ff839918fd2a5e0ab8036952b10140724a8f847e0e5252cc6410ddd295658d8ae2947f15244164a0787e23c62502d009160501be0fa806e93cf0fc47f785db226e06141b949db80362d24502917714b91aae35586ad01c91e86142818288ef11dc4f384770f4228fa23bd0d307be276c5034391842e0ad20b9c33b03b6075c0b98390803711dc343801a8547181c3d7401b8546006a528c4cb19dd27c62c28e18875713442bd818d0b89006e4f88b33154211dc00d8a51133e16cc59581e707a6250c1d58c8d140a31cc34e85db1682186480a90390a7a132c23084f90a222bca528c3d113e109b6136818289a71a742fc843888ef006c2da847705470f54599899f079e0f5c52e894307560a8c46284d316812936230883493fb10ec16d4477803611dc2da8aa088ef006c2da8b45003616cc4fe8477165527f600d85b513e32a844fe8b2b03ce27c430b8feb14971c1c6cf49fd8b66006a4fdc6ff0e42459c06f8e0a93e32a8459589f11fd527e6188831901c927d631291410f5d27c652e8aa107be28124ccc0cf1f75265e2d981f89327264c4cb84fb09f2354a4cbcf6709fe355a4c9cd591ee613f47b44983880e01dc3d4493f8bfe1c8a49ec5dd052924ee37f8f8906261eba1d5c99f044a250a189c0e10d75037618f83128037006c1e780dd0d0e0eac5814939820202ba1d5c3ab0d0e037200cc019209d1cfe00c873e91cf006447349378032411a499c019208524c600c8d86808f0064023423b803208ea48fc0191da9223e00c8f9c911b006466f487d80323502191c019064521e600c89f087f700641fd436380320d8a339c0190ce51e0600c878082f700640bd48658032472242dc019207d003e00c800e90ab00647be48478032431a012c019004902ee00c80ba900f006473047ef80323b3a189c01906251f9600c91568fbb00648af47a980323cd23bcc0191ea11d4e00c903c8e4f006475746d780323a8a32bc0191cd918fe00c863e8c8300647344593803238521a1c0190685154600c88468a87006483d44db80321f9221dc0191ad90a6e00c8eb4846f006411b40e58032039201bc019006d06b600c8f9a81bb006c06e8b0115f62a4421d8af916060a6c4c7867f15fa231411281ac8537079c14d443b81ba16dc581429b987e0f6449941ad87a624ca06ec01b01ba0f4421d40dd81ba0a6c06e84db0756006c2a181e70d8a14f42a48551027606b48868ff9030a2b940d980990c2e166c2cb8d890bb611842ba8c730a2627ec27284dd09c21d4a2a8c1e70c2e176c46983dd07a6164a2a1c6ff132a460488689fd075a19fc19d840f18e62c24592838b0bb615dc37c8c1689b716dc1d5419183221a6223bc1e7187e11ae1e989428857) (q (ReplayFast.packedGroup 6 0x153a23bc21b08ee27fc500857390720e3c2b94a01918a295c5008b19167a281c5924477843611dc82d84191e6224441c78b0710720434084819f1b1511de23b891b13ba11c47e44a098102084c4ae82410b6a1a22143c4e51dbe32741438b0893ef16d451e495d84620f441ec867f0c7a40f427285b90c0a118c1ea83d10482276c6c8823f04620d7420c80190a1228f41c8c5f5050a3322109c081047e0904118835d07b2324410980eb07b20f4415a83d5083219fc4ed8a3d1c56347c0d6801909e6123c89988e91fe23592109c3d9010209042b4823f04620d7410d83d507a2106410982cf0722282482d8f3113fe27dc4ae43919fa6168a167c48f22661b5c3218b4c8427090411f823106ba0f4433f84930c7a16e400c91330dae1a6435682ce81030204109835f064e0e446c88d41161e03aa5d9c5190a2e2444084885a97472c5c3a44b0f87a20f541ec867f0cf2276c4efc7fb147a1b6c530408184260d7c19b83911b220f641ea8f77010242041c88d9104260d7c6a0867f0b710206836805301022c1a09cc4e509be018405190b90272330c07282f10ce1084e0a38c551dea3b8c1e8814702620e441ea83d92006084c2308e691d4e277c2cc85790aee2ecc41a8bb084270e441ec821320da021428c860b98c6145a109c3d507a23bd40a38ee307b2400c1c884190426144430584cb161e40544ff42139dea051c77183d90d12050c1ab83910a7a0e3c28b84cb0a5215c48b480cf051e099c10981310e1a1bbc2ba85970d8a2e8a771c17707223bd41ea83d107b2051c0a1813d1dc6364409a828f05e23d34572803518aa39a2801c4771f37246c36d89dc9dc705ac77182fb00193bd633f90be960f436428c4ae599ae0c9408785188c17330c25c84b701c6034401a8f9a87230f641c886850cfe0f541e884190c162b941af86eb066e0ce47a680cf01be2664057819b1a1d2b961ea83910d0a19fc0988147160e2b944ae4b0787221a140a3848b07aa0f441ec867f0c1615a420c905b02ee330a305c4770c16244c2518b0706be1bac19b833920b63d3406780df133202bc0cd8c98960f051c801439187aa0f4420c83d9217e0d7c37686e7067244141c88a3d01d619e44ed8e2b0b461f9c279877da32e23a46b244f389e6449c583877c9c5738ac77a5105a17e0d7c19c83370dd61b9c37683d507a20f648d890c70b721a247dcc6ad0b461b5c0298ecf1f723e74869c15b0305431e33c80c5203237847a6805321830bc414750bf828e16e283dd07b14c542be73f8f5a9fa331d47e88eb8a1573cb477782bf1ab94206596907d94863e6c17d828ea0f72aa4505894b11ba2da282fc47117f5413e4408c06a08718a432f4bfb974a2fec5354ba397461ff45ce500d88e22e92533c6ed14cd3c6612080c48ff72a046028a310ff625da4efc9df16fa1c62763c6430a9f153c7634b4d97d6038c7a64b2d819e034435f4afd81d604d406a8f189533194c53a4a6d8c863a02521c2f106492886142837893bf29b450b460b9442182c1f889df148527fe5968b3513fe233c54c49f793ee194a572c59b0b2e15dc5728475161527de46284751699257657e895d1522233c4fb4f8589d6117a5cdc881106a2e6a7c0c18d1c2133266648f8109823e12801c91b13ba11dc4898471106939fe801900d172d33e651e8e7e94eb2a0456a8c051c8e2ffa520cd970ca633e452049e993b6400c440904293bb29d44f483e507d62772823ccff0b3128265048476a0872e945b48c69179d39fe5408a3118020cc473f503fa0063dee4629039180d3cc61428cc29c57122c2b48f8f1ef63cc47159003201a254a81ec4a70d314036236847116c9400e237847116a51fee3fd8c009cff2a04873897694c329844ac4cc79f1e331a6f0c0c50dae46c26b2c5f50c0a39fc6f081a91ac93fc66bc8f9f232e139c3be4d1f8f0e347a7f7c0df019a3e6a7e9c6e9233e06b2530cba521ce29aa504c91b122618a4326881d08e2298450483df15493f4625f8eba9f93194c48d4c8581c632127bbc3350cae153c7bb4fbb8dae3a027cfc0331e753e7606f80cd06491d7e06f80cd0d36099c3af828e9f370c948be413981be03841928139051d3dfe2b483789efb365c4628c069ef333fc2cb4f778dd63b1c32b4f5597ee178c5e74f519d4e3ac401b4f4d855e00327a4cb85220a2d4a79dc4eb232d39ee0e38e7a9e6b166c5bc8bad170a2b8c5354d25a02a349278cc6431fa61afa763c4e30d313ad613f84409c833ad460245f59c8217d47638f038bba2f5277ac97d181a2a2c51d87fb1821325e64b8b9496b32e242368b58972711bc238894696c32e4c2368b608a27024404b80c901ae144a771cd9102693af632988f89d6b2f8454090c1146119c6338828e9b373af451c4d9989163ad2661cd99198612fc2618f7e9b333dec66084c11eed362e64c912d097e34840038d99034e362a6cccd99097e366a76ac033092137fe6ff897a85670acc10c4cc7968a2bcc2a48b2a9987330c25e8cc69d9f19b41474ebd981e2a248608be69cdb39b46494eb586f2006a759c0c50d113abe8ea90ab01d23562751c0c50dae081a741c6d70d3139b678484c11e1939a602e84909cc3122c1bc4e4da0b6117a715cba508da2da270fc59b1749386e0b1838c8cdf19bc4604b439686244480185709c2b) (ReplayFast.packedGroup 6 0x1db60ba86248e9b1d343b68ead12520e1a274c733026a2554372836509d613a401b825d04320aac504838702be0564191828e9413313c76585d28e671ccc8cf4879806e13ac43c4a0182120a3a4fbc69d0c8927a62b085b893bf0ccc1c483d51de20f44842893885d73e741759085018608624cbc707082609841c4495d846224cc79d859292ab24dc12e8c29043124e61c6892982be0a3a490c6b1055d1ab62c480190dde3f9c356483998f60d923fdd0f115ee3c847f388548fe71c1c0d6801910aa055c872838b082a067a3f6c6290cc11f1e29d8bea8efb24a4559475f9a3224844aa8e4712b51cce3748f12828316147cf90f10c8a0f54382863d15ee0cdc19c8141232e164c7dc45bd90c616f48a08f1e869317e411483490fda3312355cc0116ca2ffc6de8be08c8b0e8c04044f3974a25645358a1511ba2ada23bc09f05850a1e071826681a713cc80e408181021a0c040828701a60f6423b906d0106021432286938ac2146469f91588c8b034c24580810d0e0f541e8877d13b61064857447781020a1c34384770e160f541e883d901a61df44ed84190c8a158434986ab1cd6456429a844f0d82124417d823f06291a4e1ec83d10d26330c399875f047e0d54193473386ae1f6a322c47707aa0f441ec808101a61a1c3be89db08320d1c24586450f8e39fc67c8d5d1982389c39c87450e661fcc7a5904f148220743ec47f384fe09cc1758eef1e2242ac3f947c787a20f5420c83d90102034c343877d13b611dc24586930d9a330a143c0810d0e0a1a3afc3d506be1bb437386eb066e0ce42a7919f236200dc26f80830ebe0c8c14786a104cd1df67cd89da8d27115425b8391806a29b2143c5b901a7020434385b301a6051c1ea83d1050e0e44142835e872310646a08a3d1a3d0a1e1ea83d10102051c34189db01a61af42428d7908320f6423b8e2f0e161de42c48d4106be1bbc11885930c8e27dc1438693072205a466e812f1b1e22ba1c8c1830faa0e446f48d0e872318141c84779a1e61e1c0c146bd9e2a04e2069c081028e1a0c1ec83d107aa034c86190db226616242d985b50d7a19f438586ad0dd60d547dd91b10efa014c3bc81828efb2c5c87a84bb06e634ea3bcc75f02b51af689987e7083213cc51e877c81a7051c1ea813901b2032406990f3132e1e82356c85506bd1aae2b08e5f08aa330a322c5a90162330c01184b688ef19f4040417181b2168c118823f1fa504a63228afc810304a40b88241010210ce2db8688864f352c41c848a82e302042db812902e203aa12dc489156105c61ec83d1064e18dc0b8835f0dda1b9c19b8339218d05c61938637025202041ec83d107aa096c1038beb165a290c3a6852f0a760a3c0b8862484b70d5c193812907b20f440bb8637086622a4006825b043110ce31b901921823d32193c1290d11097e3f7865a82530f4433f81290cf2276a094c3d5025219fc1ec83d104be086c120823f08ee10cc193846109223a9c4ae8d9a864f0f541e883d90cfe04a412f821b048211dc219823f064e19c60da8510886739fc3298cf8864f097c11883d507a20f6433f8129064e08fc10d824108ee132c219893306aa1992219cd9b1c8210cc82f8ddc886728f43298c011a9a3012193c0d501ae1af212fc0810cfe0f44094867908ee097c23083270ce20d7c3768339232e10ca338c48b08c20f447348ea70867366c4408e40864f122c2aa844f1b0639a4248835f003e014c376866d0976187c2e98d9b232a390212fc6790cfe11dc1ea83d1025228f41ec825f08660d7c37683270672465c356443384be19fc23b83d507a204a451e841902ee19e433f83d907a210cc0a1838f0a2e42ba219c6790a22330c73f867119ae0bac8558dfe84bf19e433f847707aa0f4409483d904be0d7c19389de84bf05dc04b86790cfe11dc1ea83d1025228f41ec841904be0d7c19386ab230a018432b843309c21ab66cd8e4111062982355c4631985097e04b84cb08ee19e41ea867f07a204a41ec813106ae04f40a1836308661aac753803704be0864175828e8d57366c7208ddd17f633fc653443393d233e206cc0d906bd04e62c485a2825304e414283d507a21064040867f0cf2276c23b813906aa124c11f83d90426118c51e863d06ba10cc2a784911e62164c332812903062c7435687788867276c51e84630832122c79891410a5215b4876810903061f540ad88b30c3a00cc8ae41398cf211dc1ea83d1010219fc4ed863d092610641ec8a0106be1bb43738339236210cc7bb84e501063e6c09c8fa90cda07bc0f986aa8cdb3a4c312443387a20f64500835f066e19e423b83d50cfe276c345865d0832122c7cd866d0f8e3c4425384328f8f0f443fd44339dde3cb43e3843312723d2a500c67908ee0f541e8863d09260f64500854f1cd204f40a180370d5a097c5728177051d28061ea83d10cfe19e423b8a3d0832122c5008f5a8f8f42ac3e38f2c94030f4433f86790ff739fc4ed44778b660202109c63d0d5a412434c408188ee020433f80ea81030f64040824108ee0f4410d89db04261fec3298d972019084e040824107a208c41ea82131b2208fc1ae821b0032118451e8653180a2fcc5e48e2520e927fe540829712ed257681c8cf888ef084c0408355047e09041ae83d907a20f544ae8a0908ee352c41cc4910dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b446d8ce511c91f5e16783a301b202041ec874d07aa0ccc77887d7083f086c20f47d78e0609bc1c6838903b242b220fca99083e231453a42cf81b2051c0b8425f96922c4c6a78b1e832309741308f4c82e30e8c04083d90e9a3bc4118823f02e2295c16740d981b20e8c0c8817720b61a1400d8147091616dc3438f7e83230f6406c81470b72097c06c916d0322051c1d183d50d06227c1998997184a21243eb489f803604c444f85f90d9a1db244fce7f1882411c627425f81b2051c12f85b88fcb409c32d80930fdd16f637286e30cb60d946c986d684bf03640c885bd184a21243838333027a051c0a181870d12090412f45bd83220f5406c8147026216f4631419187b20644342801b07461a1c2db856920b603640a3848b02ee0de20c8c0d903221f94383874d066604f40a381430746227c09a89371243097470d47e58d3a1f9246acbc91ff22e5a3f2c19101b2051c1ea85b90b7b17e42de85d30dca27d23bccbe916d625f4545809f031a34420c8c0d9028e0644662431595020f7c51841919e3231346c9892081b30e8c1ec819101b20ccc38389971cfa2a3c7788db301620c5406987790d0e416c142826f22ce006c6a5833f15ea10540cd8d8a8ef3086c383801b0e62352c3bc4315832203641998707151e0e8c7788231062a086c1ec8db31cfa006c3988d4b0fca1a1c2db82851efd1f9600d87799cfe1de23ebc93f0d4a0c8c07285671fa90c566d983a307b216d442486ac81b306441ea83d901b20c5406989470d0e16dc82d801b091615a47d288d5043609fc1428a4114421f945b08c9716b2152c3eb8cb112a60c1c23689488fcb27ac2ca8577178a1f9450d49eb972a2e2457f88a091ab251c0c883a307b2036418a80d30b6e006c34383d506be1bb419c9197099623544ff89eb08e22e4c2378e0f169d27fe36d8b9a91ab28844ff8c9711aa2d62510caaf159641bc55349ff93fe2d547f08b4a93ff27fc2ca8d330aee2eea4ffcc6f171122b656a8c01150222b451849478322036418a80d3128e16e24aec9ff1801251e1d1819101b20c54069801b1cfe122c1ec85f9220e332c1af821b046208fc75289330ba211543bcd03f0ef11fa66278da3179e1fa450f477998022a044bb8bc917fe0a5c2518f328c030f543bc83d906be1b9c19b833920323fbc147815b0f5e060c30089990a85034e2c280d31e410c561208db30dda1bac19c865b232e113c29a84ee81b306441ea83d9062a1a1c34180d912b91fa64b188dd14e50c560c883d507460f6406c831512ba16dc37f905b1b0a122c00d85690546251c3f48a2107b20f541af833714ce41f432bc0830cad25766208c4f20f6316c4ae8475106a2a148778be492bb300454088ad91ba25da18ac0d907460f641ea8685048236cc37386eb1f6a196c3f38ab90b71096e5cf862f1e9103660c883d507460f642da8c41109216cc06c8b4d198103661208db304b603620c8c69d062a06441d18ef104de2a3c3838333067e432c4ae8415096a025c43a419187460c541ec874d03223bc454780b106661c1c58e905b050a09bc245801b15ea362a44fc8cd11fe22b444f88f883232a3c38383330322330c57b41918666064218ac3a3194e0c5482d848b154a2d8c041828506be1bb4375833706723c4c51e803696c70e8c66b8cc90d0e416c2b48315194e3662552c3a319920c5400d8ca709161a1c66b856920b628841d183d907aa332437f8cd7062a006c653868706be1bb437591b10996251c5b186db154a2ad25b1cac515963e4c55e494796c6251c4f586db106a2e724a3c6db1a321b144a38d7312a12d8e67c8bf118de2d8a67cc6c51a32152c4b74ce387b20f541af86e7066e40641518a43051d335e2db8cc9998a0c5665383d907aa1a1431b8f191b660c542dc4cc58d3a1a22653c69d0b6a329c3444cc196ca2a045f98be112ee027c7c0419187b20d7c118823f198224840c88cc38dd2190c24785a299831b9437185a322661b5c34c86b12091329e78c919304b636ca4fac5f913e921264808851100222b442488e4989b3c64626844f040d2ae655c89e08547033406882a293eb2ae44fa4aa58db61fdc5524b4d969a006a64ec959013e2d4a635cd2122b6001a631cf79170a2e945a98dbd173d316e4f28a311232289c72b8a38989f28545d2895911ba29aa620caa9157e292456483ab15b930ee1ef8922986730345b58bd117d20eac5454c29806e035403b916697f720d48274b4da0f6212c40e862b180d2ae630f8ab8964b105c8b34b1d833e07540eb87229633023c709405598b601541c780a90a22034461d4b0f80ba1bbc724854f04ba24e410c858f148601cc08790628e9b09041c98ef11e3201741e88147027a364c3a68ea2818300fc0604b0985be31aa57ecd511a6233f46208c22915f09a46d248699fc621a218ac6ed0dce46c42278ccb09da452407087ae85670c5415947a1828e3bc41188d79151e0ccc1ea81ad0b26055c8728e6b115e1e82572c59d0ddd2ace73580a8956344242b087070d4e24fc3528d4b0a22039445e81f31e3e13d2536c53510e929866ab8933141104be2f9812f19c60e1a430c9290a9e055c19f8ef7070e21840ea817a94af123c89986d714d928f64998f8493bf0ccc1c6909113bd255661984910a2124a601784911e29153e09a854f006d) (ReplayFast.packedGroup 6 0x8de137833f0b2508662da812e830f16dc097415f87b204bc32286ff0d0e02041d285b71b22057c37686eb06ae0d547bb91b101061394671415f8c8a04bc1d285b70b6a1bfc343868501020f540af823f0869057e193815f0ae60a8a0afc0a9160d04d631f8514825f0f44136835d04da04c409a812f0482057c32283d906660e4c04082eb046e061c09e814304be3d4412e89df0dc608641ad82b2846f0f640408143046d0bae341824084db04d409780810482057c32283d907263bc4341823f0b7208de7358ab30d2504d611b835d046e04bc040824107aa057c32283d906660e4c341813d028613a4494854f026a00d412e821913d2255211bc12f010209040af864507260f641ea8ef10d0608c411f826f10c104be136835d025e057c322839301021af423085b302be1914040823707261e845fd88f884db057c3228393028e3bc2097c147010209040af864506660e4c1ec8ef1046208fc7e9812f09ca444c740826f0faa3f0a097c15f0c8a0e4c7788231047e3f4c04086bd08c2086c11b83d9066604bc75e854e825f43940ab819f039609b4097425b9d6e2d22120c15f06460f5412d821b04820cda12dc68902be191412d832307b20ccc1c9808107aa0ce4753813d02860bac1ca803685d7097431d82eb04320a3c1add0110d550ce60af86450672096c098832307b20f5409e83650dc6196c23090470efa1d7c5d44339810208dc34443379efa29d2191c68902be096c0a380810c8a0ccc1c983d907aa090478c86372326118423f8b0f0dca23f40988f3484b7057c19b864482bf0f6412d83a306720ccc383808102be051c20f8ea70d4a0d741ad813d0286139c4948323006e097449c441f8746057c19c870704b6020434e8147066639f41ad813d02860d7420f44e78e0e315a20fc707066624a402acd4b00aa00dc0dac8bd036a1f4202ac03504ba015410c435b8d06057a12dc3a306720ccc383808102be3bc43418231047e096c34e8ea70ff6191c494893684b70ce41d18ef1047e057c3418707163a1a7412d85b906662ac4040425b8d061c1c19983d500361cc42d9825b0122236c47f87871f990ce619c835b0b7105c667f83d502e2336400d435b810208dc1d1815f028e1a7435e846107aa2fec45643398102057c1d185610b661a0c19c85f919963c7c3b6835f03e608fc1ad869286731a0c2d9856106721db41ab869d0e36379c3e843398ac227dc20f8e5f1b4241b419c8033004619d4336441f8d0616cc2b0841f0066113c28a906d19ba19b220fccdb06731a9427a415f87b2057c1d18707083e0ce4098814709ce236c7fc88cc89cf04f40408ea7151e0ccc4908036883f0ce40a3815f0e0e04f41b2868884bf3de412f4365951e0ccc1ea824106ca1fbc1cac80110da3464482436590d2196a19cc15f066f0ccc6d98688862b306400d425f96f22e1481a8b8e830f0364535417195aa0c545de415f8d12020411b83d50482057c0a1813d02e2196c78a87ee82e311840c381710262346455f8ff9156d061e5e88fe1175105c64ac8fe112c5057e04082411b66371437686e70dd60cdc19c847f090e378461441299f121aea040c3d1010103667fc8a7281030e8c06c808102be1c0c3428129066605c40c3825f046208fc2db8eb1126620e449b425f82520e8c06c808102be1c0c1998171030e0f544ef825d04c22a3c0b18a610715061e040870306660f547788231047e09bc1ca838d0dde1f548804171874603640af81290fae0d7404087030d0e0ccc1ec83d513be09840c886e91412058c1c5415f81b204a41d1808107b20f5454780b102e2061c1b685bd027a107c0af821b04623a9412f919704de0e520afc41f0b7a04f40988171074603640408129030e0db4547833307aa057c12e826114c20d941c587d5220224dc37788cd0aea16621b2c26104ba1b941b28f13006e139c360415f87460364040812902e2061c34485bd07aa277c37283651e261d341c387d502be05642e9828f0a660c8a3a6c2fd1411107e1d180d9010204a40b8818707aa107c3a647e58946410a3a6c5bd027a0e8c06c8081025205c40c38a8f07aa0ccc27486888d57057c1c345bd87460364040812902e2061c1ea841f1de10e564998d57148d097e22a8f7b04bd061e5478333048236cc09e87e50b7a061a0b8c129074603640408333028e05c46d980d2859f2de45cf84a31605097e5b2897717922ffc4ae8b33013e128c69e425b86663bc41188241047e1ab2094c0d904b61a1c09480ea84b71d3412d824102520b3a12dc12901b2096c12f8bfb0d55096e1d180d901021d3409483d910920e54098825b08c2196c5478c4484b73de412d8e1e8e9b051c1ca425f8d561d3421e825f08de2d9c5b48c2116ad097e21e825e8e9b2db45a4881d18150e561d180d901020ccc1ec8ef119220e54381826f071a1f5457a89e0872b04a41d180d901023bc41208395059f086c167836d9cfe0db21cac3a301b202040948ef107b22124120823f0462086c00c8461059f3dec35541298fae0d741d180d901020e541d180d901021f5c1ec82cf0d0e1c0c4ef8191027a04a2167c3a301b202041ec874d059e1f5c09883d50666227c484813d026a251c01b8e81117a1bc412f8e7f1e69251e0bb808104ba1b3c14749098746036404083d90e9a1a2244fc90910a2)) (q (ReplayFast.packedGroup 6 0x10403c887101e23aa23d0c1cf03a2234a31dc8c115da18ea3cbc8bd18ed1e2600f8ed48f0f033c78047819aaa308c25f8d528efb318473c84c11ce91de66aa8c23098235623b6c06500d632e23afcb1d13c11d3e63a82311a3901b61b08c3d1b52371c0368d7c8e9b14bc35f474b8062007c12446fd9e12149c787463b8a6e189211ac63b046a196a360c23b05b51af6251899e8d5b18dc47d823e85d71c1c32a82ea8d570c3c22a84b708ae1742349cb3b12f230245b383071c8919d610d80c48ce7064459f8f4c8cdb015c33a46578a8a35d2322c4831b1a3c8415981450c89192e33c81ac874706442f941ad8c6e120c6e48d8d048606b400c83a3123d191627086708c0f181c4e7460b88fe121c320460782762e62301c5611121180609d8ba48bef04ec5cf45ef827625622dec60b0ad109a60038269058236fa2ccc18d1381137e0c690fe8433034426f82188b2700340c89049051d1626203858915d2050a18ec87b15d6101c7e3831d0c0d1176230845c8b13180c43d45738f8e3b12244c33d091115462fb84dd10e90c7618e8e50841b0cf412e820d042e44621c7c057071d153e10d864e89e7118c6dd851687131c1c1c444e9965a290a273c5870745124e6638bf9176a2d12244c22f1da5096e12d8c0a886b117421a845d118a12244a5846f1285117622e883512f11226112864b1346212c4cf44759eaa303a22ed123106a274221acb3b08de2d9a20fc40715d624fc06e806e881b016c12442658e121904865838b04ca2a5a1d2c563014a0c647ea406181060182053c63f01ca27e40528fd480c3029c0a2848500c10e8e23e84e31c990e5616885168727365c4cd4389881e1ae21bdc09521750d9e853909c86cb014c248436389c600da1afc35f1cf637e21afc1bf038638ea079c0fb01e632f2156c56109ca0ab21aec58523150d6e1ee806e86ab24fc0a143398aa227f219bc1090ad9004e1b38012866714d422e409381262bba08dc06702350c9e021905c864b18dc86a40b9809202e2176c0f905d9004e17480128647376c63b43158dae307a189c0ef0e950bae24484810c822b92159c91f1e410a8e0718ffe852f39247f2426d84e6030a135c399051e0dec0c1425f83ea393a12bc1ed03e2061a120c4e504d62fac29d80e110e908fe2728257054e00dc49985d71dbe04ac2f7423783de1892118d08b1c4d08b617184250f2d0866297915884032e745bb84a3160107665ea8a73140e287a0dad06d1765057e367815e830f464c0a14149882a05220b8c4130e4505863c490530401057e36681110e4d051e106825882871ac435780e48283132c103413d827a287c37c8a34827b1bec37e8bcc82731034116412f92c6027c5ab40d597e6079c56a40d382fe3c7a04ec5dd0b8101de06f831280870f440214055971e11d45ae404380aa19fc02a83d5074601dc04e812f008616e402a858521e21e0204ec3d907aa034c09e809d115a13cc36d89da81a7010c0a38f2108c20f541d183d921e2027406a80d31a820d7c10d86531159035602183a300aa19f40a04043874601541ea804300ef19141998263194a38540ac90ac8087010c09785b88087010c547833307b204bc1d18055028e3bc433e82310fe6124c6c8884880870f6402183d5027a02740b884f280870e8c0a383d907aa015409786a30086024c04880c901aa01dc43687870285010e1d1812f028e04f404e89db00aa1a8c09c8d41186615a47c780428273051c1d18589025e02741ec80550e0a0f541af86ef047e0d8c1518b1d0272341489987af0c0e14b458d413d8d520152097c3a300aa0f5409783330e12098c1c4813d151e0cfc03889df1aae08c4499880680e3441c03886a9184904f61ea8055025e1c2419983a304c60e2465281d9215a01540af867d0279057e02a812f04c60e8c1998ca50e120e241ea85b30d521acc4cb8a8f0cf20f644968ad510da29245648add02be395c554413d825e0e8c1ec80550e120ccc1318ca507120f542d9833f0d5239f43598997151e068c33c813d02be03244008851120223944828161031a0a5c1838e6482bf07643a7863f03e60904312413d909202c4403858f08a20db400d87791a3204f44bb412f825e015432283d907aa19e438283a30b66057c6658ba7220e17e4753802b0f661ebc0ea91110b1a164c1af81771d9d057e354815f125a27cc5248ac919be2b720afc6a9115a313c0af81871106006a0c3cf5721de2f9a0afc31514e5050e1928d94825f0f641ea80550c8a1aa40a186b30e0a04ba0a1c3d500aa19143548c410b66027483d87e9003504f636288810a8e2da2097c5f9019640843d9409d8cf201561e880548103152c8d14055830e057c09783a5013a0f6438183331cfa1a1c342808102860864547813d02c60e3412e826f1b2201547538036828704bc1d287030d0e0ccc1ec868501023bc4118823f1b221ab46a581b5046d02760af812f0d0a02041ea86450d0e1bfc49d818704be3a9c04e860305660f641368a8702862c940678fbd13c50ace0978685046208fc49986470ce509b609783a50c8a061c04083d502be1a1c12f809d1d4e0d7c32b860084bf27ec49d42418c3a352c12088bd0a2109067e7861d112d057e040815f07b23b1c097870306660e943428219151e0c9c78a82371de204f40b18e370a9d) (q (ReplayFast.packedGroup 6 0x648968c9904620b3c003813b0d7a26e2028c679047a04d416d819102d60a3c089806d0cb60f4c1bd847f0d06083c18882f504820a9c1528051014e07bc31285090ebe2faa17ac31905ea1aea18cc72301d50c4633c823d05b605ac147837b0cb611fc18882410bf203aa188c3a50e7e0f4c87481d10622167c4f04311842e01444f0420f82260e9433c823d026a0b6c0c8816b051e01b432d837b0d0a1a0c385820f03de0c42107c2db06f6083c188c2f701c9083e03a84611ea614f426486c502990646089823d026a0b6c036867907a60dec341839d074a064413c817d02da05dc1c3887d13c106461ce828f041e16941aa8bea822708f47748c5480db08f409a8ee90d0a01b42dc83d301c2038c1bd863f0aa210ba040c3d3133e2c0c61c8a5c80db08f432d850f026a0b4c774832501c219e471783d308fe23ec34286830b72154429d862503be05f40bf817502d20a3c12580eb0a760f4c070819f01c60f5c1bd804306be02041ee84170e3a0644089806d0852443a15bc8eb13ad020607583d307ae459c378870700320adc04082cb8c5e198215bcf5d196a3d847188f231ce23d8c79f80f51611090e35f81870d7504d618886830cf204d4165800c846f3f940c14135847a08dc18c83111dd21a1434186790486061c59380d70b720b5c09a4243846e0c44341867901c21aec1658206846f0c641398289047a196c188847f1dd223ec34286830cf2025c28483d305960adc0068143066e090c1a8871b046e16e2121d0410536090a1a8c0471ea616e219bc4150c8230d215bc6830cf214d459342438c4a16e2040cadd14720f7c5444019856e2a141e9897900322e7c02189d1199a2ffc0408ad90d060cda00cc08115b225e400c830718120e8c02189d11c7a37da00cc04313a225e40408ad900322ffc71e8cac80330d445b3804313a223fc2418d8d080a086c1218e43003110161a88dc916cd0d46021897901022b6427b8c131c7a2ffc3418692856f020456c8351146a0f7c15b8feb17e90ade0408ad906a228d415b8c0b008627448388185031a2f942fc837318722e7a1a8c081080a0d445fa82b718162b64218cfeb07ba433c6384405808627442028bff1c7a41aa202c68312f2020456c83379a32302215bc337056d0d461a885b3173d0d4602189d118720f4c54243378102247456c4199833221e2040c3d7086202041e78a85066e28d4021845d17fe10f45fa8351181610145f2818d210e2f3222ec68301011016202869d180d0d4650389e717c9020621e8bf51812020422c8b66810310f42188bf5066e28d42998bff008627441948e3d181211741a881311e422f345f28081167514ce218843d17ea23fc1e78a85179a191481a8be4887b16cc218cbcd008627445cf85f71ff110164e883290b0a18ac71e8d2e866f010c1eb89d1066e2ffc71e83cf20d62a120a0c2910282171219bc1ad079e2a14603833707ae10145ff83990d0603ac5758b2719da11040b48c58880b20fc4bc43a38d062ffa19bc40718160f7421e8714863b1a3c36e834e856f010c4e842ad818a201a155c659091509b609d8a1484d3173487e425f8b3a124212bc269115d084e2dd8604835b0f5c342805707321a0c33c825704260cf476e82ab0c6e464c12f874d04da06b42dc426d8c0a230212fc8a90ae616e212bd19300ae0e6418e82570b11084e1cc86830cf218dc1e786731e9a100c17881690881064601b86411c6d015e02183cf0b6e0f5c02b9193022321448aa906b104d015e0fa83d703221014201840707320f3c02b825f042616cc312853b0c1e0a6c042811104da1a0c1c882ad192245b4135426d9cde1afc8248ece842714bc07280850ace2cb41098ece80af07d40c884050806101c1cc825f04da0dfc1c2838302ae0adc312816d0a66183c2e4828f01ca059c02b8110856f09b40c88385080a097c0fa839906fe22f40ab8383079e1f5402183d70b6e100c2af85290c7e16a419b84ed051e0adc57b843f13c109b60c8840504be07d41cc83d70806101c02183cf04da14a431f885b010a159c0c185b31e72218c84d84ed0ba61ba47d083a284db1894299860f01ca1394042811122da060a12fc43103230e641eb81f504be0c84136841f0322056406e88c3804a14ec312426d812a025c136869883230e641e78c591dca339c0c848c18bea124c7ba45ef8bde243a0a6c14d168916b60f288c2829b227c7058b47029a16dc83b8b28829b1a145988e0b168e053450183eb153e0f544ce85ad191a25022d6ce0b168e053450183eb11ad05361ee88c114b60cec38183a10b6e0e2c594889f1c162d1c2f186f5029a16d458085770b5923067058b4707ca2a7c1ea899d0b6a230246bc3d7153d230661c8b00913f2304589889f0d0a2c2a44fc89f0c92006c58a8d0b11ae293c47283e50e292396549889f161a231411283d71269235e5898687079e2a4c5888d1907a624d2460c043132122b61cf8c7e913f19fc58948979de6261a448ccd100f121a61a183cc90c301ac04785232099212e1708ec0909332ec65f85bf18c120e610480430491201e33c80ea8ff708943fd48018d8a372c34646ad843641aa120c8d708fe19e431b86ad04811fee02189808fe703b48bf47ef8a3a13e478d43c7878e3e523f4c7a304991f5e81887ab0b4e149c56088f08f8f) (ReplayFast.packedGroup 6 0x5e06680cf01a206447868f0f0c263a8421d8d31002e3c2c06080171e16033406780d103223c343098ea1087634c40858eff004e0ae416082bd1db233cc77d4027819a033c06881911e1a184c750843b1a620414649832521f1005e0c88f0d0c263a840858eff019a033c068843b1a6204146498521064a112c27d8017235e1d1c3a1904b0f4642f42ee84d6802f064478684fb064a033c15c82c1057a3b6477d8e530d161364005c0a70f75000e78780271e12000c69880171d4204140d1800b1e15068e0828c93007606447868521064a2274060c10b1dfe041464981911e1a148419280d109ee13fc1768f071df6113c277868b0182029c3c540c1857a0b7c035829f1e9e07ec76c8847014e1fcc0e181c71cba049470e4017811201ac0c88f0d0a420c9407380d1037a030400b904d211a1efc00890510aa6324c27b84fb09fe041c7858f071dfe014c15240c183223c3429083250182324c0838eff05c60b7c7828efb05a21f0c3e0904b0f721d141048f0b089613ec85e879d09ae169c72e85bb1c3a0f240d1420983223c3417687d91db2082414083c9041d0bb627b84ff1c1a113c78342d1864a064478680e70aa6156427b84fb0d860d6478540c1837a06447868521064a039c06880110f861f2c2a984f709f613fc7858f07089e34ec70685bb203643842f8402d8b7634ea008c325014d000e0138f091e1e000c78580fd192606447868f0f064a00b40088f06805b14840208e3280233c2c04780ff1d4206f40808eff01fa324c03581911e1a0c9406880cf00223bec16f873505da19743618b2d0d76081c00d401180b23c2c07f8ea102023bfc07e81911e1a004401682d10cb220e2016cc9301823b62008c1bd00d606447868521064a039c39b873d0e8200b43b887930ab20c0c0f5400381fe3a840de81011dfe01ac0c88f0d0a420c9407380030e6e1d0483087ab0f2645fc19b85531df6110c27b8e0c800703fc75081bd02023bfc03581911e1a148419280e70006154c2ac84f70d860d6477d82df22fe0044825833686b338342d28669117900460808eff00d6039c0688011088a4234783905100b20a9219bc32503223c340808eff0a42039c2a984f71136156436180ff1d4206f407e8c9301a2033425687cf0b4e197470e85a5165a3bec3888e910f1a17c42dd8e9f09da1bbc019870702b5000e07f8ea101fa324c0c88f0d064a039c00181011dfe0b7c77d8697066e0b4c3ac433781fa324c0c88f0d0a1a0d62013cf0f066e009c189c4631e15029e8308e22804f06447868521064a0c4c3e187c120c21ee40138eff0202041c0538d30804f064478682e305be3c1477d802723323c1a013c24d0b7616fc0138e5c86b321c47834313864a064478680e70aa613e4189433783223c3478780011a6203f407f8c93066e118c785807f0fde3c1a19bcc931d420644786832501ce000e03287c30f7e418400b800300f100060c88f0d1e1e148419280011d420414649803b113a13fc189c07f1e0d002e649803b03223c34290832522f5000604481911e1a3c3c2908325019e0cdc3d1801700ca00040058c93020e3bfc2318f0b09f60c4c26c82b905820af43458ed91ca63bea19bc32503223c3407380d10f7e154c27f833686a336d41208f0a864b02f41924337a1d63c1a192c191040a39b218cd08d062306e417ac16d1c390a9e34b8d9f08b6199472a42a5889e3834277848f1df61a2c32c8f4f1db1081607e8d31020a3a840eec17700d9064608181091a62324c7138109021a3a840818d31021e3bfc07380d1019e1cdc39c90610f461d140c881dd035636d41528f0f054e3b6c78386cd0cd6081422a86bb08863c2c34584fd0a4a1362153cc9300ca00ec04480870dfa168402e87610fe63c1477d82a71db21f6427b81a71fbe429472e42a78556196427b883905720282152cc930076187405e808700ba1b342b484f70fb2028476c82b9057a196441c8efa8483069c72e811f06b106460868ea1020634c40d58db5017a06420eec1bd03763c3c0ee8f0483233c240848c9300ca043475081031a62043c77f81910a461bf4785861d0696083e0d38e5c83231cdc04487611e0a077478781358fae04760b18e1c814f388c649406d835636d2028c3d300a208f46e486270d0a19e40218081003201b408e86f90cbd01b600c84a30239014611e8051014a04d4774806d06f61a1405385b902fa05fc0f7828f05f6039208eca7302272de461c89b8814f08f432d86850cf23ba402180a700ea006423080810226128c26340a7847a196c09a86850cf20064028850f0a1a0b4c7748e2f08fe23ec02180a71d12234408e817908c202046f7877d0116044c2518f431e4a3dbc7738e3505be12947978cb8814f08f432d86850cf20144287850d1dd20f4c23080a70b7218942ed81910032010c0408ff7022506462ba85d719f5044e0c88b78814f16e43ea862521d217ec1dd8f1f1cee060c377839d0e150146036823d0cb619e409a8e2f06f611fc77486850d06010c27b82db02260144146817902fe083c12080a7054a142430e85d10dca0bd2152c51519ea1892107c05100861a1411e865b051a05fc0bc86791c5e0f4c77484f7041e43a4053420f80a208f432d86790d0a044c0bf84611dd2189429e8cfb0b2a2c0c16784c4832340044dc40a78572)))) (q (q (ReplayFast.packedGroup 6 0x324c698804110e213fc07ed11d0e71029e27f87571a61016e000805b0b4236b47318f091e1e05dc043889f0b4e047202dc4f700b5028633d916080b7168478381771926164400081751d42016c043852b1d16458202dc0f1008201e439c8777112611e47848443048d00463338e2e801f13dc245400d82d23872001c0c11b6900060088d3101fa324c03281011dfe0034787800f1d4206f40c88f0d0c2600042908003064a039c06680a11df6016c15c909f045a1cdc39e87411e0a1dc43c983c703d61f8c72e83031b4d028603281bd0a4245fc830909e80b7004469880fd192601940808eff001a3c3c0078ea1037a064478686130a42000c37586e70dda039c0678215055e46cc1e28e5d1e0a022c212901e802300446da800f1d42000406681a7014d004600781ab1d41003e06880cd019e10ec0858d311dfe003c6da80110412009e0d48e5c802300443a380cd019e034421d8d31020a324c01d800103223c3407384b3235e02847838f0b09ee34ea008c0cd019e034421d8d31020a0044649400f8002003478787651cba070c001800f0416033406780d1087634c40448105192600ec0858eff03223c340068f0f0a420c947118eaf0e720b8c16f87451e0a3bec6cf83c5055e1a5c15c91af1e15003e06680cf01a210ec6988089020a324c01d810b1dfe0644786800d1e1e148419280e71db2388c75782c10e720b7c3a28efb235e02841768f0a8003003400186ed0b76174c0c88f0d001a3c3c2908003019a04ac5af819b1e0a0f2c0e48efb000234c407e810101fe324c77f8ea11d22184c212877110fd00060018b5f1e0a04ac066819b07963bec0068f0f03920644786852101ce000477f81071926019400891be8003000c09580cd03360f2c77d808d16be3c1480d800d1e1e07240c88f0d01ce003c64981051d42184c000842503d5003e0c88f0d001a3c3c290832500764752000c00d1e1e06f40c88f0d0c260224290832501ce1dac3b987c90f2617c43f185530e221b0c27d8f171e161a5c80d80010f4e01ac784400d801e3c1c192819100b6077464987c70e7a1dc40018ea10346039c0068d3102023bfc0138fdb0c2207ac2128faf1e09009e0068d3100b6003c78381dd004e0c940c88c930f8e1cdc3d18f0d0b760934189400d801e3c1c192819100b6077464987c70e6e1e8c75080031e1a03340d3800d1cba3c2c095819d0b7609320eec05b1d4203f40ee8d30801f016c750800f1926014c07e8d31000603340d381ab1cba36d43a885a111a1068e0dd81b91e0a361c70e400d83560032060c1a51cb9003e02d8ea104d238740dc807500ca000c0c88f0d01ce370c784851f0346040477f80c120c245fc77d8215040a023c0458f0b1cba04ac0074205800601d402d8ea11b863c240d181011dfe01941348e1d03720644786851f01ce0304830917f1df61bb41028f051b3e226409590a4840b01d402d8ea11b863c240d181011dfe0644786851f00ca1d8439b820484d301d4032805b1d42000c19281911e1a039c0668d87024e056c782833d02c636d401e8dc300f23c2439b851f034604040078eff04833c2c047876080b7016c78380c901a2033c2a18eff019a10ec69881051926000c37386ed064a06447868e230e6e419c12084f709f63c2c22782691b56397434581a91b6a048402e80371262085476c8f4f1df509061928e230e721d1400186e70dda033c06490f90fb20ae415e82091db23bec72e820b00be0c9c15781a90686120419a909b1b69016e06480d1019e150c77f80cd087634c40828c9300061b9c376832503223c3407384ff0482397487c81a905720b046da8ed90242016c4988327088619248924241819a033c068843b1a62064478684ff0192150c77f8105192608243e687430f46187c7ed834b0b760902104c0030dd61b9c37680cf05720af41044241849a3c2a104d1b31df5081664980c1864a427a053c7671cb9005e0d28db480070814001400d848236d2001c0c11a62005c78480031926068c00681911e1a147c2ed832501ce388c3a087930c2e154a006c0c1192634c419280a709ee000c0608d3103223c3427d8f0b09fe3c1c89380d1002e3c240d18ea1064a1f0c006854921ea1a740a6400d89ee030469881911e1a000c27d8f0b22e6005c784851f064a039c06785590d86226c17686650dde1c6c00641a39a62324c0c88f0d0a3e0c9407380110f761f0c0d18f070412154c0d384f709f639748a68f0a8413064478686111fb616ec10484fb1e1617341074209819a06ac74283508347388c39c87770e6e1eac01d84ff1be606ac7fc889281830c9407e80ff19263a8484f81911e1a000c00b8f090a3e0c9407387370e821e4c0d185590c2203fc75081011dfe0644786851f00d60c940608f050e422bea0d1c7ab0006005c07e80ff004e3c1c75081011dfe324c0c88f0d1e12147c03583250d86030478284b50cba1994858859d1e8a3c2a060c3dd084a1d842208858804f03fc75080fd192606447868f090a3e01ac19280e701a2033c0208d3500f2197439b874120c21e8c3c980270d8612d435d8f050d1606ec8df8e591df61a5c785402783223c3407f8ea102023bfc28f806b064a039c6dc85591e1618441a58e5d011606dc3b0917f1e0a0a9c77d401780060344337830e8007000c00b80bd1e11) (ReplayFast.packedGroup 6 0x19740028db50096000c78582dd0a761aec35f868b00361924776405b9e0e000c78580051b6a184430e8f0d0022016c64940a780063c2c0068f090896148c3d6904b0f86009c308861d1e1a03e427c8552804f1ddc3dc80051b6a012c0018f0b000200ec786852d0ad613dc01384d680771ddc3dc84f9049a009e23d85bb0c92006c302400d8002003401d830f0cfe009a015caf10c09009e29b8fd908ae00146e185a30b71003629b861d0ae219f41874003800634c4006806d1d41000e0e9800d1d4200146da80c10002000c2e687df039a43a2001c0030a163c340558f07097a147c0068ea101f213dc78786130aa61f0c053904b1926041c6f940038a6a000c0068ea1012e00146da800101fa069472e85cd0c1e050c2784003801a3a840018f0d01563c1c0028db500023c3c30981a506ee02bc72e8c93098621c439b8027033a3c22013cf0d015600ac7834003801a3a842318002801b009c698800d0a52142c551400d9e1a00340e940ed8b7613d2006c00d0a3e03b40558f0702fa324c43887372062418407a8065000223c4787861f06960fec72e82dd011606fc82640ed800a36d408a800c804f00146da8027011200146da81691c3a04540c98f0f038e04843a982dd08c63c2437e85a71f0e03a40768c93040b0a2c77f412182d238740c98f0f000a36d408a80ab1e0e3c3409081d388c63c22090c4bd0a3e03be47885a70ec61ed471640ab800a36d40558d3108c63c240908f0d01de06ac0d48ea11cba05f46498e6d11221cdc0b48e1d0fae064c787412188c614a409040ab80b2000428680aa839b007c41740a1800a36d40e681d301410776866807883431a1c2dc41218a12000c5518ea0800714a40008003192615ac09083771a61000e0018f09000a36d403a81350e6e06ac69890b91bd216a42e680871e1e06763eb8e1d03230f4c3ea4135800a461c6da4003800a000a091c1ab1a61048603686231d4101b6002806c823f000404a80051b6a22342978ea110fa0302004c0051b6a00040d58425045a34c40f582b9001209043b5411d9e1a0a2c77f80fb050a014c01d8f090a3e184444f81071e1e14ec08e865d0cf2122c24884f70886154c7db84ae823b184428f8ed91dfe04743618001096a3c1408f82f70e7e17fc35f411f9dfe03ec76c80430a3e01ac77d81ff0576047c2a984f709161a140408942823f023417187c10f8a1efc82887990f4e420c1f1830a823b03ec00085590f8a1e640b780fd0e7e3bea083c5a705e900ee03f803a81fb00146da81d103ae02860608ea080773c1c3088f0d007600ac0be8c9280773c1c3088f0d1d4200ec23180051b6a016e0d591ab1a6100ee649802b8626004643890a70fdd001601d80a1000a3c1c2d0844d09e61232002c011000a05dc64980a11a62184402d8f0d0c4618747508f0f037a03f47858525088e13f40d38e5d023a21fc01581070f7500ae2118f0b09ae16ec3b381d51e0a10940158efe823b1dbc083d0611c4d016e01d81771926016c28e83128023004478580fd88c600ea008c0fd1e1a05dc649803b0a3a016c78385a1002103f600280a11a6200ec3118ea107a6069c72e8463048e047c22b88e88143000400281771926401c3ab80a11db200fc07e8f0d0c4618742858ea11e1e3c2c16b82d301e206f4292808f1dfe3bec16f909681fb00043ab803b0a7a03f42d08ce881fb14f40008757007633a401d8011802203f2050c001054100ee002817719261844784803b1e1a39b428f80f500b63c1c2d0810709ee154c05087c2820f016c78380f5000a18440008d69091a34c42278e231e161d0427d91b480773c2400281770c4618747508f0f020e3c1c02e8de90b4234c40b18e1d0b4e00ec2468fdf20fe364c017831507a206841074107800a188c750861d1e1e05dc64980f11e1212fc0208079026a1cda02dc0050c22016c43890a71e35029e07c8366814340cc649405b800213dc0534005800a05d4750400582ee016c0028f07024604740838087024202847864123800a3c1c00084f70eae34c427f81231e19047644f80051e0e0644222811c832305dc64980051e0e010407880790e721ddc0988ff908f1048e00084f709fa373c3c3885b1e15016e02d85b8824300147838001020e021c7d68f0c800b0484002805b000216e434090c48243016c2dc812300ba39a43868fe306ae052a002c19109ee016c0ba8ea102c638740dc8177192616e40908f091e1a39b400285a71e1e0674734801b08a2113c42e85d703ae070e29d860c833b3c24786851f01e216e434086590cee1c3476c91530e6e41843d1819d1e163d141a5820f1a61067622588611d0a136416e85bb0d1612848b3419182ee016c2dc812108c204c424581911e1a39b4340859b14a9064634085688077324c2878d310a123c2c291844b09ee00ec2588e2703721cdc81887a302a6136437d82ca8077324c074803b0e75048e02d87890b721c3432a8e488243017402d900f01fa38bc31a8e490e0216e2008c1230242004207ec0431d11016e02d84f701f9016e02d8f0d0b423c1c083859102ee324c02088710e721ddc4498479023b3c242238312820f130c0bb8c9281fb1684783805b1e1a16440838f0902ee118c6498f0b0986010443884f9088e03f2083c5a11e0e016c7868591000212f422281770eae)) (q (ReplayFast.packedGroup 6 0x1394270804f08b60f0433e805b0dde085c323405b80961394027867d0e36014e26e84e521c5013e1e8891680970f4c02586cd22b1012e1e185d70b0a1b941e085650fa100ee57081e717f9009e2e785e6802f00d40118248802300444a8801707ae2ab200bc423002e2e3c01d8b8b0086009c4d340178cfe2e3a008c043134e2e3c008804f14c9004600883cf155900465c78011141e010c4d38c8d00750046211804b14ca2e3c00b8b8d060e010c4d3842707ba22b45c580110075012e5c7804b009f41ac112803a8097010c4d3403b8d0a2e22013c011171a005e3438b8e80232ab46fb8835044a25444e98011002e0f4c5324017844e088431488b9117641e457c846702661ca43bf8ec116e21be453840119bee0894886801114ca0f7c89b81a5085100461e98950801737dc1c9400982e21eba002c5f905fa1c8a001c32b110d00060018f0d0016013c7ec84570972012c0048ea1000a000431185710b46009a001c0031e16012c7838447000a36d400b8c93007a03d42618871002213e489287370e72184432487a30076006c126879b1e1d013e0258f07002e324c00580031e1614ac29b8f0d1e1e130c4388011113e1cdc2ee87e8809701fc005c0091d4205a400b800a801b14ec3908e9c8017387478480031e1600146da8c93007a002c006804f21790036004804b1d41002e02d8c93001a387478480091d42169c787800b009702cc736400b80123a8430f81d1000a36d401e80031e163c240058f0d01ea01e439b87a300a63a12005cf0900123a840018f0b04aa012c2dd850f1d0a002c698405b800a36d4649803d001a387408a80031e163c2429180091d423c1c04380ef1e1e187c02d8f0d04aa16ec74287bb20c201f202dc0091d4207440018f0b10e21cdc3d1824d00a716ec6e6404b80123a84000804a809f1ec43da8fd70e8202d40a84017801205f4750400d801a3c3427b801680971884731401780123a8431186cd0ad1003627b80031e16002475084fb09f234c46d78f06801300040368d31002e3c1c00484f71ad10026004806700ca38740b68c92801300240068f0d01f2000c7858525037a023c0028db50096413481d81a51cba014c0278e1c80a700040368d31002e3c1c02c81910151012e00b8f070096387402d807f001a3c24029816d1cd9014e0018f0b08964184825800d1e1a03e40028db501b6014c74a8c9280b700340368d31002e3c1c02c809100123c3430980f9037a176c0018f0b000a36d4000876f0f8607ac7e281a5060602a472e8eff059a0b540928c31062a415c2e8404b801a01b469880171e0e0024786861301f206f40258eff009e40ec3b781eb00e6406c213404f800a36d408a80171e0e013c004404b800a36d408a80171e0e00240068f0d0c2603e40018f0b0a4a012c2ab87c32076013e478807f1e11012e0028db5022a005c7838009001a3c3430980f9037a0c0c0f5807f0ede3c2481d88f0802f00340368d3100123c3430980031e1600446498461235500360028db5018200146da81ab1a62003407880f719263bfc16b906c801b013c70e816d002e00146da800d1e0e012c0018f0b001214940de85db011e324c032904d20c230c403c85d1010e162c123404f802e00146da80031e16002429281bd011e000408a81ab1f0e34c42d38f09048e00cc0118457105e23a2013c67b0b71005e0278c93004e00040298f09048e0b74295802f01ca005c72e806d03aa34c478282e32036463c77f4053820e0022027c075001a013c0298086809f003403a82dd000a3c1c00481df0002013c784852b048e00bc07280a10305013e0028db5009602dc03c873705ba000c7858525000234d43eb865d1c3a013c77f80a10a5e1b443a682430035009e05b80051b6a0034783804b00063c2c0138c9300a63c2404381dc80a714ac33584b8804f009c70e8205009f000417182df1e0a3bec04a807a804f02fc16e80031e1600347838447000a36d402580090a4a06f404781151a2a37943ad87b9004e324c0368d31009e014c77f404f809e07ec0018f0b04fa3b640ff8efb059a42a415884f70d161362029c2e305be3c1408f8efa804f3f5c39e8134802f001400b400d800a36d40d58de91a61002678780031e160034784806b0a46009c0298f0d00da39b425e8d3106223c1c1458eff00120da4782400981f2000c785808f0012152c3f087610f21014e78780010a5a18744064027800a36d47878053192600f407880790e6e0034784806d1a62009c70e81b901fa016a013cf0f004e01b469880590122227c0068f0900063c2c291844b000a36d40298c93007a03c403c87370f5612bc37c806b011e076c02d81b7034606ec72e8f05024a14c41c28fe3006e07ec84a872480b702440018f0b0a4601ac04780010f4e0b7429d80e480a7009c0028db50002014c02d806d1a62029c0d28d69015239740eb81c300a2006a053c5b30239016e0008027000a36d4296861d0ad6143c091402780b6029c01380f704563bfa013c0a70a5a000c785800d1e12148c2258f0700b6009c39c80051b6a012c035808f000201e46498311211a0b74055809101ca03f60eb80c081570004053852d0006016c28b856a814f000c785800d1e12148c2258f0700b6009c3e08739014e12bc03581df011e3c343e380f909f236e464983190d86) (q (ReplayFast.packedGroup 6 0x646230808f0112023436988f71906120c4554187830e010c2da8813101620c4410869d0d02266c441881a830f022c04483cf0b6a1dd47468840830323cc021807f0b6a022c044817b9d1a00420b8d005088105562018a9482a3168424540b5816a267a050c0a100fd051e55481e716b904d62cc8984824b025c1b141239e863d742128eba8243033c847411f8cb2229201ac4b7097200d4143401f803e008c2779196808f136c023411d85160a241bc41078086275a07ec05f064d03be87f81a520f1036e2f18ffc81a71a1405440cb8d060ab2060c45104bd02fe8d2824481771e2474140b581521a1405a8683029a0f4c4a183cf1a322a8205ac685016a297405bc32b0b66281205acb49165602ae6b5889e81532ccc59a85b7113e35ac59140a795c6227a049c3d300e101fe4ca89b3138e16d403f8c190021020636d801080ff1a144e140799d4e08fa03bc225060e0b1c1a981ab187d01c653f868514fe294c53e85b500223064537402598220f9456f4005800a332c0498077014e01fc00285f90f661acc3829107004a01e41e980bb00e23c7c3d781d50baa142c4f04079814e001435a85f90f661acc88380db082218fc03c4025814e332c03f80250086001435a85f90d521ecc3828077220e05fc06981810c7618fc20881d50baa142c2aa83db1b160202053c0050d6617e435480cb0f661c146128077014d01fe002867900fd024e2c2866480ff01fc2fc80050f661c1403b80930baa029e0ea80aa812700140ba8f1f003605e40bb910700ee1aa402186b50e0a1a8c23191850aaa024c37685cf0f2e13dc31f841107b60ae47e88781034e08c463040938086001435a85f90d521ecc883911103aa18fc05a407f80e2001203cc0bb1e3d009633f80058b6e01fc78f852f000a037c01280a92281009603f86cd1e3d001603f8f1f220e01e4883807f1e3e024c2d980770bf2030400286e50e0e174488885310d12009402180bf0b4a060c141865b230a14f4230850905b6029c16d8007025e3f8464e40058182332c883807f1e3e009404985b3008614bc29e80770bf21c8c00280e5020602dc20b8c7907a61a24377858b077a305c05382571232243c4818958816f01fc78f91070a5e00140728103016e17e40608ccb004a31cc43a85a509d603bc16d86ef0b1a08ea077c5f918e6036e021807707b5030603f8f1f0a5e1b8c11480b6817f0a1408481550cb502b648c8c3b1259024e2db804301260d242fc869d22d616cc83f843f1d65024e03f8f1f012617e42ad804302ee45ac64580a905f616cc0bc80ac816f001435d409380fe3c7c05b852f0126032a05bcf1f0bf21b942e88043016b02d463b409380fe17e4391800503aa024c35d40b58b66426a056c43f051d01fe03f91510bf231cc49f910714da02ea03fc0ad00fe073c02180770d3a17e417e8417077e24ba056c07f0bf21c8c37286a50d4e44440f988e680ff01fc21940a7a21e0adc7cc85ee80ff01fc17886830bf207bc0568535014d02b62ea85d110ea1b94694407f80ee17e403f85d50ba2072c372872301570efc3d7407f8d0614d403f80a78d7607cc0f7818680ff14d400286b10dca444403f83d3097600cc02884ee80ff14d406780050dca444429885f91f121ac422a86e30dce0bec17e86830b4a01fc2778d77004602b405380d302fa46a41bc913b15f9029e34190ec80ff010c03b91070bf213841ed8c79014e01fc2aa8c170cb5029e3368cdd0cb501fe88385f90a32121c18a82331afd01de0fa8f1f014e0f3c2fc80ab019a07dc03b86a900fe032a03bcf1f01560f542fc81f7191203340848077199621ec05a85b300de0e9c38e86ef0b1a22cc11b40b581563c7c2b38432815701dc05383d7130601ba054c5f90692328c35d40779e3e029c2fc91070da2043c012839700ee0d242b640a781c217e41e78a6c81434434515406580ca246204dc70f1d7502566b88e10810f1514283407f8646112203ec3cf151101ee021899e80f3159c39340738522321a036c26d1301016e37986f917a9014e31c865a809f1de43be81a91b810086491897f07ca24b2006c00d07a20f4c01084e500da094441c80171a2601ca010c00d07a20f4c341801700f2013c67a845b0cfa1a1c01085f900a6051c02d88391a2616e2029c6e7153616e2010c3d3001a0f4434180790d0e19f42ed8053068200843de910b1b41014e1e9800d07a21a0c00b8079009e33d433e845b028e014c02d402187a60f4400683410f7a442c28c853d0041013e03c83d30d0600341e880170cfa01cc54d86cd0e36013a039c07319aa144203cc00d07a60f443418017122e10e449785d10dca0efc39180730cfa013a039ccd500970e3c28b400d8d06012c006806d89ca1ccc51b84690332065c350817b0aba2222006c3cf0019013e7359158801b19f400683d30d9a145428880591566003436685150a22016404d8687009e12443c48035062a17e42dc404f8cfa0034366851108c21a1c1e880190872134c2ed804e80cb1fec518404f809e20d46138bf2809f2b744408ad480431854816400d80960f4404b84e1122e173402d804f00420d0468d800d10d1016e48b86e7079a19f4006404f8cfa31ec1e8891708b6138404b84cb0dde0cec1a1804f090a0aca027c687027a176c0d085f91a4a1c4c607404b8096) (ReplayFast.packedGroup 6 0x1a1400dc07b0502006c5a48093123a2a8200dc281003602dc5a080791656001458f889f014f15ec0a04079803602dc5a0863705020ebc0498aa1014e053444a8d491286068c22c8af311f601e20d1c0a7012605345508d491286079c00d8281163e30e47fd8b03026202fc0d140b780360a0419580931542029c0a6868b20122c0c1a7813102722bcc05b83b3165502de05b828194ba11ac0498aa1014e02d668c814c81270f544cf8093160604ec83c80b481270f5c4a183d5133e0f3c52e828707aa267c1e78a5d0656029c0a680930b0a0d3c0988ef90b662bcc22c8b2a81270a0431b83cf14ba0f544cf809307ae250c579809f050220241e78a5d163e063405383a71a1a067c8a085b309263562140c3d5133e0f3c52e8b4105022bcc1418b1f0756227a141cb4107aa267c1e78a5d06560f5c4a18585069e3b24098913c8503428409c41a388b22bca05ac3cf14b9029e021899f014e1a0c0548281128633342d98b02814f029c1e981a312862cac1418b1f0086267c5a485df016a08941a686d90e25029e341828300362d2452e80a7163d0a1e17780a8850701ec3418281128602a466689f116050a0603d83d314ba1a0c00d8b49123a0f5c550413585022e5c09a868717290a062db8b96826b04d4008426d80221a1409a4269844a0f5c4bd41359062006a028c6330c621dec0f9400380861bfc09a8003134626e41448da3133d000e09a800305120a0c46386ff008601444e689b91832267a028c0430dfe26e4371868300a207d41348fe108c209b2028c0431316010c4eb80511a32243a09ac13500060a0406284610dfe0a0c0028cfb1c420a22140c21b11be0a2209ac0030d3a3eca001c6ff0e0a1c1c1448003026a0064143801b0f4a32ca09ac04305022732001c6830dfe1c1400c8003181a18bc37f82830d06001402189d70e0a006467d8707018e28ea001c003026a0a3437f8705003201444b18d6d12850a3637f805112f504d614182890e0e010c09a8f571206266a09ac6ff0506001467d870500321c1c3788005026a0a345138dbd14150a363178028826b0014021828d1381000e14186ff00861c1c0018981026a266a146cdbd134504d600280431a32262c1e7813519de2612001c283000a1bfc383828d1eae289c0018d1913e5000e37f8707079e000c4f2428d86524024144c6ff0e0a00645bc8289174a35b4581428985121bfc02189ad051a25641418683175200145c28cfb1a32072c1e7814114d50a3637f82890d062ea40288b530fee2c0a144c283000a010c37f87070e0a1bc400c8cfb135a28546168b96850f18a43178c0085071bfc2dc4281995e266a13eca390c024432138ca81044a26120ccc7f5033234ac6a1426d8cb60a0c75a42698812102c38f8d6084bf0a34145844084af1acc35a87050ac618fc2ff87dc841f071c10742559b9216e2128c01904a200642da8b750db6227a128c685178509361d0833e849303ec29081fa848f1bcc31488c5109619820e5cab70b6e2a4412381cb1569091e3438ab6848b0d3c36f85968487120402940b98b0e1d72044c0890171090604490968237022408d423f81121e1211bc089204508ce04490d0845b02247c542298112432210bc0891029083e0448f86841702241fb420981121e9a102c089209907ee044875483e7022439741ef81121caa0f5c0890b050776044900a83b714ec3908270828306340a08e5a83af258c68c8bd083ab1be43f241d383aa075c46941d18e221a1c0e141cd83861a145ef41c3839a16d40e18b82839b16d40d081c30b6e072e418801083871b6c0d041b78b6a070c0e58043036e26944a7867f206e2e020dbc1a1183206da0e5c1c30b6a068402189bf170625ac2389122838716d41eb81a11556306455d41bf8cfe2f620dbc1a1106216dc5d741a38d06006a0d0c19d1c162c7a0cecb2117da06745f685b5177230645c3419d8d0a2f8a0ccc7f511c20afc77041978d2e31c4871419397ce2a247c18bce83232f2481a8be083031184766417b8cfa0062049c6ad1dd1023e80486df1829023633c80188117268c04f890e8113022402181810b6a064a044c089011605ec70b87f8811302240468e8f032605ec70b868711d9022e0c985b50086024c045808f032220646ce81a0832305ec04983d30322065c3ba8844832322d40c88010832f022c0478d9c830306040458089100a3a3442f417b8b6e064a049c197012605ec1e98852812705ec002809302f606041e98e17107505ee0c985b50332022c044819d008600140bd807e833b065c3ba819c8333385c0cc41a18086204a0cec043105106660c080430339065e0cb83d907a6385c0c081a0832f06040cc83d3032d068641d819d8eea20120ccc3d30326066403883d91006022c0448e8d0b6221020ccc08b011a3bf20cbc08b011a20ec72d83d91009064e0c0886b0116022470b88f30b66232c7468196830f0e847954181830216dc0c98196830306040c3819911c6023c7c988d88333010c04580890b6a066440c8e8d116906662da81918116023c6ce8f931161061e0c38191079e010c0cc807110a6210c5ad867f103d06663ba807f105235ac40b41918322065e02188248323022c04481970ffe3a3446581b1032242ca0cbc08b011a0f4c72d884e830f010c0c08187104a064e1e78775109d))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4cd832b075e07540b28add12021c1c43d8aeb080e1a0c2ed900920d62e9410d81930b0a0a541218ced003e190486542698086266c5e785b3174a18047fc41d582ca2b74021899b01aa09a40b28add00fa010c835899a810f11bc043416582ca1a8c00c868301aa2f3c0ea801a82cb059460683d31a3225ea14fc3291bc6035214ac1391b92058c1378179070d05960b28bf7000a02045e7857b000a0204544818d0086266c1958f590bb641c41da8ce11471059621881e7151243dc51c40e9852a0e641b083170642124c2b48f61051609cc13f8cbd00023bac174816501e203a475f87d31ab10a561cc827304fe33c424185b880a711fc029428d8b0a0202144c33b0ddd0a1e1ae8080850704ec5b940a58d4a001402191090c060f6c052872685033c84040426d8ba20202129c37301010736236801a81ab070c0e685b301a9074632b801a81ab2fcc5e480d51ad630120c8cc6f003503560c8825301aa2fcc0e88b6518da006a129c1d10b66010c4e68b9706da4002124cf8d0b0107460e8800501022f242bd8043139a092460a8b96849316cc0e8424787ba21bc63841d183222fcc0e880d50036091c1798c02848f064456a800d150243dc30b8429149628c20e8c08117e62f242ee82470032006c8d1867d0a96300a0c8c3cf150209b41298191079e2a0402189cd07ae25dc1248c0303a2006c2a58bc9206a020430a85850bb63b7c1b98c9f1801064602189cd032207360e68b9683230f3c0c88a8084db010c4e68c39172d0646124819104a716cc5f942498d3a19f419083d7079e257454089770086273447c8019073628c45e486f9180218bc59c8fbf19de1a44040857514a1091e5e4857b179208ce7fb801a8323300c5b281910466132c14a8ec48467010c4e687b708c2428479041fb816a3e620e8cb97008627340e6c13b11a9070e02189cc837f3dac7b385bf1ce506de0d08ff9039506b6486813b12ad068600d81a1157a2afc36d81b683431a1455f419d800a020206dcc031c52365a069c379003502de237801a816b151c00d4081810216cc05b80d3016902de2db8080816b010c04085b71381024e238801a8103020434380928103020456480930d062f8405a8a7b01b6010c6fd89c0816b010c4e08093016a2f8448e832b033a068433e8019016e2edc37c81ad0d3a2f9a0d6c88118921fc205bd055170902d63418093812602d405b8be914f2020456381e71d32073205bc1a3016b024c0408ac300e202d45eb8bdd0386391c0df40b58d0a2f72049c1ad016e02d40d680b7012602045618c43038506b604980b70102010c0e881ad131107460408329035a40240dbc5b5039506b60f38feb07ba0fac0ce81a1039a234c2a583b88127024c04089ed144606b451240b797d2020405b8ac8835b35241e9891481b70f4c4b640b797ba079c1e98c3f12d902ae19d8cea8127036c040809301560f4c49540ab81b602ac04983d312c902ae05580db012606b41e9896d0c9202da0d6c1e7033a0f4c4b689670e0610a41ee839f115a1ae44b4824b0de61fb2049c0810086024c03f8d491311024e04081ad1bf6346404941ad959235245ee40db81022b1c5ed81e701560dd430b40ab8e2202ac0e68be8815702ac5ee81d1016b1a145eb40ab816a02aa05bc68512cd02d620783d303ce1c440d0854b187e18646db896c8157020456481d101271a145624081816e024c02185b70b6a006c040807f136202ac4df81ad1ad60672040c5b50036020405a86490d0e036a05ac3cf0b6e020405a8c3914ee1a0453c40818b6e16d400d83cf0846020405a81a3187201c20d6c87b0bb63ff20d1c831003502d62da80b50021020636181b70db602045be8ffc81b72e0c82a8bde816f0f5c4b680431382024c05b8be1035a2f9c33c80190f060f3c53d40b7844a2314835801907fe29ea049c01b0126010c4e080b717ba16cc069cb8518362eda05bc83101a602dc0498be107ae036a0a6c81d0035036e0498d4481a7024c3418be8816f010c4e080938b6e006c02185b5012626944d88c190d0a26f2055c9a50d0230644de40938156024c3428bb08127024c0558c1b016b16d45bf8b6f0d0219dc5c18b8104da2d6c0ce40ab812616d400d81d1033a02a45b7868701b62e0a054c6db0035024e2da804300fe288c4818010800f0a5c003407b821214bc4064079821607e200dc0790b6e006a03cc1a3003601e403d867f167901ee00d8079015621ca03cc07907a601ec0d180431342297c19580431342006c80485b5160901ee03d80a90de601e4021871507a6225a03dc07b0126053437980790572231436287150e2608840e487ed0d8e01a417482330492310c80b825281530f5c03cc0790152068c05a80b7206e251205bc0a905021fac069801b18861a1c0a680b70d8e42644e98309048e0fbc80b81fa850302a481b80b581a6010c485801b0d0e02d2069c1a300360a041ea80d313421bcc141898f00f202a431483a9050e2634327883504361184343814d0d8a1b1c3f6853d05fe092c69b828e850f31a444f42838b6a006a069c01b00f202a4343814d01a61fac0d1894504671bcc38a86c50e2607243f686c705d208ca069c01b206e034a140c92700f202a40219037130d068e705801a816f18a4379865f0a4e446a049c079015101ee343801a80f3) (ReplayFast.packedGroup 6 0x2ac00289d70012268c1e9898507ae262c2ed818f00fe06740c68fed1371041600489a313360bd41e98985020a222a17ac0ab000a275c1eb898b0012268c0ce82f3876601fa004c3d70156002400289d713160bb603f82e983ce0b7e158861a801302ac1e98985104e06741eb818d131626e42bd8f590bb641c44c0870718e224fc00483dd0c7e10aa00dc49d00350b5e24d801a85ab127c00d42d3897a006a168c54d00350b3629f801a8597150400d42c9897e006a160c4c100350af6261801a8577119c00d42b388ca006a158c54b00350abe2dd858e833f16ec0cf42ad8b76106a040c5d301010a9e2ea8080854b175c04042a18bb2020214fc4e501010a662e48080852b13ac040427789c202020cac195010109662e68080849f172c040424d8b160202119c58d0101065e29a8196838703840e1422fa326192a108c64309cd07a600291668253001409440b9890202e20f1c7030499070e06b88c28013037c004418f83ce42da055c3d7131602ac4ec417380fe26144ec898b183a26e2055c9b90dea02ac38a416b93ae068c03f415f9d0e007c0b5801f1d0e19e40af416f8a92268a0b5cd8100310476002892312fe247449641119ad626e2055c3e507a62612043c04313b100a60f3892c801b024c41a4005815600a4088800d02d6021c08e80050035047634386830385021e021868713450016021800502d601fc05580290222003408e80870d0e022a0b5c683023a02ac0148111001a1a1c06a816b029a252c6468a0a82d719f4343801882231a7434386830102047402181110cfa001400c801f01aa365c00d816b01aa08944ba912912c5057e6f880d4822302ac1e780288157047436780ab079e1a0c3438111073502ae08e804307b60e7433e811d0e0e1a7463981730676103c8d086cd00360e24055838b04f20034355837902d21f9c0af411d8d3a04741e98028823b1a0c34380d50cfa00645268683023a1a1c06a816f0d9a275480a411d8d061a1c06a867d003220d423086cd0cfa047482d801b073a0de208ec68702de19f482d83770d0603546cb821b003619f400c811d05b60a446c0416f8d0e007a088c043022105ae03f89b9185e262a09ec34504b1046e108901880531a1c014869d003d04162bd89b8818f15dc11940298086031c082868b1d0e001403f80290cfa00644dc801b2252128c04086ab1f4a0e9c79241058036031c082811b005205ac33e80190c5e00144ba868301aa0c8433e8019027a11844b19129010216142a782ae827b1a0c32680d48237046c34180d505de0a9208dc0c70d0603544ac80ada0aa006a014c0c7027a1a0c06a822f065600a46f18918805304f411780430d060354063867d003218bc00286c3053e02b449689750df60cac150818f005241ac8ba90f7049e089c0f481e306e23e5c0b7811b0f2908be02180c7052904f60638043130a248c082cc8f0209031e00d867d027a1a0c06a801900860f5c317816b000a0ab413b80c7130228ac41b89f30656228461386e1106a193c2a6853f0bca15f42bf847304420a6411b40c781aa19f400c8043063618bc00283310f4a031c03f89ad103a44a441a88331346020423085751d4e08ba063c67d003218bc06380d50cfa006418d83d7000a0a9a117cf13055e08bc15942a78aea18bc3d28d9704360ac41538010856318bc59b81cb054f0a9c157c5a302ee05e414742778c5e26144f28883106a00a46248a6a82d719f400c800504961a0c06a816b07ae04f400d827709460ab60d08a1f177e2cdc53942778c52198a0b5c69d003609dc33e8019008605ac1568e87137200d416442ad8d06035433e824b003240dc31489190df61982153c4610c990a9614f89e48543248c1958919015a0dba14ac981130a243c46e898a831f351c48740058d0616dc021800500361a7406a801f110616cc4d64005800a16dc0c789630d3a16dc34180d5003e18ac35180190df209f632f82458946006a0c7c5b70d060354112869d009f365c00f4005800a02042db804f048a063c5ab857b0bb60f4c7ac8a62831f00142db804f048a010c4d18081031e0f741e984df14c5063e2db86a30032001402782450086268c34e801f010231c45ab8a0b0af644aa027c5b71bd6063c02782698b66000c39142458d3a16dc0028081003e134434181f9a02a03520e7c9a3044a252a0a8c5450035041634180d481ff00447f581ca809f0c6c1e981cf07ae05441ce868307ae073c1e9804f01aa26640fc841d01fe041434e801f1b2e086c16d91ad051d054620c86a7082d0296730801a809f0f5c02783d3039e42b417e8105039e1a941428338809f188c1eb81cf07a61a0c85680050d3a0bf4352819f0876029400d80bd06f20544027407d8bb610e42fa401f979e007c03e8add181e1bd413482451f562a22134c01f04d211d2122c3d3048a09f42d98bf684fb25ec03e8add04fa3524606427d92f6010c0c9899a848b2e94021899b0c0209120eac67901a9064e34181659bf6035203ec3cf0086266c03e860120f22a2203ec01f181e16cc5fb8d6b179d007e0b28add00fa2f3c1348bf7003e40d4040401f803e0ebc1348bf703aa059456e890103260f5c2ed897b0d063b1460684cb1a4e2da409c84831d4e363448f401f803e010c13e899a832709a45fb81d500361a0c7fe8c0c803f)) (q (ReplayFast.packedGroup 6 0x7840f2824904d103360628043030200140668bf916ba2b344ba88ef177e028481783071e7a0fa42bd813702660f9c216821d034a03a60f28f8d0b8903360218181018a0ca400280cd0b660d3c15b85ef03f6443a066c5b306c5001e00180430c6e202400340c5879e02be0668a630302248c0028a8b015e02d4416850308c202dc26584d101aa007c10381190189033602189850302298c002819d1516248c0388a3f08c23524524836f21ba0d4c0668399080e09c40ef80e908810dbe0988281063507e61b38e00830306041e98a63000a007c0fc807108b22a2a0fcc19d09a21ff400c867903f10da65fc819183222b7a1b3c131051a168c230849320d10d8e1a58c9483030f4c1eb836314c600145458a4914e606041908070830316cc5318043130a0d8c53585790636060466980d486c700140ce83d31516298c22c807086bb0a5405e80b886b70dac8b2821283ab0754136433d83aa212416081e39ee239d42df8f6c81fb196402f85b70e060d6c37680fd07ae078c6c8864083c70d6c2db847d04de078c19e884707421bb419d80430a2a3a244748ba313c10d6e32c805f0e0616d46a5435986b232dc1608f6486b30b4c15e8cb886af010c0554355808626b21a8c29f0a210d361a98d6306390d2e09d8b52869340e400f43459eb60b247ae433992fa0ac44ba4337905a243a19ac005044a05aa15ac0d51c52275c6238a3a842b39f410a82b486633da465e82c91edd0c460218310864f16cc15b432591be16cc5d4409981322b7c5fc8493114102665b5897d013e02644048323874e124c2b48d58813302644be82eb85de035204ec575013a0a320afc149070d045e56f8ff51fd500b60ce83550c6e0314068802d0d32129c1758d92822301bc83c405780ae05ac2d9832280af275c48789d900ae34244c5405793b2015c088807e80af0ebc0af89d900ae26041f88116864726b40b5819d0646262c0378d88864708e4487418f931602042ed818e864317740c7431b827629aa0c0c35304360f4c062818114d50c66680886e862f1c1c52c416f82de01fa0a1ca9d028600646de801e80ab015441a4315959a30fc5fc4313982240bc57043119c32275a0b7c16f13ad075e0eb81a08617010c4c542fd808626e2167c043121d0936126829505490b1e4ba903700fd07de5668f93034107d624986ca83ab0bf47b941c397f22f443548d6b182106a6268801e81bb4564011844f13c502be0578922819b41e44918ccf14c502be04f8a6281330f3c545406f83ea16dc037813b008616cc05783cf104e261420f806d019a09a41ee8098819b03340ce85fd211203741ad40af80de010c1eb80af079e06a44c2815f008616cc02b806d07e21bdc70280988383024c7f041a9827601ba057c13b13b101be1e785b300860f5c2f780af175a26b4037832105fe29ac0e081a9058e08940e181d51f61070602185b307ae17bc8398ec900da015c00f40af80de0c7c2d988cd07ae04c40ce83cf019a067c06e85fd0a721acc0fb82cf015e3262037c0430b6626b403783cf07ba29ac0e084df0339070602185b3135a0f3c535832b00de0f741eb85ef175a439c00f805722ee01b2066c0e1019a17fc0e041f7800630dc0fb87230ab6260a181c9d7016a268a17ecf750b7e39e217ac26d054a04ac89a42ed97f23e4c5e841d983b22efa12bc52d06d5087e69c8f0317f9073602181af016e19320d7c9a31bf6252a0cbc28d1a2d0266040898b0132065c0d7821f039a26e210fc55b03ee209c12b87a9003245844dc81f5048a3b0a0e6d0df13b107063d48268835f04140cb808b134614f428385b3035d065e0408c37131505567fc89b8813304140aa808b134602044c5809913b2077c4878197105a140c26581af137231740d9c28d04d906be4d181cd13590556040898b0132077c41381f71946189429e855b022e26040aa81af05fe393a0d7c6cb13ad045e4ec86f70e29026643d8981033a09a4200908913090206082890f013202044d1811703be16cc31289ad0a7a07344164117822e05844eb4117820a026404589a3121e208c002868313b2035417681af036610a40c2811707ba07041f283eb07da26144c08d03085a0a441828c7d0092087c05b8c8309963e3415342ed820a020434180d50132022c4d181df016e141c0cbc53d0c4902660408099030a0bb44eb800513b2065c6218980832f001465181df0d0603544ec856108523a641ee89851a0619f400c8197149a1442176c105121e02047cc853d1d3630fa11ccd1913ad0266082890f010202644eb816103be08e43124161820a30fc48740998102108c0828005194615844ec81df035e026428a84cb07b60bf42e389b8810301fc0f38161130a020417a8e1101320bb4083800513b23cdc03f82fd1956145217ec29f122d0bd603f8105121e348c4d142f3853e0a9a040c18502c2261403f81e7020a243c17982f504a626b41538081053e15d437689170b2e275c0d48f411d1e0f7414883cc85ef20d400c42f3820a01fc0f381851346022c0d982f504a601fc4dc8e0118ca0bca17ac07f185e26e2179c9d9000a0ada0b0c07f03ce058474c89d882c300140b5410585720f4c0558985000a275c00489a307ae262c08282f505e61a2c0ce86a9031a0064838898118e20f741da83b702c21b7436c866085eb) (q (ReplayFast.packedGroup 6 0xd840039079026e04cc835832b119a23243548b7900321be40288d010afa067400180d501fe08fc3f640518dc21fc4028408b884e45d462583dd142a00446388319033902061aa830b0086013404085db02aa022c4dc8577011a0582045c105121e0c1c04085db13b2446c88b8019130218f43848c3f1a1206940d5898522060b0c144829905221a62026c043011626b44dc8ff9009a029c021808b135a04144dc8577121e02042ed8094811b010c0f3808c812b010c6a48c3f011b01fc0d285c30339022e00f808b0c560354317808c8117007c053808f018a004407f81e71a9210b44ac82ff07a61a3c535808b05220ec404a40c5811e01340ce8d0116f2381c50a80c514d6091c26f40c5809a0e7407340a78086443c0db404d818a0134021910f1ff20682026c0c501d2013404380a707ca1c642ed811380860202026c01f009a30e4546404d82760d4c08983e507da21348049001065e0cb418e86dd009a1a34223872d03e640ac8498f5f0db23a34408871282330c240f2842c8227450c38a411180ee25fa074c043018a007c0748111010226e42ed86b682230f4c09d8ff9069a258a074cbd518362762062cbad018a0f4c0e580cd9a322562062ca6b008602d60e5891d135902be14f8514814f010c4c24073815e010c00280b5175a26b4039895907a6029a039c0b5008626b434180d500e6448a05ac073008602d47f089b8816b01cc80040af815e2924021898b1872072a057c043131601cc1e98683125a448c06a4073815e01cc0e540af80e602bc0218959032626b2057c043000a0f4c0828073175a029e48e8a6a80e71a0c04980d480a7079c038404b853e18dc32d804b06a1000e31b88fb053e01cc34c8053006e08cc095819504da1bbc39f800315f5022e835831b06a5014e23f839500a501ce12682a5046600da003c08b000e01cc02184591345022e00380730116029c22c8b5306963fe2039c005011601cc02189d711d641e2053c0730086044c045c007000a022c5ab845917a1022e045857b000e17747ac80728117029c1eb808b00e6001c3088005015e252c4be81f920f102be039808b000a001c30880af016a2a0c0d584930c3502d603980070c22001415f8e5b030a069c12985db09261862057c28d10ae029c0038611000a0c8a045c043000e184400289d7134602bc146810503f2022c0d88e3f030a132c15240af8086001400389a3127a275a053c0070c22029c003800503222daa003c007000a010c5fc807313ae0c9c83c4007800e007c05380af01aa02d4597819c816b010c4d180b500e502be0398043015e268c05ad0790b660d2a057c01f011a36f40ce40a7800a029a02ac07f191e25d2016c0050086015a003c0b50086001c03f807320f204c401680d50d52006402a8835051a34b2016c02d000a18dc0038073008601fc83c80b5159a23d45ae917906ce0d74146887721ee02ba05ac0730086001c03f832b0d5200645df86f90af61fc40a080d4814f124c36240078d52001c02181050032067403980a701aa20d42d9836c814f16cc6808140805b0f5c003c073005a02d4062897505d600b405a80c512ea2d7400286a90032029c3578809013e001c1ae8bbf21f615a424982451add001e4ba8b5d013e45e400340a7805a02d40628bbf005a02d40538072818b044403940b5808601fc037819d008601cc045818d036100b60168043000a262c48783031f3100b60168acd12ea0c1c00281f4815f0c5c515402d805a02d4554402d815e0314183919300e60ebc8359175043607ec0168a0a818b252c05ac0b50d8902be02180d50d5210d2039c005030202bc039819d079e03145fc89751a322b32062c0c500e6067405783cf000a03341b440e78e0e0cec2079171132e07a2066c459018b02bc1e78073033a06040028b6b1296081c5ae4073830202bc00280c5019a103c073897d16d62f4456f857b18e2176c03983050602170c0c4818b21ae007c35480190b8213340c74073815e0334207800501ce31c42ed818117a215ec4be8b6b0676170c039847681cf02bc06691a1081e0314021818101d224fc63885db0232243c496894b12c615ec2e085c31f4e0cbc0a184cd0312007c07386a90032274c0c7c6f906c208b412285ae8233063c06280430231063e05780cd081e31c42ed833b018a063c5ab8aa91fda06141e68c3f0522069c747418f815e03342078c710bb61c1c8b2833b06c203140c08711013e07ec0d088671fda3e4486b81850312062c267801f079a1aa414880191bbe0b141118225043a07bc06a879f10120fe41228d5e81d3063c05780cd081e03140218181000a2d74566897500fe23bc5df809f060e15ec161842718260a440ff82e704460cbc6818315030a0784074418f818a06040c740cd818a0604066818f8c22063c12481a904d224b44a5832112c509a61838459155106a60c0800516d602640d482ec849303143088181000a09241348549040e0ff2134c0c50c221b24124c00515be22fc21642079a922aa20c7c0050086275c0c789a2819b03140218181019a243c08cc98b134626e42bd8043000a275c183808108ee176c14885c11f4e132c00f82070d52035400c883509f23e62066c0c5030200140668a0b123227cc51d8a1f106e28ac2bd83071826088c23b81ff205e10b419783dd05ce) (ReplayFast.packedGroup 6 0x262a02ac04301aa015411c822500ee0c9402d8099003d015600480d5182204444ec40218046002404e805507ba0354496802112c625fc4be83ed07de0fac48c833b0086243c64d806180d6006425584a900c1021e17180fb10c10156027800901aa01540438b6d00da02dc04f406d801225fc03680d4813f03541a4869b003218a43284087809e021c01180d5000603140d08aa90dea317404f87170bb602dc0d984cb0a0903160018feb018a16cc5df40c581aa000c37a8c5d0e2e0a342ed8e190225021e0118003125a3fac050405581aa000c043805512c641dc050c5b312e9015600180a117a2317402a40a18046000c81781a118ba0a3470c830a810f008c0048ae1182240bc4bf406d844a021a02dc00316d62f4462f8055851a0c42027c0d50006013c02a80a1018a033400f80d91c1e2f44036810718ba016a06cc00900460c4a066c0c5004600240668ae11a323042066c023000603340d0902f17a1033637a8c5d050e1c5a062c00912c6437c4bf40a1809e027606a80c50cfa006412288c5044a0bf202ac09d05a6015406a8881003e20d434d801880ab0274169851f009e01ac06a80230012193431680a1125a25fc4be83ed07de0152050c0d50ca6008c6fd806d008634644c5409d813a013c06a80a11bf603164b180a3848a05ea050c0430006008c4c588a10b6601fa04ec04f01aa1b144be8dfb020d015603082ce809f00241e9806b00aa027453982d50086013c055409d80aa00241e9800301aa027402180ab01421a2426f80a3003e22040cb907881470a3431e8715053e1bc417a86ee8143002404e8043015619f40118019048a24740d0409d80aa00241ab800900462b84040c0ef08510156011800900d6010c055805501022b845ea825b05aa0b5c33e808b87c20f8c00480d500460184012408180aa000c01183e5034235ac2d98acc80ab002401183d3008602ac03580d5149229cc54683ed048a0b5416b83ef0032015400f80610d362a2a030cdf70442089c08c832f046d01561e98a73048a006406a888105a619f43628a8a809f00241e98a8d14e60ae462e8009151a000c53986f50046292406a804f010206cc00f84cb1b2e377438b8427085208842f685ac809f00245468a730dea3812016c0031c0a094a004c0050d12000c00486a9003e16cc02180d500aa008c027802d01aa01841588c8f0052186a030c043000a036a004c073000a0024005c02315be068c56640098d52001c00280d50086013c00f800b0c56086c02b80090c9a11844004057951601c402982de8013000c004802320f204c46bc8d9117f2045c7f58061073a0f74132402d808600b44c2404f87a6008c02180070006001406a80570de21c1400c804f0b66022c0eb82c7048a380a045c71b0101013e02b86e5009d015e06a800300ae0a342c385b30b3a02740458005000e144428b81032189027600380050046075c050809d0996145c28880a30d5e15c204ec003051a008c0218005013a07dc176807f00ee25d2050c043000e000c002802303ae19c435484cb00320274163408b8a6a03b202bc005000e000c06a85b3009e364402b8d790b4610dc1a184610dde18f417b40578b4204fc0a281670ce20d04092404f8046000c2d980050086035400f888108c2168c098817901ce028415a82b10c3600a47cc8d97044a262a011c0230cf20354021805700060f5c002804f1c5216cc19a805707ae0014045404f81aa013c02b86a90045015e00185b300ad00ae146802a8173000c03e87130bb6087c02681b3013e36c205acd75025e141a058c0d5044a073c0b78336814f37ec4b1402b836614ec0154095843e084c7ba4057804619e41eb80d500ae02544bf896312ea0ce46ba409580ae010c6fd816a80fb2db45ab8d7516b9016e1468dfc80af19f4011c07300ae00141eb802312fe258c6b589748047008c34180568047010c06a802300e6015c002801900b640dc4ec405b803e0354001800500b61c4c41f807d1d2d015e01180190006015c00383d70d1204e424181450ce2132c3fe801e81170ce4362405781d6008e00185b300ae000c04583d70432001434180d50d86008c25b80190086023410f8213012a0e647b88245137240dc52240958006015c045800507ae0f3c10c808d03b200641228213043e008c25b83a71ee10236146829f00560202045c057000608bc3444081853e06ca039c5b30005015e00185b300ae124c2b48023096e0e9c00c8073048a3dba039c6c517a1015e34180d5003218a41eb81cc8047000c32180230422001c82d80b900ae2fac1eb83cf0721015e34f868880470f5c00183a70b66138c00382950426087c22a8023003202c47b88d5b048a04ba026c04d12e9014606f8ff2809b178c4b1400380060f3c0398043009a1b0c0288057130901ce03983cf000501ce0398a6b06360362039c32b00e60d3c001806f22f101ce0d1804d8086000c02683d70d06035403989ad12b208942dc806f079e2a0c5354073809a1a0c05480d480db010c714405187ae000e0398003009b2ea408388eb1ff22f42001c00300a224b404081cb009a400466688df08c219d406a405181020d1c001910f20f23f02001c081011e000c1e980cc800702041a38a6b20f2000c03683df01de43da001c081068e29ac05a8bad01160c1c4ac804d0912)))) (q (q (ReplayFast.packedGroup 6 0x195414b89e0805b010c02287891d122782013c569004e04242b880e307ae06d2013c0030cfe009c29584550059009e001808d00fa009c38185bd021e05c2013c3d70ad200ec046891100fa145c2de84cb0a52009c067810f15ce0f742108065053e0854045828f03320be40c18131012a35344af907712e5025602990791249022e1eb8043008a1d2c21f808a80cb01f421084cb07ae010c04a914f00ca026400b80ec81330f5c021820d081a022a032c3d700fa0114147819905f2341c0c181310132203c032896e813301146c4895a812b1ba42c9408d92221254081802d1f7a14ac224801f054d009e0cf8027053e3fa2045cc6b19320b24896407d80061a1403e8045000a01dc1e78a6907ae255c02982ef0269020632a829680fb023c0294077834601b2039c29f0d5e00b2038c6fb0c5e09f2036c0030b6e0f3c0388045002230e4029406580060114008867f001a25c2030c6f30dea0942029c0030cfe014a02dc5dd018d015e122901280a7000c02980570d0a000c2db804300fe00140d189ca80af014c021805500fe00ec4da89c916b6273a02ac5b70005014e0038003008616dc03f81a3008601144d580931fc226da027cc3d05823752026d1470679012e0d58c22808b16d4001403b8d0a000a016cd7b0ad1007e00f81be80573ef418780d2805312dc0694025907a034a011c7d50976060a010c9111746434a00fc8490592078a00cca19119e2f02005c7af06b641641b540098cfe000a003c6870007000c2d980230016001c38883d30006002404b886d11b63b444288ce50365002602180090d060064004800b0006007c12180210b4208d448f4021892615a40108461004a002c00387110156008c1e9800300fa140426581b30bb61854566891d00e1009601180070e2234e41098df5012a05fc76b9069028d008600480070e22032a00fc00b047a002200cc00b000e1c440048003017e010c09880250155001e004800b003201cc5fe8021000d006630880090016006400f8021847a095200fc00716d90066011861109ee0544003803b0c35002e02180230016000c00f801915be16cc01181a1159a0ac48d1401f8016008c00f8ae10012000c0108aa90906262c140819d026200966508254803f008c00580211552006456f892d0012000c241898b0342359c146804b050209d400f81310d1e358c1a9402180121a0c005802315be116402a400b80e6006400584930016001c01080250dea02e2010c02112c50096005800712fe2ff46a48c108017002c00c800900060a3477c813100e6095410d8353121e275c6a4807e80432efc6a48bd080170064005800312c630bc05040198d060022005cd1900062f4461785b317f10026004802501aa01cc02180210016220400f80ab106a006433e80770385002e012800907a60084005805b01aa02dc5ab8b6d19ca298a012c043001601cc0048021043e084c02d80d5035e02dc0a68653003201b488b80650cfa098c2b484931c523c7428380450d950086039800b01aa000c146802107a6010c0d780b70ca601b4012802d00fd009606a80b70016054405a402180860084001828d01aa00944c28e1912450096010800b00e6016c06a81af016e0534326865300321b54036867d07ca1c5c058804c8043002402180ab00b6002c06a80210cfa00640a68b6d123a298a010c0730016002406a8003092601f405b8501099600aa005c0210012008c0058025034216ac57040258052010c012807300120354053804f12fe319c4ba404f80860594012402980120f4c014804f00a62f541f28a7280a700241e9804f005201cc005805317fa40d4546405387ca319c038404f80e60024005821f0042008c0d08fa315c100a61e98043004a002c039808100c1002e02180030012002c1e98025051a03540148e1912fd00a6001800b07a60094146807301aa00b40148c651c32258a014c0d5000601cc146802300160f4c012802d1c3200a2016c0031c3225d2012c0730012008c03f89d91316319c4dc400b80e6002c021804e801700240118073005a2b845fe8feb001200b45ea807317fa008c01d8a8d120e2b8401282b900161b0c1f183e10c2e312c45085e105a20772016c02300e600b40388e971492014c30b402d8016008c004800300e6035401683e507ea0fcc43381a1159a015c00f869f0119015e37a832b0c5635d483590790dc20b441668221044e04cc2be8236805b008c039802d0dea06847f58bbe805b00b40c290fe804b002c06a8003051a008c70c811c8017008c00480730016020402b83e5004a2ff401d82de810310a4040805280ef00241e98061057201dc08c80990af6022c7ac8d67151902665ea891d14e5022e0e480d5001237dc110857b0bd217ac4838a8d031a31441f0808b0b8a13545a8407780120f4c0308081151a317453940618012008c0d08ae115c62922027c009004605ca010c04300460024027802115c22aa401181a100e60744566402180420024055806100ee002448e867d04b501de010806107a6028c5394061801200841e9805b008602ac03b8a8d151629cc62186f513ca1c5406a811907da0fbc03082630cba0e74000820305aa07aa03bc00900d624745ea808105aa0b5c045405b804600240d08ae11ad601560398acc8043013c06a8023013a008402a80431bf6) (ReplayFast.packedGroup 6 0x5f4020800920b600a41228cb9016e001402a804309ee00b405880b300f2034c21d883d1aaa4064118828f0572442a020c041179601140548b7a808301140208a330382285a020c055006e01b403189030086273c02289af038226ea014c009008209440148a2d008a070450840418086272402280a9135100a6022802912062e42014c041012600a2020cfe1005100de0468069006e036402040378012016c02280370115016e02a8045000a022c0e0807d0112016c15880131fc211840398071011d01ce00280730ad101a603480d9808a070404540d5815228a2067d10d145103361a28cb4804f009c5bd40cb811628446218ba0814f02a45f7405180a215ba051c0a3106a029a029c0cb0582014a050c57122d22802040d09b010239a202ec05d0f12052a011c0a10126029a010c0230041002e011800a800703f400140cb9856000a03cc02300f1031e0c38002818b074c00140bf80460a8a05cc129000502de3d08002816b008c7ce40b380462c5a058c023133102ae011888e814f008c48d40a38046244a050c02313b9027e6f68002813b234c001409b80460f6a04cc70d000502563818002811f008c568408d80460682045c023039502260118ad280fb008c56540778046105a037c023159d01a601189ee809b1c3c001404180462b5a01fc023190900de01180a9159d004e00180430b6a00dc009803f0d0e01041988685055620f488582d901f901061428036807f00dc14e800300d23d1c026803f00020b8401b85b50cfe40a425c830f1ed2146c7ba80410482071c0de806e802700dc142800300d2004c01b85b500861c3433f86850972034c08f883d19aa442c1e9919a80d309fc01b40138046000c28d80e101c600dc2da80431e8e004c7b084170d0a19fc142905b01a620f41e991448027013401f800105c201a403b8209040a1cdc0098e3902da058c0b48cbd1bb2461c75f4077838a06ec037ce3902d23afa026c0f301ee05f475f403f84de00de0018687017a000c0118037049601dc342867f1dd632f401f828f00de3dcc2db85b51ede034c225848b0f12013475f816902ea042c71c8dd91f9602247b040778516000c0b68e3902ee376408a8eeb009205f475f81b900de3dcc01b81fd1e8e0b8407b867f0526416c7b7404d89ee32f47b98f6f0896148c078878f0e6e1e8c74284d90d162c9c070853b009901be00180370496025c231806f0dfe1a1429a8077051e034c0238d83089e3afc6ac8a870356376203bc0030cfe118c7b7809702da05dc0be8085051638e46ec8ebf1e8e045407b82e10b4a3ca413d8f6105363dd429385a7041d01be7758037049600240378f47051e05f475f80f701d646342d2868b1ec21264794406f8006008c23185b50d0a0a2c65e80d31b06122c6ac84f704620ae42744037800209e40018eeb0b6a32f438682730cfe1a147a3916f0e6e1ce43d1874520b63dbc0698789091620f427b87d91ab2024402c8d83006e03046a58f730886148c26c811b0d1609841be916680db010c03f8045011e00a2029c09b000500ae001905b048a026a014c02900aa014c011802b0021014e011800300da001402181cb00aa00440f38053007604d40d189ab14260ca41d6867f00dd01b601180550022072c031c1e700060b7c3438baa80a7000c2db802300061a1c0e5801103ce014c031806d05be2eaa036c00300221a1c0218685026a0f4c0d189571bf626aa031c0230006014c0e5801103ce1a1c1cf804300c601b44d58bab06561a1433f8b9500df416c1008b9d1bc63aec0a68999162e1e840be843b197208c46aa406d80460ba40e54063834629a2029c0110052008c015cc67039500a600180290b6e0042014c00703462dda013c0230396310c506402380060ea400380270052024c03b802300a600ec4818a2e805301b40d18045000e0f5c004802900a5009e1eb8007008a0024029802700ee00a65ce8957007640dc5ca4027a002014a011c3cf004e00a404e802307ae00ac75f806320da469a031cebf2312060a015c00300c60f3c01380230d0e1c0c02a800903e205f40f6802b066212dc22a873108ae39dc0ea406387ae000c1e7802700461a14022883d013a01bc03e80530086451477580630132089404a8d750c0d018e04e813b00a5008e001809d00de1a1c158808b011a008c0ef8c648047000c014809d00de0ac405083cf0d0a011404f8789004620f402183d7228a09ac18f806315b5027e04e806f0562028404f83588143000c04e806f0d0e023404585e30dea05f4640825e813f000c04e806f0d0e0ac4046808b079e1c0c0048497061e12dc22a84b908ae05740708e770b560a8204ec029079e009c0048dd9013a374c169905b1ba9027600183cf004e00a46ec868500120114717848b009e02141b283d701b900a600183cf004e1a140218045213639a40048043008a426c0bb8028813325346b5895a812b014c0228282811b01f4029804502762eaa045c04500a604ec5bb406f80de014c022806582760042013c0b3004d00b608690c4804f000c343805500fa15a448880270a1200b45a183d708820aa48b4844904320a9c001867f00860114386868522621e2441e82af027900b60018569004e364428789110e0600b432a860b0dde0194096819a805b01143c4819b005901960218045005a)) (q (ReplayFast.packedGroup 6 0x114245800f00aa00140088019054a0dac19e850f0006028200cc00f0002004400980070016005c0a4800d008a1e2441e8095108e22dc14780470305004e00b80070e42005400680450916002c00480050002104c35d82f3012a0df43ed8fe304f238bc3c482af03061bbc1998012802f001c0058001001a0114002809500860e1c13c82fb19da005c0408182802f0034022848b000e02740008055000a002c04a80b70ed210ec1ad80ae8027000400a800700aa00140be87490051000629d800b000e027c2078535002a0034022883d0d5e458c15380070a5e004c04f80e101a2219429a851b00160d8419e816d02fa09e4010835f0002005c07c80191e4e031c2df8e6680330b94832401780160d847048eab208a392a00ac00d008a1e24003800b018a005404f840f0335005600380c5001a01143c4800b002a31cc0cd4015800e00340228789002e093c00a4017818a451a00ac00d1b86096400a800900160114006845306ca1db404a80070dd6352c02c88a50fb6031424584f70f1220f402a800506c2191c28a853d04561d24050818307061a5416d81990e9e066c1d780171baa37446eb8dc70a46082a00bc007000a010c36281ac802b011400687890016025414491348023001c005816d04f202140af400f801a0074017803b008a1242006c00700aa00140068091012e032406b85130ae2004c4c988a30562229a006c0bd0016001c0068055000a003c06983590ad208ac004801b01a204340818017002a02841c1825d030604c400885170b4a0b6a008c0450016001c2078011094e06640038005034618542ee8960802301546c48010802b005c005800f01a6006c08180d10012001c02a822b000a15a4006840f00e602e400a80070016104c20780950a2e0b6c14c91e8802f002c00780d30036040c068800700aa08ac0028569001a104c2078415012a09bc19f801906d601cc81280170d8209dc28b40178016001c00b800c8033002c00780d3003602540048007001a09bc19f80d100aa00142b4840f082a02e403982ad003e138c11d80188037002c00780d3001a001c29781488033002c0038017881e0056021809a801f00340b6800700160254041808504f205247ee85f3071a14d422f80aa801b002c05e8009001a034c0b68018801b001c04e8055000a002c04a81211222095c03981e8800f0154004800b06c20114003800f0076003400b8013058203d400d8e2f091638d427b805101d63dc4011868b0a42071c3c782410e6e0b7481887a30d7e053c29a801509b23db2011c01300ea010c01c803d0922426c027401b80ea02f40694017800e00b2006c007005a05a40b1800f00ea002c04a8013057a03d400680d31ba63ae425c8731061e461c28d83811b0e3dac8308001042e3d6a006c00f00260b040b481630016055c0ac80750076011404a8e2f0916014c02784f7230e06ac39b8d550f46016428684910182352c7b684430676147426b82130019003e00380510016001c0228b2d01d6416c0118cbf0076003c0b18169187a005c00d85710d7e2f4c7d880d304c20a3c41e80c300be02ea00dc045008614bc415806500fd005e0b4905b008a002c04a90b51b0e14bc0698d4b00b2005a007d05b001632e4293803b000e03ac345804506c2314c0e385a702a609443ad903b00361ee401290b5231a14bc65d80d3001e1362012c00b000e32d4851826104e61d3435f8ca9002614d40438cba8047002c04a800702da09e47ee85f3070e0a2405f90b48043019c0358e34803309e485140178026014c00b82c10095005e0d58d54801b00a4156826c8017001c04c800d001200640138055008a058c01d8017004a244409080211166049c3c486ef1fce0f4c03b800b019a008c051400b801601ca012c00d007601140048019004e034c3c4815b01c2037c44291d3013a1afa00bc03b006200ec00680090032009402a8045004e010c015828f02b6005c4888cd501a500c600680090032009c02a8045016a00fc0ad91690f12034a012c009001a00d402a8045004e00ec018815b01be24440128266806300ec01a8055008a009c018878904ce0484069402b808600ec3a5828e80530cf4150402782da003200cc4b7097200cc070815a801b00ec02a80090052009c003802b0e22094400c800d178e0ac4009802d82421d32006c00d04a1006600c808c80570154014802700120184015802d014e233c06a402d8056178c02b81c1138a28b2015c02b16b60704037402b838201f2013c0290e22011402a80110012009c5ad80ca80530114021805500520104002802b002601ec016818302621b1450e910d136d00ae015801101522eea015c2b1000a010c3048b77015a2f1a014c00920b600a4122803700aa016c015822b0246076c02080290012016c82d82450056015400285690086011403d818300ba04c465c84f702423dc429786bb0ae201cc08185dd1aaa01fc0679037046100ae01482450082002482d8e3500b600ac0dc8055008a019c0028043002603e4031808304f20a2c142817700023d0c7738dd503fa0b84024811500d23d9403682bb056604d2036c2e103fa08a411b8791059a0b2c03f8bf11bf60c32034c83d0f120d9436b844316323db2031c0450086060c02e80d280b70114020800920b6001402a817d00b615a4052405b808a) (q (ReplayFast.packedGroup 2 0x340018163002a0114005809500020a3c1c08d4b00b205a44f04007800e002c04a800319ee005400680450f1220f4007805510aa211c376837f054a0d6c04e400582da000a000c007001602540018cf702c6000400a800f008e0bc4072810113c1000e00580130be6001c00b8415001a00247178001002a) (ReplayFast.packedGroup 0 0x13401d8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36103 : (runProg 6 (evenMask 217) (s36103,get4 s36103 0) p36103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h94 h100 h107 h108 h116 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s36103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4248 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z5449 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1583,(R Z5858 u60 60),Z1583,Z1583⟩,⟨Z2441,Z7183,Z2441,Z2441⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4480 u100 100) u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R Z5575 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1746,Z6790,Z1746,Z1746⟩,⟨(R u116 Z2703 116),Z7370,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4716 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R Z5669 u100 100),Z1184,Z1184⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6910,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z7582,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5325 u60 60),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1381,Z5763,Z1381,Z1381⟩,⟨(R u57 Z2100 57),Z7046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3501,Z7779,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z5480 u107 107),Z873,Z873⟩,⟨Z1605,Z6720,Z1605,Z1605⟩,⟨Z2489,Z7221,Z2489,Z2489⟩⟩,⟨⟨Z270,Z4526,Z270,Z270⟩,⟨Z1047,(R (R Z5596 u60 60) u100 100),Z1047,Z1047⟩,⟨Z1771,(R Z6819 u28 28),Z1771,Z1771⟩,⟨(R u119 Z2855 119),(R Z7413 u28 28),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u65 Z421 65),Z5225,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z5686 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1986 7),Z6938,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z3257 119),Z7637,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z650 u78 78),(R Z5362 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u76 Z1430 76),Z5782,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2177 108),Z7079,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z5511,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1657 u128 128),Z6741,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2548 121),Z7262,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4568,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5624 u107 107),Z1088,Z1088⟩,⟨Z1825,Z6848,Z1825,Z1825⟩,⟨(R u119 Z2877 119),(R Z7450 u28 28),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z476,(R Z5255 u100 100),Z476,Z476⟩,⟨(R u121 Z1279 121),(R (R Z5703 u60 60) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2036,Z6977,Z2036,Z2036⟩,⟨Z3359,(R Z7689 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z5395 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1478 94),(R Z5801 u107 107),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7111,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3690⟩⟩,⟨⟨⟨Z87,Z4440,Z87,Z87⟩,⟨(R u84 Z948 84),Z5532,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1712,(R Z6769 u28 28),Z1712,Z1712⟩,⟨(R (R (R Z2635 u52 52) u55 55) u179 179),Z7326,(R (R (R Z2635 u52 52) u55 55) u179 179),(R (R (R Z2635 u52 52) u55 55) u179 179)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4642 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5652 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,Z6887,Z1902,Z1902⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7512 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5282 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨Z2070,Z7003,Z2070,Z2070⟩,⟨Z3428,(R Z7736 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z761 14),Z5425,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1555,(R Z5826 u60 60),Z1555,Z1555⟩,⟨Z2406,Z7142,Z2406,Z2406⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5454,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1588,(R Z5866 u60 60),Z1588,Z1588⟩,⟨(R Z2450 u107 107),(R Z7192 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5582 u60 60),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1758,Z6797,Z1758,Z1758⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7378,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4732 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1202,(R (R Z5673 u100 100) u107 107),Z1202,Z1202⟩,⟨Z1951,Z6918,Z1951,Z1951⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z603 14),Z5344,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1389,Z5768,Z1389,Z1389⟩,⟨(R u121 Z2119 121),Z7059,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4311,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z5488,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6724,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z7233,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4546 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1058,(R Z5606 u60 60),Z1058,Z1058⟩,⟨Z1779,(R Z6829 u28 28),Z1779,Z1779⟩,⟨(R u119 Z2862 119),Z7418,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u65 Z428 65),Z5237,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5690 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z6943,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7647 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z657 14),Z5377,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u84 Z1438 84),(R Z5786 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2209,(R Z7085 u28 28),Z2209,Z2209⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4408,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z5519 u60 60),Z915,Z915⟩,⟨(R u1 Z1669 1),Z6748,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,Z7293,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),(R Z4581 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5630 u60 60),Z1103,Z1103⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6853,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z7461,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨Z486,Z5262,Z486,Z486⟩,⟨Z1296,(R (R Z5707 u60 60) u100 100),Z1296,Z1296⟩,⟨Z2044,Z6985,Z2044,Z2044⟩,⟨Z3378,(R Z7694 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z5403,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,(R (R Z5805 u60 60) u107 107),Z1487,Z1487⟩,⟨Z2332,Z7120,Z2332,Z2332⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4462 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5548,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1718,Z6774,Z1718,Z1718⟩,⟨(R u119 (R u116 Z2644 116) 119),Z7336,(R u119 (R u116 Z2644 116) 119),(R u119 (R u116 Z2644 116) 119)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5656 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1911,(R Z6891 u28 28),Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R Z7525 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5287,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1359,(R Z5748 u60 60),Z1359,Z1359⟩,⟨(R Z2077 u100 100),Z7010,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3446,(R Z7743 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z778,Z5433,Z778,Z778⟩,⟨Z1559,(R Z5835 u60 60),Z1559,Z1559⟩,⟨Z2412,Z7149,Z2412,Z2412⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z5468,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,(R Z5872 u60 60),Z1595,Z1595⟩,⟨Z2454,Z7196,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5588 u100 100),Z1023,Z1023⟩,⟨(R Z1762 u100 100),Z6807,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7398,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z386,Z5208,Z386,Z386⟩,⟨(R u84 Z1209 84),(R (R Z5677 u100 100) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6924,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3211,Z7597,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z5354 u100 100) u107 107),Z618,Z618⟩,⟨Z1393,Z5774,Z1393,Z1393⟩,⟨Z2136,Z7063,Z2136,Z2136⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4336 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z5497 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u94 Z1634 94),Z6731,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u57 Z2521 57),(R Z7248 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4555 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1072,Z5612,Z1072,Z1072⟩,⟨Z1791,Z6834,Z1791,Z1791⟩,⟨(R u119 Z2866 119),Z7436,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z440,(R Z5247 u100 100),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5695 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),(R Z6961 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩,⟨⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R Z5382 u107 107),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5790 u107 107),Z1461,Z1461⟩,⟨(R u108 Z2280 108),Z7092,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5524 u100 100),Z935,Z935⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7300,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4592 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z5639,Z1108,Z1108⟩,⟨Z1879,Z6863,Z1879,Z1879⟩,⟨(R u119 Z2914 119),Z7471,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z515 u12 12),Z5270,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5714,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2050,(R Z6992 u28 28),Z2050,Z2050⟩,⟨Z3385,Z7707,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5410 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5814 u60 60) u107 107),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7128 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5553 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1726,Z6781,Z1726,Z1726⟩,⟨(R u116 Z2649 116),(R Z7353 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4666 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5660 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1921,Z6895,Z1921,Z1921⟩,⟨Z3018,Z7533,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z583 76),Z5293,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5754 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2081 u100 100),Z7019,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z801 76),Z5438,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1566,Z5840,Z1566,Z1566⟩,⟨Z2425,Z7158,Z2425,Z2425⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5474 u107 107),Z859,Z859⟩,⟨Z1601,Z6716,Z1601,Z1601⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7210,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z247,Z4514,Z247,Z247⟩,⟨Z1038,(R Z5592 u100 100),Z1038,Z1038⟩,⟨Z1766,Z6811,Z1766,Z1766⟩,⟨(R (R Z2770 u118 118) u125 125),Z7403,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5220 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5682 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6933,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),Z7618,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z644,(R Z5358 u100 100),Z644,Z644⟩,⟨(R u84 Z1425 84),Z5778,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7074,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3550⟩⟩,⟨⟨⟨Z35,(R Z4364 u60 60),Z35,Z35⟩,⟨(R u84 Z901 84),(R Z5504 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1640,Z6735,Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z7252 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4561,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5616,Z1076,Z1076⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6841 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u119 Z2873 119),(R Z7445 u28 28),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u14 Z458 14),(R Z5251 u100 100),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u121 Z1271 121),(R Z5699 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6968,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3352,Z7668,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5388 u60 60) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5795 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z7100,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4423 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5528 u100 100),Z943,Z943⟩,⟨(R u65 Z1701 65),Z6758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7313,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4615 u60 60) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1119 94),(R Z5645 u60 60),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1894,Z6875,Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5275 u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u94 Z1326 94),Z5732,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2055,(R Z6996 u28 28),Z2055,Z2055⟩,⟨Z3422,Z7718,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z5417 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5818,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2347 u125 125),(R Z7132 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4475 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5563,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1734,Z6785,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7357 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4688 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5665 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,Z6904,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7546,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5305 u60 60),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1374,(R (R Z5759 u60 60) u107 107),Z1374,Z1374⟩,⟨(R u57 Z2089 57),Z7040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5445 u100 100) u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1576,(R Z5850 u60 60),Z1576,Z1576⟩,⟨Z2430,(R Z7178 u28 28),Z2430,Z2430⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4259,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z5451 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,(R Z5860 u60 60),Z1584,Z1584⟩,⟨Z2443,Z7185,Z2443,Z2443⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4484 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5576,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1755,Z6794,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7371,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4722 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,(R (R Z5670 u60 60) u100 100),Z1191,Z1191⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6911,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z7583,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5328 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1384,Z5765,Z1384,Z1384⟩,⟨(R u57 Z2102 57),Z7047,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3503,Z7782,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4305 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z5481,Z881,Z881⟩,⟨Z1606,(R Z6721 u28 28),Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z7222,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z286,Z4528,Z286,Z286⟩,⟨Z1049,(R Z5597 u100 100),Z1049,Z1049⟩,⟨Z1773,Z6821,Z1773,Z1773⟩,⟨(R u119 Z2856 119),Z7415,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5233 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R Z5687 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1990 7),Z6939,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7643 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z651,(R Z5371 u60 60),Z651,Z651⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5783,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7082,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z5512 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z6742,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z7267,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4570,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5625,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1831,Z6849,Z1831,Z1831⟩,⟨Z2878,Z7454,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5256 u60 60) u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R Z5704 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,(R Z6982 u28 28),Z2038,Z2038⟩,⟨Z3372,(R Z7690 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1481 94),(R Z5802 u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7112,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4451,Z88,Z88⟩,⟨(R u84 Z952 84),(R Z5540 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1713,Z6771,Z1713,Z1713⟩,⟨(R (R Z2637 u52 52) u179 179),Z7327,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4643 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5653 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,⟨(R u121 Z2955 121),Z7516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5283 u60 60) u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1353,Z5740,Z1353,Z1353⟩,⟨Z2071,Z7004,Z2071,Z2071⟩,⟨Z3430,(R Z7738 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z768,Z5426,Z768,Z768⟩,⟨Z1556,Z5827,Z1556,Z1556⟩,⟨Z2407,Z7145,Z2407,Z2407⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4267 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z5462 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1589,(R Z5868 u60 60),Z1589,Z1589⟩,⟨Z2451,Z7193,Z2451,Z2451⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5584 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1759 u100 100),Z6800,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2719,Z7380,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),(R Z5196 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R (R Z5674 u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,Z6920,Z1954,Z1954⟩,⟨(R Z3069 u107 107),(R Z7591 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u14 Z606 14),(R Z5350 u60 60),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1390,Z5769,Z1390,Z1390⟩,⟨(R u121 Z2126 121),Z7060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3521,Z7800,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4322 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5492 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6725,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z7240,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4547 u60 60),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1062,Z5609,Z1062,Z1062⟩,⟨Z1782,Z6830,Z1782,Z1782⟩,⟨(R u119 Z2863 119),(R Z7424 u28 28),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u65 Z430 65),Z5239,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5691 u60 60) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z6949 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7649 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z663 14),Z5379,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u76 Z1439 76),Z5787,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2210 u44 44) u171 171),Z7088,(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5521 u100 100),Z917,Z917⟩,⟨(R u1 Z1672 1),Z6749,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R Z7297 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z319 71),(R Z4583 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1104 94),Z5632,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1871,Z6857,Z1871,Z1871⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7463,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z491 u78 78),(R Z5266 u60 60),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5711,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2047,Z6986,Z2047,Z2047⟩,⟨Z3380,Z7697,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),Z5405,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,(R Z5806 u107 107),Z1490,Z1490⟩,⟨Z2334,Z7121,Z2334,Z2334⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4463 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R Z5549 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1720,Z6776,Z1720,Z1720⟩,⟨(R u119 (R u116 Z2645 116) 119),Z7337,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4662,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5657 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1914,Z6892,Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R Z7526 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z580 76),Z5289,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1360,(R Z5750 u60 60),Z1360,Z1360⟩,⟨(R Z2078 u100 100),Z7011,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3469,(R Z7745 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z783 u12 12),(R Z5434 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1560,Z5836,Z1560,Z1560⟩,⟨Z2413,Z7152,Z2413,Z2413⟩,(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5470,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1597,Z6713,Z1597,Z1597⟩,⟨Z2463,Z7197,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4506 u60 60) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R (R Z5589 u100 100) u107 107),Z1025,Z1025⟩,⟨Z1763,(R Z6808 u28 28),Z1763,Z1763⟩,⟨(R u119 Z2757 119),Z7399,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z387,Z5209,Z387,Z387⟩,⟨(R u84 Z1213 84),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),Z6925,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z7599,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,(R Z5355 u100 100),Z625,Z625⟩,⟨(R u84 Z1422 84),Z5775,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2145,Z7065,Z2145,Z2145⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5498,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u94 Z1635 94),Z6732,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u57 Z2522 57),(R Z7249 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4556 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1073,Z5613,Z1073,Z1073⟩,⟨(R (R Z1813 u100 100) u107 107),Z6836,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u119 Z2868 119),Z7437,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u14 Z446 14),(R Z5248 u100 100),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u121 Z1265 121),(R (R Z5696 u60 60) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),Z6964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,Z7660,Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R Z5383 u107 107),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5791 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7096,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4419,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z5525 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1695 65),(R Z6754 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7301,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 Z1110 94),Z5640,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1885,Z6866,Z1885,Z1885⟩,⟨(R u116 Z2923 116),Z7474,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z518 u12 12),Z5271,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5715 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2052,(R Z6993 u28 28),Z2052,Z2052⟩,⟨Z3386,Z7709,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z5412,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5815 u107 107),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7129 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4471 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5557 u60 60) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1728,Z6782,Z1728,Z1728⟩,⟨(R u119 Z2658 119),(R Z7354 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4667 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1922,Z6896,Z1922,Z1922⟩,⟨(R u57 Z3029 57),Z7534,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z584 76),Z5294,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1368,(R Z5755 u107 107),Z1368,Z1368⟩,⟨(R Z2082 u100 100),Z7028,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3475,(R Z7754 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z802 76),(R Z5441 u60 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1568,(R Z5841 u60 60),Z1568,Z1568⟩,⟨Z2426,Z7160,Z2426,Z2426⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5475 u107 107),Z864,Z864⟩,⟨Z1602,Z6717,Z1602,Z1602⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7212,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z263,Z4516,Z263,Z263⟩,⟨Z1041,(R Z5593 u100 100),Z1041,Z1041⟩,⟨Z1767,Z6812,Z1767,Z1767⟩,⟨(R u119 Z2852 119),Z7405,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u1 Z402 1),Z5221,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5683 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨(R u119 Z3254 119),Z7620,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z646 u78 78),(R Z5359 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u76 Z1426 76),Z5779,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7075,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4371,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z5506 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u94 Z1643 94),Z6737,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2542 121),(R Z7254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4563,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R Z5617 u107 107),Z1077,Z1077⟩,⟨(R Z1817 u107 107),(R Z6842 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2874 119),(R Z7446 u28 28),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5252 u100 100),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1274 121),(R (R Z5700 u60 60) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6972 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3353,Z7673,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z5389 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1474 94),(R Z5796 u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2295,Z7101,Z2295,Z2295⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4426,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),(R Z5529 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1703 65),Z6759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7314,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4616 u60 60) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z5646,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1898,Z6884,Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z7495,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z5276,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1328,Z5734,Z1328,Z1328⟩,⟨Z2058,(R Z6998 u28 28),Z2058,Z2058⟩,⟨Z3424,(R Z7733 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R Z5419 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5820,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨Z2401,Z7138,Z2401,Z2401⟩,Z3915⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4476 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5564 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1735,Z6786,Z1735,Z1735⟩,⟨(R u116 Z2697 116),(R Z7359 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4702 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5666 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5308 u60 60),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1375,(R Z5760 u107 107),Z1375,Z1375⟩,⟨(R u57 Z2095 57),Z7042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z5446 u100 100),Z811,Z811⟩,⟨Z1577,Z5851,Z1577,Z1577⟩,⟨Z2431,Z7180,Z2431,Z2431⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R (R Z5452 u60 60) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1585,(R Z5862 u60 60),Z1585,Z1585⟩,⟨(R Z2448 u107 107),Z7189,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4486 u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5579 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1756,Z6795,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7372,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4724 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5671 u100 100),Z1196,Z1196⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6912,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3055 121),(R Z7588 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,(R Z5338 u60 60),Z599,Z599⟩,⟨Z1386,(R Z5766 u60 60),Z1386,Z1386⟩,⟨(R u121 Z2115 121),Z7048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4307 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5485,Z882,Z882⟩,⟨Z1614,Z6722,Z1614,Z1614⟩,⟨(R (R Z2504 u110 110) u128 128),Z7224,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z289,Z4530,Z289,Z289⟩,⟨Z1053,Z5598,Z1053,Z1053⟩,⟨Z1776,Z6823,Z1776,Z1776⟩,⟨(R u119 Z2859 119),Z7416,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u65 Z424 65),Z5234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z5688 u100 100),Z1232,Z1232⟩,⟨(R u7 Z1992 7),Z6940,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7645 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z653 14),Z5374,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u84 Z1435 84),(R Z5784 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2204,Z7083,Z2204,Z2204⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4391,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5515,Z909,Z909⟩,⟨(R u1 Z1663 1),Z6743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7269,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4571,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5626,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6850,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R (R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64) u184 184),Z7455,(R (R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5257 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1282,(R (R Z5705 u60 60) u100 100),Z1282,Z1282⟩,⟨Z2041,Z6983,Z2041,Z2041⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z5399,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z5803 u107 107),Z1484,Z1484⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7113,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5544,Z958,Z958⟩,⟨Z1714,Z6772,Z1714,Z1714⟩,⟨(R u119 (R u116 Z2640 116) 119),Z7332,(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4644 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R Z5654 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1905,Z6889,Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z7517,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z577 76),Z5285,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1355,(R Z5741 u60 60),Z1355,Z1355⟩,⟨Z2072,Z7006,Z2072,Z2072⟩,⟨Z3443,(R Z7741 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z772 14),(R Z5429 u60 60),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1557,(R Z5830 u60 60),Z1557,Z1557⟩,⟨Z2408,Z7146,Z2408,Z2408⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5464 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1591,(R Z5869 u60 60),Z1591,Z1591⟩,⟨(R Z2452 u107 107),Z7194,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4501 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5586 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1760 u100 100),Z6801,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z7383,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z369 71),Z5205,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R (R Z5675 u100 100) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7592 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u14 Z609 14),(R Z5352 u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1391,Z5771,Z1391,Z1391⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3522,Z7818,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4332,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z5494,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6726,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),Z7242,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z296,(R Z4548 u60 60),Z296,Z296⟩,⟨Z1067,Z5610,Z1067,Z1067⟩,⟨Z1787,Z6831,Z1787,Z1787⟩,⟨(R u119 Z2864 119),Z7427,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5245 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5693 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),Z6953,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z7652,Z3323,Z3323⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R Z5380 u60 60),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5788 u60 60),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2212 u44 44) u171 171),Z7089,(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4413 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R Z5522 u100 100),Z928,Z928⟩,⟨(R u65 Z1689 65),Z6750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7298,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4584 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5636 u60 60),Z1105,Z1105⟩,⟨Z1873,Z6858,Z1873,Z1873⟩,⟨(R u119 (R u116 Z2910 116) 119),Z7465,(R u119 (R u116 Z2910 116) 119),(R u119 (R u116 Z2910 116) 119)⟩⟩,⟨⟨Z493,(R Z5268 u107 107),Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5712,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2048,Z6987,Z2048,Z2048⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z5406 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),(R (R Z5809 u60 60) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7122,Z2336,Z2336⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4464 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5550,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1723,Z6779,Z1723,Z1723⟩,⟨(R u119 (R u116 Z2646 116) 119),Z7345,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩⟩,⟨⟨(R u7 Z337 7),Z4663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5658 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1919,Z6893,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7528 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5290 u60 60),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1361,(R Z5752 u60 60),Z1361,Z1361⟩,⟨(R Z2079 u100 100),Z7016,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3470,(R Z7748 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z790 76),Z5435,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1562,(R Z5837 u60 60),Z1562,Z1562⟩,⟨Z2420,Z7153,Z2420,Z2420⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4278 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5471 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1598,Z6714,Z1598,Z1598⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7199,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4508 u60 60) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R Z5590 u100 100),Z1028,Z1028⟩,⟨(R Z1764 u100 100),Z6809,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u119 Z2758 119),Z7400,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u1 Z389 1),Z5214,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R (R Z5679 u100 100) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6926,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z7607,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z638,(R Z5356 u100 100),Z638,Z638⟩,⟨(R u76 Z1423 76),Z5776,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5501 u60 60),Z897,Z897⟩,⟨Z1637,Z6733,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7250 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4559,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z5614,Z1074,Z1074⟩,⟨(R Z1814 u100 100),(R Z6839 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u119 Z2869 119),Z7438,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z450,(R (R Z5249 u100 100) u107 107),Z450,Z450⟩,⟨(R u121 Z1268 121),(R Z5697 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6965,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3328,Z7662,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z5384 u107 107),Z705,Z705⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5793 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7097 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4421 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5526 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z7308,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4608 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z5641 u60 60),Z1114,Z1114⟩,⟨Z1888,Z6869,Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z7476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z5272,Z519,Z519⟩,⟨(R u94 Z1319 94),(R Z5719 u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2053,(R Z6994 u28 28),Z2053,Z2053⟩,⟨Z3388,Z7712,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z5413 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5816 u60 60) u107 107),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7130 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R Z4473 u100 100),Z141,Z141⟩,⟨(R u84 Z1004 84),(R Z5558 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1729,(R Z6783 u28 28),Z1729,Z1729⟩,⟨(R u116 Z2693 116),(R Z7355 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4668 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5663 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1923,Z6898,Z1923,Z1923⟩,⟨(R u57 Z3030 57),Z7540,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5296 u60 60),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1372,(R Z5756 u107 107),Z1372,Z1372⟩,⟨Z2083,Z7038,Z2083,Z2083⟩,⟨Z3488,(R Z7760 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z803 76),(R Z5443 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1569,(R Z5845 u60 60),Z1569,Z1569⟩,⟨Z2427,Z7164,Z2427,Z2427⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4294,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R Z5478 u107 107),Z869,Z869⟩,⟨Z1603,Z6718,Z1603,Z1603⟩,⟨(R u108 Z2485 108),(R Z7217 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z266,(R Z4518 u107 107),Z266,Z266⟩,⟨Z1044,(R Z5594 u100 100),Z1044,Z1044⟩,⟨Z1768,Z6813,Z1768,Z1768⟩,⟨(R u119 Z2853 119),Z7406,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u65 Z415 65),Z5222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5684 u100 100),Z1222,Z1222⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z3255 119),Z7624,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z647 u78 78),(R Z5360 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5780,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2164 108),Z7076,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z5508 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u94 Z1644 94),(R Z6738 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2544 121),Z7258,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4564,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5619 u107 107),Z1079,Z1079⟩,⟨Z1819,(R Z6843 u28 28),Z1819,Z1819⟩,⟨(R u119 Z2875 119),(R Z7447 u28 28),(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5253 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1276 121),(R Z5701 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6975,Z2030,Z2030⟩,⟨Z3355,Z7675,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z5391,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1475 94),(R Z5799 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2308,Z7102,Z2308,Z2308⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4428,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R (R Z5530 u60 60) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1704 65),Z6764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5648 u60 60),Z1129,Z1129⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7502 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5279 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u94 Z1331 94),(R Z5736 u60 60),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2059,Z7001,Z2059,Z2059⟩,⟨Z3425,(R Z7734 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z5421,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5821 u60 60),Z1553,Z1553⟩,⟨Z2402,Z7139,Z2402,Z2402⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4477 u100 100) u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z5566,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7364,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4703 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5667 u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1931,(R Z6907 u28 28),Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7572,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5310 u60 60),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1378,Z5761,Z1378,Z1378⟩,⟨(R u57 Z2097 57),(R Z7043 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3498,Z7776,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z5447 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1578,(R Z5852 u60 60),Z1578,Z1578⟩,⟨Z2435,Z7181,Z2435,Z2435⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4265 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R Z5453 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1586,(R Z5864 u60 60),Z1586,Z1586⟩,⟨(R Z2449 u107 107),Z7191,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z194,(R Z4488 u100 100),Z194,Z194⟩,⟨(R u84 Z1013 84),Z5580,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1757,(R Z6796 u28 28),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7377,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4729 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R (R Z5672 u100 100) u107 107),Z1197,Z1197⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6914,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3057 121),(R Z7589 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z5340 u100 100),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1388,Z5767,Z1388,Z1388⟩,⟨(R u121 Z2117 121),(R Z7058 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3517,Z7797,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4308 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R Z5486 u60 60),Z884,Z884⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6723,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7232,Z2507,Z2507⟩⟩,⟨⟨Z292,Z4544,Z292,Z292⟩,⟨Z1056,Z5602,Z1056,Z1056⟩,⟨Z1777,Z6824,Z1777,Z1777⟩,⟨(R u119 Z2860 119),Z7417,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5235 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5689 u100 100),Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z6941,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7646 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z654 14),Z5375,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5785,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2207,Z7084,Z2207,Z2207⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,Z5516,Z910,Z910⟩,⟨(R u1 Z1666 1),Z6745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z7278,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z4576,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5629,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z6851,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩,⟨(R (R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64) u184 184),Z7456,(R (R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z482 76),Z5258,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R Z5706 u100 100),Z1288,Z1288⟩,⟨Z2042,Z6984,Z2042,Z2042⟩,⟨Z3375,(R Z7692 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z5401 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,(R Z5804 u107 107),Z1485,Z1485⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7118 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4461 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5545,Z969,Z969⟩,⟨Z1715,Z6773,Z1715,Z1715⟩,⟨(R u116 Z2642 116),(R Z7333 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5655 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1908,Z6890,Z1908,Z1908⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z578 76),Z5286,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1358,(R Z5745 u60 60),Z1358,Z1358⟩,⟨Z2076,Z7009,Z2076,Z2076⟩,⟨Z3445,(R Z7742 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z774 14),(R Z5431 u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1558,(R Z5833 u60 60),Z1558,Z1558⟩,⟨Z2409,Z7147,Z2409,Z2409⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4272,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5466,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1592,(R Z5871 u60 60),Z1592,Z1592⟩,⟨(R Z2453 u107 107),Z7195,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4503 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5587 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1761 u100 100),Z6806,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z7385,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5206 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R (R Z5676 u100 100) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7594 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z615,(R Z5353 u100 100),Z615,Z615⟩,⟨Z1392,(R Z5772 u60 60),Z1392,Z1392⟩,⟨(R Z2131 u107 107),Z7062,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4334 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z5496,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u94 Z1633 94),Z6728,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u57 Z2518 57),Z7243,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4554 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1070,Z5611,Z1070,Z1070⟩,⟨Z1788,Z6833,Z1788,Z1788⟩,⟨(R u119 Z2865 119),Z7428,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z436,Z5246,Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5694 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6954,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),Z5381,(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5789 u107 107),Z1447,Z1447⟩,⟨(R Z2215 u171 171),Z7090,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R (R Z5523 u100 100) u107 107),Z932,Z932⟩,⟨(R u65 Z1692 65),Z6751,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7299,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4590 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1107 94),Z5638,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1876,Z6860,Z1876,Z1876⟩,⟨(R u119 (R u116 Z2911 116) 119),Z7468,(R u119 (R u116 Z2911 116) 119),(R u119 (R u116 Z2911 116) 119)⟩⟩,⟨⟨(R Z514 u12 12),Z5269,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5713,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2049,Z6989,Z2049,Z2049⟩,⟨Z3384,Z7706,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z5407,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5812 u60 60) u107 107),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2339,Z7123,Z2339,Z2339⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4469 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5552 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1724,Z6780,Z1724,Z1724⟩,⟨(R u116 Z2647 116),Z7347,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4665 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5659 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1920,Z6894,Z1920,Z1920⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7531,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5292,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5753 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2080,Z7017,Z2080,Z2080⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z791 76),Z5437,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1563,Z5838,Z1563,Z1563⟩,⟨Z2423,Z7155,Z2423,Z2423⟩,(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4279 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5472,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1600,Z6715,Z1600,Z1600⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7209,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5591 u100 100),Z1032,Z1032⟩,⟨Z1765,Z6810,Z1765,Z1765⟩,⟨(R u119 Z2761 119),Z7402,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u1 Z392 1),Z5217,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5681 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6932,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7609,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z641,(R Z5357 u100 100),Z641,Z641⟩,⟨Z1424,(R Z5777 u60 60),Z1424,Z1424⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7073,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4361 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z5502,Z899,Z899⟩,⟨Z1638,Z6734,Z1638,Z1638⟩,⟨(R u121 Z2538 121),(R Z7251 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,(R Z5615 u60 60),Z1075,Z1075⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6840 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u119 Z2872 119),Z7439,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u14 Z457 14),(R Z5250 u100 100),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u121 Z1270 121),(R Z5698 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z6966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,Z7667,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5387 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5794 u60 60) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7099,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4422 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5527 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7309,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4614 u60 60) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1116 94),Z5642,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1893,Z6871,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7480,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5274,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u94 Z1320 94),(R (R Z5723 u60 60) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2054,(R Z6995 u28 28),Z2054,Z2054⟩,⟨Z3390,Z7713,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z5415 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5817,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7131 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4474 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5560,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1732,Z6784,Z1732,Z1732⟩,⟨(R u116 Z2694 116),(R Z7356 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4687 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5664 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z7541,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5301 u60 60),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1373,(R Z5758 u107 107),Z1373,Z1373⟩,⟨(R u57 Z2086 57),Z7039,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3489,Z7769,Z3489,Z3489⟩⟩,⟨⟨Z804,(R Z5444 u100 100),Z804,Z804⟩,⟨Z1574,(R Z5848 u60 60),Z1574,Z1574⟩,⟨Z2429,Z7173,Z2429,Z2429⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R (R Z5479 u60 60) u107 107),Z871,Z871⟩,⟨Z1604,Z6719,Z1604,Z1604⟩,⟨(R u108 Z2487 108),Z7219,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4520 u107 107),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1046,(R Z5595 u100 100),Z1046,Z1046⟩,⟨Z1770,Z6815,Z1770,Z1770⟩,⟨(R u119 Z2854 119),Z7412,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5223 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R (R Z5685 u60 60) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1984 7),Z6937,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3256,(R Z7633 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5361 u60 60) u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1429 84),(R Z5781 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2171,Z7077,Z2171,Z2171⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4376 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z5509 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u94 Z1646 94),Z6740,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2547 121),Z7259,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4566,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R (R Z5623 u60 60) u107 107),Z1082,Z1082⟩,⟨Z1822,(R Z6845 u28 28),Z1822,Z1822⟩,⟨(R u119 Z2876 119),(R Z7448 u28 28),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5254 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5702 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,Z6976,Z2035,Z2035⟩,⟨Z3357,(R Z7688 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z5394,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1476 94),(R (R Z5800 u60 60) u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2310,Z7107,Z2310,Z2310⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4431,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5531 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1706,Z6766,Z1706,Z1706⟩,⟨(R (R (R Z2634 u52 52) u55 55) u179 179),Z7325,(R (R (R Z2634 u52 52) u55 55) u179 179),(R (R (R Z2634 u52 52) u55 55) u179 179)⟩⟩,⟨⟨(R u71 Z330 71),Z4640,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5650 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z6886,Z1900,Z1900⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5281 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1338 u122 122),Z5738,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2064,Z7002,Z2064,Z2064⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z5422 u107 107),Z758,Z758⟩,⟨Z1554,Z5825,Z1554,Z1554⟩,⟨Z2404,Z7140,Z2404,Z2404⟩,Z3931⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4478 u100 100) u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5570 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1744,Z6788,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7367,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5668 u100 100),Z1182,Z1182⟩,⟨Z1937,Z6909,Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R Z7578 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5312 u60 60),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1379,Z5762,Z1379,Z1379⟩,⟨(R u57 Z2099 57),Z7045,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3500,Z7777,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z5448 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1580,(R Z5855 u60 60),Z1580,Z1580⟩,⟨Z2437,Z7182,Z2437,Z2437⟩,(R Z4247 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36103 ok36103)
